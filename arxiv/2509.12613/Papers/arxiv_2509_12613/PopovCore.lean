module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abhishek Chakraborty, Angelia Nedić,
   "Randomized Feasibility-Update Algorithms for Stochastic Variational Inequality Problems",
   arXiv:2509.12613 (v3), https://arxiv.org/abs/2509.12613v3. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2509_12613.FeasibilityUpdates
public import Papers.arxiv_2509_12613.InfeasibilityGap
public import Papers.arxiv_2509_12613.KorpelevichCore

import Mathlib.MeasureTheory.Integral.Bochner.Basic
import TauCeti.Probability.Independence.CondExp

/-!
# Popov Core Inequalities, Filtration, and Averaged Gap Bounds

Deterministic one-step bounds, natural Popov filtration and measurability, L2 zero-mean inner
product orthogonality, and expected modified dual-gap inequalities for Algorithm 3 (Modified
Stochastic Popov Method).

## Main declarations

- `popovErr`: stochastic error `b̄_j = F(u_j) - Fhat(u_j, ξ_j)` (`\eqref{error_Popov}`).
- `lem_Popov1`: pathwise one-step Popov bound.
- `lem_Popov2_diff`, `lem_Popov2`: combined Popov and feasibility one-step bounds keeping the error
  difference intact (`2 * ‖b̄_{k+1} - b̄_k‖^2 + ‖b̄_{k+1}‖^2`) and the pathwise bound
  (`5 * ‖b̄_{k+1}‖^2 + 4 * ‖b̄_k‖^2`) for `\label{lem_Popov2}`.
- `popovFiltX`, `popovFiltU`, `popovFiltV`: three-stage filtration for Algorithm 3 and
  measurability of `popovX`, `popovU`, `popovV`, `popovErr`, and `projErrSeq`.
- `stochError_inner_L2_integrable_and_integral_eq_zero`: zero-mean inner product orthogonality
  against L2-integrable adapted vectors.
- `popov_expectation_weighted`, `popov_expectation_weighted_eight`: general weighted expectation
  bounds for Algorithm 3 (`5 σ^2` sharp and `8 σ^2` paper constants).

## Source correspondence

Read against `main.tex` (`arXiv:2509.12613v3`):

- Section 6: Algorithm 3,
  `\eqref{error_Popov}`, and `\label{lem_Popov2}`.
- Note on `\label{lem_Popov2}` (lines 1297–1329): expanding `\label{lem_new_seq}` at line 1328
  adds `α_k^2 * ‖b̄_{k+1}‖^2` to `(4 * ‖b̄_{k+1}‖^2 + 4 * ‖b̄_k‖^2) * α_k^2`, yielding
  `5 * ‖b̄_{k+1}‖^2 + 4 * ‖b̄_k‖^2` in `lem_Popov2`; keeping `b̄_{k+1} - b̄_k` intact in
  `lem_Popov2_diff` avoids splitting that cross term and yields expected error at most
  `5 * σ^2 ≤ 8 * σ^2`, preserving `thm_Popov` unconditionally.
-/

public section

open Set BigOperators Filter Topology MeasureTheory ProbabilityTheory
open scoped InnerProductSpace

namespace Papers.arxiv_2509_12613

noncomputable section

section PopovPathwise

variable {H α Ξ : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Popov stochastic error `b̄_j = F(u_j) - Fhat(u_j, ξ_j)` (`\eqref{error_Popov}`). -/
def popovErr (Y : Set H) (g : α → H → ℝ) (subgradSel : α → H → H) (d₀ : H) (β : ℝ)
    (F : H → H) (Fhat : H → Ξ → H) (αseq : ℕ → ℝ) (Nseq : ℕ → ℕ)
    (ξ : ℕ → Ξ) (ω : ℕ → ℕ → α) (x₀ : H) (j : ℕ) : H :=
  F (popovU Y g subgradSel d₀ β Fhat αseq Nseq ξ ω x₀ j) -
    Fhat (popovU Y g subgradSel d₀ β Fhat αseq Nseq ξ ω x₀ j) (ξ j)

/-- Definitional unfolding of `popovErr`. -/
theorem popovErr_def (Y : Set H) (g : α → H → ℝ) (subgradSel : α → H → H) (d₀ : H) (β : ℝ)
    (F : H → H) (Fhat : H → Ξ → H) (αseq : ℕ → ℝ) (Nseq : ℕ → ℕ)
    (ξ : ℕ → Ξ) (ω : ℕ → ℕ → α) (x₀ : H) :
    popovErr Y g subgradSel d₀ β F Fhat αseq Nseq ξ ω x₀ = fun j ↦
      F (popovU Y g subgradSel d₀ β Fhat αseq Nseq ξ ω x₀ j) -
        Fhat (popovU Y g subgradSel d₀ β Fhat αseq Nseq ξ ω x₀ j) (ξ j) := by
  unfold popovErr; rfl

/-- Application formula for `popovErr`. -/
@[simp, grind =]
theorem popovErr_apply (Y : Set H) (g : α → H → ℝ) (subgradSel : α → H → H) (d₀ : H) (β : ℝ)
    (F : H → H) (Fhat : H → Ξ → H) (αseq : ℕ → ℝ) (Nseq : ℕ → ℕ)
    (ξ : ℕ → Ξ) (ω : ℕ → ℕ → α) (x₀ : H) (j : ℕ) :
    popovErr Y g subgradSel d₀ β F Fhat αseq Nseq ξ ω x₀ j =
      F (popovU Y g subgradSel d₀ β Fhat αseq Nseq ξ ω x₀ j) -
        Fhat (popovU Y g subgradSel d₀ β Fhat αseq Nseq ξ ω x₀ j) (ξ j) := by
  unfold popovErr; rfl

private lemma two_mul_le_sq_div_add_mul_sq {a b w : ℝ} (hw : 0 < w) :
    2 * a * b ≤ a ^ 2 / w + w * b ^ 2 := by
  have hsq : 0 ≤ (a - w * b) ^ 2 / w := div_nonneg (sq_nonneg _) hw.le
  have hid : a ^ 2 / w + w * b ^ 2 - 2 * a * b = (a - w * b) ^ 2 / w := by
    field_simp [hw.ne']; ring
  linarith

private lemma two_mul_le_two_sq_div_add_half_mul_sq_popov {a b w : ℝ} (hw : 0 < w) :
    2 * a * b ≤ 2 * a ^ 2 / w + (w / 2) * b ^ 2 := by
  have hsq : 0 ≤ (2 * a - w * b) ^ 2 / (2 * w) := div_nonneg (sq_nonneg _) (by positivity)
  have hid : 2 * a ^ 2 / w + (w / 2) * b ^ 2 - 2 * a * b = (2 * a - w * b) ^ 2 / (2 * w) := by
    field_simp [hw.ne']; ring
  linarith

private lemma popov_step_core {Y : Set H} (hYcl : IsClosed Y) (hYconv : Convex ℝ Y)
    {g : α → H → ℝ} (subgradSel : α → H → H) (d₀ : H) (β : ℝ)
    (hgcont : ∀ a, Continuous (g a)) (hgconv : ∀ a, ConvexOn ℝ Set.univ (g a))
    (hSne : (feasibleSet Y g).Nonempty) {F : H → H} (Fhat : H → Ξ → H)
    {w₄ ζ : ℝ} (hw₄ : 0 < w₄) (hζ : 0 < ζ)
    (hmono : GameTheory.IsMonotoneOperatorOn Y F)
    (αseq : ℕ → ℝ) (Nseq : ℕ → ℕ) (ξ : ℕ → Ξ) (ω : ℕ → ℕ → α)
    {x₀ x : H} (hx₀ : x₀ ∈ Y) (hx : x ∈ Y) (k : ℕ) (hα : 0 < αseq k) :
    let u := popovU Y g subgradSel d₀ β Fhat αseq Nseq ξ ω x₀
    let v := popovV Y g subgradSel d₀ β Fhat αseq Nseq ξ ω x₀
    let xIt := popovX Y g subgradSel d₀ β Fhat αseq Nseq ξ ω x₀
    let b := popovErr Y g subgradSel d₀ β F Fhat αseq Nseq ξ ω x₀
    2 * αseq k * ⟪F x, Optimization.metricProj (feasibleSet Y g) (xIt k) - x⟫_ℝ ≤
      ‖xIt k - x‖ ^ 2 - ‖v (k + 1) - x‖ ^ 2 - ‖v (k + 1) - u (k + 1)‖ ^ 2 -
        (1 - w₄) * ‖xIt k - u (k + 1)‖ ^ 2 +
        2 * αseq k * ⟪b (k + 1), u (k + 1) - x⟫_ℝ +
        (1 / ζ + 1 / w₄) * ‖F x‖ ^ 2 * (αseq k) ^ 2 +
        ζ * Metric.infDist (xIt k) (feasibleSet Y g) ^ 2 +
        2 * αseq k * ⟪Fhat (u k) (ξ k) - Fhat (u (k + 1)) (ξ (k + 1)),
          v (k + 1) - u (k + 1)⟫_ℝ := by
  intro u v xIt b
  have hYne : Y.Nonempty := ⟨x, hx⟩
  have hScl := isClosed_feasibleSet_of_continuous hYcl hgcont
  have hSconv := convex_feasibleSet hYconv hgconv
  have hu_mem : u (k + 1) ∈ Y :=
    popovU_mem hYne hYcl hYconv g subgradSel d₀ β Fhat αseq Nseq ξ ω hx₀ (k + 1)
  have hv_mem : v (k + 1) ∈ Y :=
    popovV_mem hYne hYcl hYconv g subgradSel d₀ β Fhat αseq Nseq ξ ω hx₀ (k + 1)
  let f₁ : H := Fhat (u k) (ξ k)
  let f₂ : H := Fhat (u (k + 1)) (ξ (k + 1))
  have hv_eq : v (k + 1) = Optimization.metricProj Y (xIt k - αseq k • f₂) := by
    dsimp [v, f₂, xIt, u]; rw [popovV_succ]
  have hu_eq : u (k + 1) = Optimization.metricProj Y (xIt k - αseq k • f₁) := by
    dsimp [u, f₁, xIt]; rw [popovU_succ]
  have hproj_v := norm_metricProj_sub_sq_add_norm_sq_le hYne hYcl hYconv (xIt k - αseq k • f₂) hx
  rw [← hv_eq] at hproj_v
  have hexp1 : ‖(xIt k - αseq k • f₂) - x‖ ^ 2 =
      ‖xIt k - x‖ ^ 2 - 2 * αseq k * ⟪f₂, xIt k - x⟫_ℝ + (αseq k) ^ 2 * ‖f₂‖ ^ 2 := by
    rw [show (xIt k - αseq k • f₂) - x = (xIt k - x) - αseq k • f₂ by abel, norm_sub_sq_real,
      real_inner_smul_right, real_inner_comm (xIt k - x) f₂, norm_smul, Real.norm_eq_abs, mul_pow,
      sq_abs]
    ring
  have hexp2 : ‖(xIt k - αseq k • f₂) - v (k + 1)‖ ^ 2 =
      ‖xIt k - v (k + 1)‖ ^ 2 - 2 * αseq k * ⟪f₂, xIt k - v (k + 1)⟫_ℝ +
        (αseq k) ^ 2 * ‖f₂‖ ^ 2 := by
    rw [show (xIt k - αseq k • f₂) - v (k + 1) = (xIt k - v (k + 1)) - αseq k • f₂ by abel,
      norm_sub_sq_real, real_inner_smul_right, real_inner_comm (xIt k - v (k + 1)) f₂,
      norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    ring
  have h_main1 : ‖v (k + 1) - x‖ ^ 2 ≤
      ‖xIt k - x‖ ^ 2 - ‖v (k + 1) - xIt k‖ ^ 2 + 2 * αseq k * ⟪f₂, x - v (k + 1)⟫_ℝ := by
    have hsub_inn : 2 * αseq k * ⟪f₂, x - v (k + 1)⟫_ℝ =
        2 * αseq k * ⟪f₂, xIt k - v (k + 1)⟫_ℝ - 2 * αseq k * ⟪f₂, xIt k - x⟫_ℝ := by
      have hid : ⟪f₂, x - v (k + 1)⟫_ℝ = ⟪f₂, xIt k - v (k + 1)⟫_ℝ - ⟪f₂, xIt k - x⟫_ℝ := by
        rw [← inner_sub_right, sub_sub_sub_cancel_left]
      rw [hid]; ring
    rw [norm_sub_rev (v (k + 1)) (xIt k)]
    linarith
  have h_vx_split : ‖v (k + 1) - xIt k‖ ^ 2 =
      ‖v (k + 1) - u (k + 1)‖ ^ 2 + ‖xIt k - u (k + 1)‖ ^ 2 -
        2 * ⟪xIt k - u (k + 1), v (k + 1) - u (k + 1)⟫_ℝ := by
    rw [← sub_sub_sub_cancel_right (v (k + 1)) (xIt k) (u (k + 1)),
      norm_sub_sq_real, real_inner_comm (v (k + 1) - u (k + 1)) (xIt k - u (k + 1))]
    ring
  have h_f2_split : 2 * αseq k * ⟪f₂, x - v (k + 1)⟫_ℝ =
      2 * αseq k * ⟪F (u (k + 1)), x - u (k + 1)⟫_ℝ +
        2 * αseq k * ⟪b (k + 1), u (k + 1) - x⟫_ℝ +
        2 * αseq k * ⟪f₁, u (k + 1) - v (k + 1)⟫_ℝ +
        2 * αseq k * ⟪f₁ - f₂, v (k + 1) - u (k + 1)⟫_ℝ := by
    have hb_def : b (k + 1) = F (u (k + 1)) - f₂ := rfl
    have h1 : ⟪f₂, x - u (k + 1)⟫_ℝ =
        ⟪F (u (k + 1)), x - u (k + 1)⟫_ℝ + ⟪b (k + 1), u (k + 1) - x⟫_ℝ := by
      have hneg : u (k + 1) - x = -(x - u (k + 1)) := (neg_sub _ _).symm
      rw [hb_def, inner_sub_left, hneg]
      simp only [inner_neg_right]
      ring
    have h2 : ⟪f₂, u (k + 1) - v (k + 1)⟫_ℝ =
        ⟪f₁, u (k + 1) - v (k + 1)⟫_ℝ + ⟪f₁ - f₂, v (k + 1) - u (k + 1)⟫_ℝ := by
      have hneg : v (k + 1) - u (k + 1) = -(u (k + 1) - v (k + 1)) := (neg_sub _ _).symm
      rw [inner_sub_left, hneg]
      simp only [inner_neg_right]
      ring
    have h3 : ⟪f₂, x - v (k + 1)⟫_ℝ =
        ⟪f₂, x - u (k + 1)⟫_ℝ + ⟪f₂, u (k + 1) - v (k + 1)⟫_ℝ := by
      rw [← inner_add_right, sub_add_sub_cancel]
    rw [h3, h1, h2]
    ring
  have h_not_pos : 2 * ⟪xIt k - αseq k • f₁ - u (k + 1), v (k + 1) - u (k + 1)⟫_ℝ ≤ 0 := by
    have hin := Optimization.inner_sub_metricProj_le_zero hYne hYcl hYconv
      (xIt k - αseq k • f₁) hv_mem
    rw [← hu_eq] at hin
    linarith
  have h_u_proj_id : 2 * ⟪xIt k - u (k + 1), v (k + 1) - u (k + 1)⟫_ℝ +
      2 * αseq k * ⟪f₁, u (k + 1) - v (k + 1)⟫_ℝ =
      2 * ⟪xIt k - αseq k • f₁ - u (k + 1), v (k + 1) - u (k + 1)⟫_ℝ := by
    have hneg : u (k + 1) - v (k + 1) = -(v (k + 1) - u (k + 1)) := (neg_sub _ _).symm
    rw [hneg, inner_neg_right, sub_right_comm (xIt k) (αseq k • f₁) (u (k + 1)),
      inner_sub_left (xIt k - u (k + 1)), real_inner_smul_left]
    ring
  have h_mono_bound : 2 * αseq k * ⟪F (u (k + 1)), x - u (k + 1)⟫_ℝ ≤
      2 * αseq k * ⟪F x, x - Optimization.metricProj (feasibleSet Y g) (xIt k)⟫_ℝ +
        (1 / ζ + 1 / w₄) * ‖F x‖ ^ 2 * (αseq k) ^ 2 +
        ζ * Metric.infDist (xIt k) (feasibleSet Y g) ^ 2 +
        w₄ * ‖xIt k - u (k + 1)‖ ^ 2 := by
    have hmon := (GameTheory.isMonotoneOperatorOn_iff.mp hmono) (u (k + 1)) hu_mem x hx
    have hF_mon : ⟪F (u (k + 1)), x - u (k + 1)⟫_ℝ ≤ ⟪F x, x - u (k + 1)⟫_ℝ := by
      rw [inner_sub_left] at hmon
      have hneg1 : x - u (k + 1) = -(u (k + 1) - x) := (neg_sub _ _).symm
      rw [hneg1, inner_neg_right, inner_neg_right]; linarith
    let px := Optimization.metricProj (feasibleSet Y g) (xIt k)
    have hsplit : 2 * αseq k * ⟪F x, x - u (k + 1)⟫_ℝ =
        2 * αseq k * ⟪F x, x - px⟫_ℝ + 2 * αseq k * ⟪F x, px - xIt k⟫_ℝ +
          2 * αseq k * ⟪F x, xIt k - u (k + 1)⟫_ℝ := by
      have hadd : ⟪F x, x - u (k + 1)⟫_ℝ =
          ⟪F x, x - px⟫_ℝ + ⟪F x, px - xIt k⟫_ℝ + ⟪F x, xIt k - u (k + 1)⟫_ℝ := by
        rw [← inner_add_right, ← inner_add_right, sub_add_sub_cancel, sub_add_sub_cancel]
      rw [hadd]; ring
    have hy_ζ : 2 * αseq k * ⟪F x, px - xIt k⟫_ℝ ≤
        (1 / ζ) * ‖F x‖ ^ 2 * (αseq k) ^ 2 + ζ * Metric.infDist (xIt k) (feasibleSet Y g) ^ 2 := by
      have hcs := mul_le_mul_of_nonneg_left (real_inner_le_norm (F x) (px - xIt k))
        (by positivity : 0 ≤ 2 * αseq k)
      have hy := two_mul_le_sq_div_add_mul_sq (a := αseq k * ‖F x‖) (b := ‖px - xIt k‖) hζ
      have hdist : ‖px - xIt k‖ ^ 2 = Metric.infDist (xIt k) (feasibleSet Y g) ^ 2 := by
        rw [norm_sub_rev, infDist_sq_eq_norm_sub_metricProj_sq hSne hScl hSconv (xIt k)]
      have halg : (αseq k * ‖F x‖) ^ 2 / ζ = (1 / ζ) * ‖F x‖ ^ 2 * (αseq k) ^ 2 := by ring
      rw [hdist] at hy
      linarith
    have hy_w4 : 2 * αseq k * ⟪F x, xIt k - u (k + 1)⟫_ℝ ≤
        (1 / w₄) * ‖F x‖ ^ 2 * (αseq k) ^ 2 + w₄ * ‖xIt k - u (k + 1)‖ ^ 2 := by
      have hcs := mul_le_mul_of_nonneg_left (real_inner_le_norm (F x) (xIt k - u (k + 1)))
        (by positivity : 0 ≤ 2 * αseq k)
      have hy := two_mul_le_sq_div_add_mul_sq (a := αseq k * ‖F x‖) (b := ‖xIt k - u (k + 1)‖) hw₄
      have halg : (αseq k * ‖F x‖) ^ 2 / w₄ = (1 / w₄) * ‖F x‖ ^ 2 * (αseq k) ^ 2 := by ring
      linarith
    have hmul_mon := mul_le_mul_of_nonneg_left hF_mon (by positivity : 0 ≤ 2 * αseq k)
    linarith
  have h_inner_flip : 2 * αseq k * ⟪F x, Optimization.metricProj (feasibleSet Y g) (xIt k) - x⟫_ℝ =
      -(2 * αseq k * ⟪F x, x - Optimization.metricProj (feasibleSet Y g) (xIt k)⟫_ℝ) := by
    rw [← neg_sub x (Optimization.metricProj (feasibleSet Y g) (xIt k)), inner_neg_right]; ring
  linarith

/-- **Lemma:** one-step squared-distance relation for Algorithm 3
(`popovU`, `popovV`, `popovX`). -/
theorem lem_Popov1 {Y : Set H} (hYcl : IsClosed Y) (hYconv : Convex ℝ Y)
    {g : α → H → ℝ} (subgradSel : α → H → H) (d₀ : H) (β : ℝ)
    (hgcont : ∀ a, Continuous (g a)) (hgconv : ∀ a, ConvexOn ℝ Set.univ (g a))
    (hSne : (feasibleSet Y g).Nonempty) {F : H → H} (Fhat : H → Ξ → H)
    {w₁ w₄ ζ : ℝ} (hw₁ : 0 < w₁) (hw₄ : 0 < w₄) (hζ : 0 < ζ)
    (hmono : GameTheory.IsMonotoneOperatorOn Y F)
    (αseq : ℕ → ℝ) (Nseq : ℕ → ℕ) (ξ : ℕ → Ξ) (ω : ℕ → ℕ → α)
    {x₀ x : H} (hx₀ : x₀ ∈ Y) (hx : x ∈ Y) (k : ℕ) (hα : 0 < αseq k) :
    let u := popovU Y g subgradSel d₀ β Fhat αseq Nseq ξ ω x₀
    let v := popovV Y g subgradSel d₀ β Fhat αseq Nseq ξ ω x₀
    let xIt := popovX Y g subgradSel d₀ β Fhat αseq Nseq ξ ω x₀
    let b := popovErr Y g subgradSel d₀ β F Fhat αseq Nseq ξ ω x₀
    2 * αseq k * ⟪F x, Optimization.metricProj (feasibleSet Y g) (xIt k) - x⟫_ℝ ≤
      ‖xIt k - x‖ ^ 2 - ‖v (k + 1) - x‖ ^ 2 - (1 - w₁) * ‖v (k + 1) - u (k + 1)‖ ^ 2 -
        (1 - w₄) * ‖xIt k - u (k + 1)‖ ^ 2 +
        2 * αseq k * ⟪b (k + 1), u (k + 1) - x⟫_ℝ +
        (1 / ζ + 1 / w₄) * ‖F x‖ ^ 2 * (αseq k) ^ 2 +
        (2 * ‖b (k + 1)‖ ^ 2 / w₁ + 2 * ‖b k‖ ^ 2 / w₁) * (αseq k) ^ 2 +
        2 * αseq k * ‖F (u k) - F (u (k + 1))‖ * ‖v (k + 1) - u (k + 1)‖ +
        ζ * Metric.infDist (xIt k) (feasibleSet Y g) ^ 2 := by
  intro u v xIt b
  have hcore := popov_step_core hYcl hYconv subgradSel d₀ β hgcont hgconv hSne Fhat hw₄ hζ hmono
    αseq Nseq ξ ω hx₀ hx k hα
  dsimp only at hcore
  let d : H := v (k + 1) - u (k + 1)
  have h_err_split : 2 * αseq k * ⟪Fhat (u k) (ξ k) - Fhat (u (k + 1)) (ξ (k + 1)), d⟫_ℝ =
      2 * αseq k * ⟪F (u k) - F (u (k + 1)), d⟫_ℝ +
        2 * αseq k * ⟪b (k + 1), d⟫_ℝ - 2 * αseq k * ⟪b k, d⟫_ℝ := by
    have hbk : b k = F (u k) - Fhat (u k) (ξ k) := rfl
    have hbk1 : b (k + 1) = F (u (k + 1)) - Fhat (u (k + 1)) (ξ (k + 1)) := rfl
    have heq : Fhat (u k) (ξ k) - Fhat (u (k + 1)) (ξ (k + 1)) =
        (F (u k) - F (u (k + 1))) + b (k + 1) - b k := by
      rw [hbk, hbk1]; abel
    rw [heq, inner_sub_left, inner_add_left]
    ring
  have hF_cs : 2 * αseq k * ⟪F (u k) - F (u (k + 1)), d⟫_ℝ ≤
      2 * αseq k * ‖F (u k) - F (u (k + 1))‖ * ‖d‖ := by
    have hmul := mul_le_mul_of_nonneg_left (real_inner_le_norm (F (u k) - F (u (k + 1))) d)
      (by positivity : 0 ≤ 2 * αseq k)
    linarith
  have hb1 : 2 * αseq k * ⟪b (k + 1), d⟫_ℝ ≤
      2 * (αseq k) ^ 2 / w₁ * ‖b (k + 1)‖ ^ 2 + (w₁ / 2) * ‖d‖ ^ 2 := by
    have hcs := mul_le_mul_of_nonneg_left (real_inner_le_norm (b (k + 1)) d)
      (by positivity : 0 ≤ 2 * αseq k)
    have hy := two_mul_le_two_sq_div_add_half_mul_sq_popov
      (a := αseq k * ‖b (k + 1)‖) (b := ‖d‖) hw₁
    have halg : 2 * (αseq k * ‖b (k + 1)‖) ^ 2 / w₁ =
        2 * (αseq k) ^ 2 / w₁ * ‖b (k + 1)‖ ^ 2 := by ring
    linarith
  have hb0 : -(2 * αseq k * ⟪b k, d⟫_ℝ) ≤
      2 * (αseq k) ^ 2 / w₁ * ‖b k‖ ^ 2 + (w₁ / 2) * ‖d‖ ^ 2 := by
    have hneg : -⟪b k, d⟫_ℝ ≤ ‖b k‖ * ‖d‖ := by
      linarith [(abs_le.mp (abs_real_inner_le_norm (b k) d)).1]
    have hcs := mul_le_mul_of_nonneg_left hneg (by positivity : 0 ≤ 2 * αseq k)
    have hy := two_mul_le_two_sq_div_add_half_mul_sq_popov (a := αseq k * ‖b k‖) (b := ‖d‖) hw₁
    have halg : 2 * (αseq k * ‖b k‖) ^ 2 / w₁ = 2 * (αseq k) ^ 2 / w₁ * ‖b k‖ ^ 2 := by ring
    linarith
  have halg_b : 2 * (αseq k) ^ 2 / w₁ * ‖b (k + 1)‖ ^ 2 + 2 * (αseq k) ^ 2 / w₁ * ‖b k‖ ^ 2 =
      (2 * ‖b (k + 1)‖ ^ 2 / w₁ + 2 * ‖b k‖ ^ 2 / w₁) * (αseq k) ^ 2 := by
    ring
  linarith [hcore, h_err_split, hF_cs, hb1, hb0, halg_b]

/-- Combined Popov and feasibility one-step inequality keeping `b̄_{k+1} - b̄_k` intact (`1 ≤ k`),
giving the sharp error term `(2 * ‖b̄_{k+1} - b̄_k‖^2 + ‖b̄_{k+1}‖^2) * α_k^2`. -/
theorem lem_Popov2_diff {Y : Set H} (hYcl : IsClosed Y) (hYconv : Convex ℝ Y)
    {g : α → H → ℝ} {subgradSel : α → H → H} (d₀ : H) {β M_g D : ℝ}
    (hβ₀ : 0 < β) (hβ₂ : β < 2) (hgcont : ∀ a, Continuous (g a))
    (hgconv : ∀ a, ConvexOn ℝ Set.univ (g a))
    (hsel : ∀ a, ∀ z ∈ Y, 0 < max (g a z) 0 →
      subgradSel a z ∈ Optimization.hilbertSubdiff (fun y ↦ max (g a y) 0) z)
    (hbd : ∀ a, ∀ z ∈ Y, ∀ d ∈ Optimization.hilbertSubdiff (g a) z, ‖d‖ ≤ M_g)
    (hSne : (feasibleSet Y g).Nonempty) (hdiam : ∀ u ∈ Y, ∀ v ∈ Y, ‖u - v‖ ^ 2 ≤ D)
    {F : H → H} (Fhat : H → Ξ → H) {L M ζ : ℝ} (hL : 0 ≤ L) (hζ : 0 < ζ)
    (hmono : GameTheory.IsMonotoneOperatorOn Y F)
    (hgrowth : ∀ u ∈ Y, ∀ v ∈ Y, ‖F u - F v‖ ≤ L * ‖u - v‖ + M)
    {xref : H} (hxRef : xref ∈ Y)
    (αseq : ℕ → ℝ) (Nseq : ℕ → ℕ) (ξ : ℕ → Ξ) (ω : ℕ → ℕ → α)
    {x₀ h₀ x : H} (hx₀ : x₀ ∈ Y) (hx : x ∈ feasibleSet Y g) {k : ℕ} (hk : 1 ≤ k)
    (hα : 0 < αseq k) :
    let B : ℝ := boundedOpConst F L M D xref
    let u := popovU Y g subgradSel d₀ β Fhat αseq Nseq ξ ω x₀
    let v := popovV Y g subgradSel d₀ β Fhat αseq Nseq ξ ω x₀
    let xIt := popovX Y g subgradSel d₀ β Fhat αseq Nseq ξ ω x₀
    let b := popovErr Y g subgradSel d₀ β F Fhat αseq Nseq ξ ω x₀
    let h := projErrSeq (feasibleSet Y g) b αseq h₀
    2 * αseq k * ⟪F x, Optimization.metricProj (feasibleSet Y g) (xIt k) - x⟫_ℝ ≤
      ‖v k - x‖ ^ 2 - ‖v (k + 1) - x‖ ^ 2 + ‖h k - x‖ ^ 2 - ‖h (k + 1) - x‖ ^ 2 -
        (β * (2 - β) / M_g ^ 2) * ∑ i ∈ Finset.Icc 1 (Nseq k),
          (max (g (ω k i)
            (feasIter Y g subgradSel d₀ β (v k) (fun i ↦ ω k i) (i - 1))) 0) ^ 2 +
        ζ * Metric.infDist (xIt k) (feasibleSet Y g) ^ 2 +
        2 * αseq k * ⟪b (k + 1), u (k + 1) - h k⟫_ℝ +
        ((1 / ζ + 3) * B ^ 2 + 2 * ‖b (k + 1) - b k‖ ^ 2 + ‖b (k + 1)‖ ^ 2) * (αseq k) ^ 2 := by
  intro B u v xIt b h
  have hYne : Y.Nonempty := hSne.mono (feasibleSet_subset_base Y g)
  have hxY : x ∈ Y := feasibleSet_subset_base Y g hx
  have hScl := isClosed_feasibleSet_of_continuous hYcl hgcont
  have hSconv := convex_feasibleSet hYconv hgconv
  have hcore := popov_step_core hYcl hYconv subgradSel d₀ β hgcont hgconv hSne Fhat
    (w₄ := 1) (ζ := ζ) one_pos hζ hmono αseq Nseq ξ ω hx₀ hxY k hα
  dsimp only at hcore
  have hnew := lem_new_seq hScl hSconv b αseq (h₀ := h₀) hx k
  have h_b_split : 2 * αseq k * ⟪b (k + 1), u (k + 1) - x⟫_ℝ =
      2 * αseq k * ⟪b (k + 1), h k - x⟫_ℝ + 2 * αseq k * ⟪b (k + 1), u (k + 1) - h k⟫_ℝ := by
    have hid : ⟪b (k + 1), u (k + 1) - x⟫_ℝ =
        ⟪b (k + 1), h k - x⟫_ℝ + ⟪b (k + 1), u (k + 1) - h k⟫_ℝ := by
      rw [← inner_add_right, add_comm (h k - x), sub_add_sub_cancel]
    rw [hid]; ring
  have huk_mem : u k ∈ Y := popovU_mem hYne hYcl hYconv g subgradSel d₀ β Fhat αseq Nseq ξ ω hx₀ k
  have huk1_mem : u (k + 1) ∈ Y :=
    popovU_mem hYne hYcl hYconv g subgradSel d₀ β Fhat αseq Nseq ξ ω hx₀ (k + 1)
  have hvk_mem : v k ∈ Y := popovV_mem hYne hYcl hYconv g subgradSel d₀ β Fhat αseq Nseq ξ ω hx₀ k
  have hF_diff_le : ‖F (u k) - F (u (k + 1))‖ ≤ B := by
    have hgr := hgrowth (u k) huk_mem (u (k + 1)) huk1_mem
    have hdm := norm_sub_le_sqrt_diam hdiam huk_mem huk1_mem
    have hmul := mul_le_mul_of_nonneg_left hdm hL
    have hfn := norm_nonneg (F xref)
    rw [show B = L * Real.sqrt D + M + ‖F xref‖ from boundedOpConst_def F L M D xref]
    linarith
  have hFx_le : ‖F x‖ ≤ B := norm_le_boundedOpConst hL hxRef hdiam hgrowth hxY
  have hFx_sq : ‖F x‖ ^ 2 ≤ B ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hFx_le 2
  have hB_nn : 0 ≤ B := (norm_nonneg (F x)).trans hFx_le
  have hF_sq_mul : (1 / ζ + 1 / (1 : ℝ)) * ‖F x‖ ^ 2 * (αseq k) ^ 2 ≤
      (1 / ζ + 1) * B ^ 2 * (αseq k) ^ 2 := by
    have hc : 0 ≤ (1 / ζ + 1) * (αseq k) ^ 2 := mul_nonneg (by positivity) (sq_nonneg _)
    nlinarith
  let d : H := v (k + 1) - u (k + 1)
  have h_err_split : 2 * αseq k * ⟪Fhat (u k) (ξ k) - Fhat (u (k + 1)) (ξ (k + 1)), d⟫_ℝ =
      2 * αseq k * ⟪F (u k) - F (u (k + 1)), d⟫_ℝ +
        2 * αseq k * ⟪b (k + 1) - b k, d⟫_ℝ := by
    have hbk : b k = F (u k) - Fhat (u k) (ξ k) := rfl
    have hbk1 : b (k + 1) = F (u (k + 1)) - Fhat (u (k + 1)) (ξ (k + 1)) := rfl
    have heq : Fhat (u k) (ξ k) - Fhat (u (k + 1)) (ξ (k + 1)) =
        (F (u k) - F (u (k + 1))) + (b (k + 1) - b k) := by
      rw [hbk, hbk1]; abel
    rw [heq, inner_add_left]
    ring
  have h_bdiff : 2 * αseq k * ⟪b (k + 1) - b k, d⟫_ℝ ≤
      2 * ‖b (k + 1) - b k‖ ^ 2 * (αseq k) ^ 2 + (1 / 2 : ℝ) * ‖d‖ ^ 2 := by
    have hcs := mul_le_mul_of_nonneg_left (real_inner_le_norm (b (k + 1) - b k) d)
      (by positivity : 0 ≤ 2 * αseq k)
    have hy := two_mul_le_sq_div_add_mul_sq (a := αseq k * ‖b (k + 1) - b k‖) (b := ‖d‖)
      (w := 1 / 2) (by norm_num)
    have halg : (αseq k * ‖b (k + 1) - b k‖) ^ 2 / (1 / 2 : ℝ) =
        2 * ‖b (k + 1) - b k‖ ^ 2 * (αseq k) ^ 2 := by ring
    linarith
  have h_Fdiff : 2 * αseq k * ⟪F (u k) - F (u (k + 1)), d⟫_ℝ ≤
      2 * B ^ 2 * (αseq k) ^ 2 + (1 / 2 : ℝ) * ‖d‖ ^ 2 := by
    have hcs := real_inner_le_norm (F (u k) - F (u (k + 1))) d
    have hmul : 2 * αseq k * ⟪F (u k) - F (u (k + 1)), d⟫_ℝ ≤
        2 * (αseq k * B) * ‖d‖ := by
      have h1 := mul_le_mul_of_nonneg_left (hcs.trans
        (mul_le_mul_of_nonneg_right hF_diff_le (norm_nonneg d))) (by positivity : 0 ≤ 2 * αseq k)
      linarith
    have hy := two_mul_le_sq_div_add_mul_sq (a := αseq k * B) (b := ‖d‖)
      (w := 1 / 2) (by norm_num)
    have halg : (αseq k * B) ^ 2 / (1 / 2 : ℝ) = 2 * B ^ 2 * (αseq k) ^ 2 := by ring
    linarith
  have hfeas : ‖xIt k - x‖ ^ 2 ≤ ‖v k - x‖ ^ 2 - (β * (2 - β) / M_g ^ 2) *
      ∑ i ∈ Finset.Icc 1 (Nseq k),
        (max (g (ω k i)
          (feasIter Y g subgradSel d₀ β (v k) (fun i ↦ ω k i) (i - 1))) 0) ^ 2 := by
    have hk_eq : k = (k - 1) + 1 := by omega
    have hxk_eq : xIt k = feasIter Y g subgradSel d₀ β (v k) (fun i ↦ ω k i) (Nseq k) := by
      dsimp [xIt, v]; conv_lhs => rw [hk_eq, popovX_succ, ← hk_eq]
    rw [hxk_eq]
    exact feasIter_norm_sq_le hYcl hYconv d₀ hβ₀ hβ₂ hgcont hgconv hsel hbd hvk_mem hx
      (fun i ↦ ω k i) (Nseq k)
  linarith [hcore, hnew, h_b_split, hF_sq_mul, h_err_split, h_bdiff, h_Fdiff, hfeas]

/-- **Repaired Lemma:** combined Popov and feasibility one-step
inequality for `1 ≤ k`, with coefficients `(1 / ζ + 3) * B^2 + 5 * ‖b̄_{k+1}‖^2 + 4 * ‖b̄_k‖^2`.
-/
theorem lem_Popov2 {Y : Set H} (hYcl : IsClosed Y) (hYconv : Convex ℝ Y)
    {g : α → H → ℝ} {subgradSel : α → H → H} (d₀ : H) {β M_g D : ℝ}
    (hβ₀ : 0 < β) (hβ₂ : β < 2) (hgcont : ∀ a, Continuous (g a))
    (hgconv : ∀ a, ConvexOn ℝ Set.univ (g a))
    (hsel : ∀ a, ∀ z ∈ Y, 0 < max (g a z) 0 →
      subgradSel a z ∈ Optimization.hilbertSubdiff (fun y ↦ max (g a y) 0) z)
    (hbd : ∀ a, ∀ z ∈ Y, ∀ d ∈ Optimization.hilbertSubdiff (g a) z, ‖d‖ ≤ M_g)
    (hSne : (feasibleSet Y g).Nonempty) (hdiam : ∀ u ∈ Y, ∀ v ∈ Y, ‖u - v‖ ^ 2 ≤ D)
    {F : H → H} (Fhat : H → Ξ → H) {L M ζ : ℝ} (hL : 0 ≤ L) (hζ : 0 < ζ)
    (hmono : GameTheory.IsMonotoneOperatorOn Y F)
    (hgrowth : ∀ u ∈ Y, ∀ v ∈ Y, ‖F u - F v‖ ≤ L * ‖u - v‖ + M)
    {xref : H} (hxRef : xref ∈ Y)
    (αseq : ℕ → ℝ) (Nseq : ℕ → ℕ) (ξ : ℕ → Ξ) (ω : ℕ → ℕ → α)
    {x₀ h₀ x : H} (hx₀ : x₀ ∈ Y) (hx : x ∈ feasibleSet Y g) {k : ℕ} (hk : 1 ≤ k)
    (hα : 0 < αseq k) :
    let B : ℝ := boundedOpConst F L M D xref
    let u := popovU Y g subgradSel d₀ β Fhat αseq Nseq ξ ω x₀
    let v := popovV Y g subgradSel d₀ β Fhat αseq Nseq ξ ω x₀
    let xIt := popovX Y g subgradSel d₀ β Fhat αseq Nseq ξ ω x₀
    let b := popovErr Y g subgradSel d₀ β F Fhat αseq Nseq ξ ω x₀
    let h := projErrSeq (feasibleSet Y g) b αseq h₀
    2 * αseq k * ⟪F x, Optimization.metricProj (feasibleSet Y g) (xIt k) - x⟫_ℝ ≤
      ‖v k - x‖ ^ 2 - ‖v (k + 1) - x‖ ^ 2 + ‖h k - x‖ ^ 2 - ‖h (k + 1) - x‖ ^ 2 -
        (β * (2 - β) / M_g ^ 2) * ∑ i ∈ Finset.Icc 1 (Nseq k),
          (max (g (ω k i)
            (feasIter Y g subgradSel d₀ β (v k) (fun i ↦ ω k i) (i - 1))) 0) ^ 2 +
        ζ * Metric.infDist (xIt k) (feasibleSet Y g) ^ 2 +
        2 * αseq k * ⟪b (k + 1), u (k + 1) - h k⟫_ℝ +
        ((1 / ζ + 3) * B ^ 2 + 5 * ‖b (k + 1)‖ ^ 2 + 4 * ‖b k‖ ^ 2) * (αseq k) ^ 2 := by
  intro B u v xIt b h
  have hdiff := lem_Popov2_diff hYcl hYconv d₀ hβ₀ hβ₂ hgcont hgconv hsel hbd hSne hdiam Fhat
    hL hζ hmono hgrowth hxRef αseq Nseq ξ ω (h₀ := h₀) hx₀ hx hk hα
  dsimp only at hdiff
  have hdiff_sq : ‖b (k + 1) - b k‖ ^ 2 ≤ 2 * ‖b (k + 1)‖ ^ 2 + 2 * ‖b k‖ ^ 2 := by
    have h1 := pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le (b (k + 1)) (b k)) 2
    nlinarith [sq_nonneg (‖b (k + 1)‖ - ‖b k‖)]
  have hsq_α : 0 ≤ (αseq k) ^ 2 := sq_nonneg _
  nlinarith

end PopovPathwise

section PopovFiltration

variable {Ω Ξ α : Type*} [mΞ : MeasurableSpace Ξ] [mα : MeasurableSpace α]

/-- Outer Popov filtration `ℱ_k^x` at the end of step `k`: `ℱ_0^x = m₀`, and
`ℱ_{k+1}^x = feasFilt (popovFiltV k) (ω (k+1)) (Nseq (k+1))`. -/
@[instance_reducible]
def popovFiltX (m₀ : MeasurableSpace Ω) (ξ : ℕ → Ω → Ξ) (ω : ℕ → ℕ → Ω → α)
    (Nseq : ℕ → ℕ) : ℕ → MeasurableSpace Ω
  | 0 => m₀
  | k + 1 => feasFilt
      ((popovFiltX m₀ ξ ω Nseq k ⊔ mΞ.comap (ξ k)) ⊔ mΞ.comap (ξ (k + 1)))
      (ω (k + 1)) (Nseq (k + 1))

/-- Pre-`v_{k+1}` Popov filtration `popovFiltX k ⊔ comap (ξ k)` (making `u_{k+1}` measurable). -/
@[instance_reducible]
def popovFiltU (m₀ : MeasurableSpace Ω) (ξ : ℕ → Ω → Ξ) (ω : ℕ → ℕ → Ω → α)
    (Nseq : ℕ → ℕ) (k : ℕ) : MeasurableSpace Ω :=
  popovFiltX m₀ ξ ω Nseq k ⊔ mΞ.comap (ξ k)

/-- Post-`v_{k+1}` Popov filtration `popovFiltU k ⊔ comap (ξ (k + 1))`. -/
@[instance_reducible]
def popovFiltV (m₀ : MeasurableSpace Ω) (ξ : ℕ → Ω → Ξ) (ω : ℕ → ℕ → Ω → α)
    (Nseq : ℕ → ℕ) (k : ℕ) : MeasurableSpace Ω :=
  popovFiltU m₀ ξ ω Nseq k ⊔ mΞ.comap (ξ (k + 1))

/-- Base value `popovFiltX m₀ ξ ω Nseq 0 = m₀`. -/
@[simp, grind =]
theorem popovFiltX_zero (m₀ : MeasurableSpace Ω) (ξ : ℕ → Ω → Ξ) (ω : ℕ → ℕ → Ω → α)
    (Nseq : ℕ → ℕ) :
    popovFiltX m₀ ξ ω Nseq 0 = m₀ := by
  unfold popovFiltX; rfl

/-- Definitional unfolding of `popovFiltU`. -/
theorem popovFiltU_def (m₀ : MeasurableSpace Ω) (ξ : ℕ → Ω → Ξ) (ω : ℕ → ℕ → Ω → α)
    (Nseq : ℕ → ℕ) (k : ℕ) :
    popovFiltU m₀ ξ ω Nseq k = popovFiltX m₀ ξ ω Nseq k ⊔ mΞ.comap (ξ k) := by
  unfold popovFiltU; rfl

/-- Definitional unfolding of `popovFiltV`. -/
theorem popovFiltV_def (m₀ : MeasurableSpace Ω) (ξ : ℕ → Ω → Ξ) (ω : ℕ → ℕ → Ω → α)
    (Nseq : ℕ → ℕ) (k : ℕ) :
    popovFiltV m₀ ξ ω Nseq k = popovFiltU m₀ ξ ω Nseq k ⊔ mΞ.comap (ξ (k + 1)) := by
  unfold popovFiltV; rfl

/-- Recursive step
`popovFiltX ... (k + 1) = feasFilt (popovFiltV ... k) (ω (k + 1)) (Nseq (k + 1))`. -/
@[simp, grind =]
theorem popovFiltX_succ (m₀ : MeasurableSpace Ω) (ξ : ℕ → Ω → Ξ) (ω : ℕ → ℕ → Ω → α)
    (Nseq : ℕ → ℕ) (k : ℕ) :
    popovFiltX m₀ ξ ω Nseq (k + 1) =
      feasFilt (popovFiltV m₀ ξ ω Nseq k) (ω (k + 1)) (Nseq (k + 1)) := by
  rw [popovFiltX.eq_2, popovFiltV_def, popovFiltU_def]

/-- `popovFiltX k ≤ popovFiltU k`. -/
theorem popovFiltX_le_popovFiltU (m₀ : MeasurableSpace Ω) (ξ : ℕ → Ω → Ξ)
    (ω : ℕ → ℕ → Ω → α) (Nseq : ℕ → ℕ) (k : ℕ) :
    popovFiltX m₀ ξ ω Nseq k ≤ popovFiltU m₀ ξ ω Nseq k := by
  rw [popovFiltU_def]; exact le_sup_left

/-- `popovFiltU k ≤ popovFiltV k`. -/
theorem popovFiltU_le_popovFiltV (m₀ : MeasurableSpace Ω) (ξ : ℕ → Ω → Ξ)
    (ω : ℕ → ℕ → Ω → α) (Nseq : ℕ → ℕ) (k : ℕ) :
    popovFiltU m₀ ξ ω Nseq k ≤ popovFiltV m₀ ξ ω Nseq k := by
  rw [popovFiltV_def]; exact le_sup_left

/-- `popovFiltV k ≤ popovFiltX (k + 1)`. -/
theorem popovFiltV_le_popovFiltX_succ (m₀ : MeasurableSpace Ω) (ξ : ℕ → Ω → Ξ)
    (ω : ℕ → ℕ → Ω → α) (Nseq : ℕ → ℕ) (k : ℕ) :
    popovFiltV m₀ ξ ω Nseq k ≤ popovFiltX m₀ ξ ω Nseq (k + 1) := by
  rw [popovFiltX_succ]
  simpa [feasFilt_zero] using feasFilt_mono (popovFiltV m₀ ξ ω Nseq k) (ω (k + 1))
    (Nat.zero_le (Nseq (k + 1)))

/-- `popovFiltX` is monotone in `k`. -/
theorem popovFiltX_mono (m₀ : MeasurableSpace Ω) (ξ : ℕ → Ω → Ξ) (ω : ℕ → ℕ → Ω → α)
    (Nseq : ℕ → ℕ) : Monotone (popovFiltX m₀ ξ ω Nseq) :=
  monotone_nat_of_le_succ fun k ↦
    (popovFiltX_le_popovFiltU m₀ ξ ω Nseq k).trans
      ((popovFiltU_le_popovFiltV m₀ ξ ω Nseq k).trans
        (popovFiltV_le_popovFiltX_succ m₀ ξ ω Nseq k))

/-- For `1 ≤ k`, `ξ k` is already in `popovFiltX k`, so `popovFiltU k = popovFiltX k`. -/
theorem popovFiltU_eq_popovFiltX_of_pos (m₀ : MeasurableSpace Ω) (ξ : ℕ → Ω → Ξ)
    (ω : ℕ → ℕ → Ω → α) (Nseq : ℕ → ℕ) {k : ℕ} (hk : 1 ≤ k) :
    popovFiltU m₀ ξ ω Nseq k = popovFiltX m₀ ξ ω Nseq k := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hk)
  rw [popovFiltU_def]
  refine sup_eq_left.mpr ?_
  have h1 : mΞ.comap (ξ (m + 1)) ≤ popovFiltV m₀ ξ ω Nseq m := by
    rw [popovFiltV_def]; exact le_sup_right
  exact h1.trans (popovFiltV_le_popovFiltX_succ m₀ ξ ω Nseq m)

/-- Each `popovFiltX k` is a sub-σ-algebra of `mΩ` under measurability up to `k`. -/
theorem popovFiltX_le {m₀ : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] (hm₀ : m₀ ≤ mΩ)
    {ξ : ℕ → Ω → Ξ} {ω : ℕ → ℕ → Ω → α} {Nseq : ℕ → ℕ} {T : ℕ}
    (hξ : ∀ j ≤ T, Measurable (ξ j))
    (hω : ∀ t ∈ Finset.Icc 1 T, ∀ i ∈ Finset.Icc 1 (Nseq t), Measurable (ω t i))
    {k : ℕ} (hk : k ≤ T) :
    popovFiltX m₀ ξ ω Nseq k ≤ mΩ := by
  induction k with
  | zero => simpa using hm₀
  | succ m ih =>
      rw [popovFiltX_succ, popovFiltV_def, popovFiltU_def]
      have hm_le : m ≤ T := Nat.le_of_succ_le hk
      have hV_le : (popovFiltX m₀ ξ ω Nseq m ⊔ mΞ.comap (ξ m)) ⊔ mΞ.comap (ξ (m + 1)) ≤ mΩ :=
        sup_le (sup_le (ih hm_le) (hξ m hm_le).comap_le) (hξ (m + 1) hk).comap_le
      have hm1_mem : m + 1 ∈ Finset.Icc 1 T := Finset.mem_Icc.mpr ⟨Nat.succ_pos m, hk⟩
      exact feasFilt_le hV_le fun j hj1 hjN ↦ hω (m + 1) hm1_mem j (Finset.mem_Icc.mpr ⟨hj1, hjN⟩)

/-- `popovFiltU k ≤ mΩ` under measurability up to `k`. -/
theorem popovFiltU_le {m₀ : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] (hm₀ : m₀ ≤ mΩ)
    {ξ : ℕ → Ω → Ξ} {ω : ℕ → ℕ → Ω → α} {Nseq : ℕ → ℕ} {T k : ℕ}
    (hξ : ∀ j ≤ T, Measurable (ξ j))
    (hω : ∀ t ∈ Finset.Icc 1 T, ∀ i ∈ Finset.Icc 1 (Nseq t), Measurable (ω t i))
    (hk : k ≤ T) :
    popovFiltU m₀ ξ ω Nseq k ≤ mΩ := by
  rw [popovFiltU_def]
  exact sup_le (popovFiltX_le hm₀ hξ hω hk) (hξ k hk).comap_le

/-- `popovFiltV k ≤ mΩ` under measurability up to `k + 1`. -/
theorem popovFiltV_le {m₀ : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] (hm₀ : m₀ ≤ mΩ)
    {ξ : ℕ → Ω → Ξ} {ω : ℕ → ℕ → Ω → α} {Nseq : ℕ → ℕ} {T k : ℕ}
    (hξ : ∀ j ≤ T + 1, Measurable (ξ j))
    (hω : ∀ t ∈ Finset.Icc 1 T, ∀ i ∈ Finset.Icc 1 (Nseq t), Measurable (ω t i))
    (hk : k ≤ T) :
    popovFiltV m₀ ξ ω Nseq k ≤ mΩ := by
  rw [popovFiltV_def]
  exact sup_le (popovFiltU_le hm₀ (fun j hj ↦ hξ j (hj.trans (Nat.le_succ T))) hω hk)
    (hξ (k + 1) (Nat.succ_le_succ hk)).comap_le

section PopovVectorMeasurability

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]

private lemma measurable_popovXU_filt {m₀ : MeasurableSpace Ω} {Y : Set H}
    {g : α → H → ℝ} {subgradSel : α → H → H} (d₀ : H) (β : ℝ)
    (hg : Measurable (Function.uncurry g)) (hsel : Measurable (Function.uncurry subgradSel))
    {Fhat : H → Ξ → H} (hFhat : Measurable (Function.uncurry Fhat))
    (αseq : ℕ → ℝ) (Nseq : ℕ → ℕ) (ξ : ℕ → Ω → Ξ) (ω : ℕ → ℕ → Ω → α)
    {x₀ : Ω → H} (hx₀ : Measurable[m₀] x₀) (k : ℕ) :
    Measurable[popovFiltX m₀ ξ ω Nseq k]
        (fun s ↦ popovX Y g subgradSel d₀ β Fhat αseq Nseq
          (fun j ↦ ξ j s) (fun t i ↦ ω t i s) (x₀ s) k) ∧
      Measurable[popovFiltX m₀ ξ ω Nseq k]
        (fun s ↦ popovU Y g subgradSel d₀ β Fhat αseq Nseq
          (fun j ↦ ξ j s) (fun t i ↦ ω t i s) (x₀ s) k) := by
  induction k with
  | zero =>
      have hx : (fun s ↦ popovX Y g subgradSel d₀ β Fhat αseq Nseq
          (fun j ↦ ξ j s) (fun t i ↦ ω t i s) (x₀ s) 0) = x₀ := by
        ext s; exact popovX_zero _ _ _ _ _ _ _ _ _ _ _
      have hu : (fun s ↦ popovU Y g subgradSel d₀ β Fhat αseq Nseq
          (fun j ↦ ξ j s) (fun t i ↦ ω t i s) (x₀ s) 0) = x₀ := by
        ext s; exact popovU_zero _ _ _ _ _ _ _ _ _ _ _
      rw [hx, hu, popovFiltX_zero]; exact ⟨hx₀, hx₀⟩
  | succ m ih =>
      have hξm_U : Measurable[popovFiltU m₀ ξ ω Nseq m] (ξ m) := by
        rw [popovFiltU_def]; exact (measurable_iff_comap_le.mpr le_rfl).mono le_sup_right le_rfl
      have hxm_U := ih.1.mono (popovFiltX_le_popovFiltU m₀ ξ ω Nseq m) le_rfl
      have hum_U := ih.2.mono (popovFiltX_le_popovFiltU m₀ ξ ω Nseq m) le_rfl
      have hu_U : Measurable[popovFiltU m₀ ξ ω Nseq m]
          (fun s ↦ popovU Y g subgradSel d₀ β Fhat αseq Nseq
            (fun j ↦ ξ j s) (fun t i ↦ ω t i s) (x₀ s) (m + 1)) := by
        have heq : (fun s ↦ popovU Y g subgradSel d₀ β Fhat αseq Nseq
            (fun j ↦ ξ j s) (fun t i ↦ ω t i s) (x₀ s) (m + 1)) = fun s ↦
            Optimization.metricProj Y (popovX Y g subgradSel d₀ β Fhat αseq Nseq
              (fun j ↦ ξ j s) (fun t i ↦ ω t i s) (x₀ s) m -
              αseq m • Fhat (popovU Y g subgradSel d₀ β Fhat αseq Nseq
                (fun j ↦ ξ j s) (fun t i ↦ ω t i s) (x₀ s) m) (ξ m s)) := by
          ext s; exact popovU_succ _ _ _ _ _ _ _ _ _ _ _ m
        rw [heq]
        exact (Optimization.continuous_metricProj Y).measurable.comp
          (hxm_U.sub ((hFhat.comp (hum_U.prodMk hξm_U)).const_smul (αseq m)))
      have hξm1_V : Measurable[popovFiltV m₀ ξ ω Nseq m] (ξ (m + 1)) := by
        rw [popovFiltV_def]; exact (measurable_iff_comap_le.mpr le_rfl).mono le_sup_right le_rfl
      have hxm_V := hxm_U.mono (popovFiltU_le_popovFiltV m₀ ξ ω Nseq m) le_rfl
      have hu_V := hu_U.mono (popovFiltU_le_popovFiltV m₀ ξ ω Nseq m) le_rfl
      have hv_V : Measurable[popovFiltV m₀ ξ ω Nseq m]
          (fun s ↦ popovV Y g subgradSel d₀ β Fhat αseq Nseq
            (fun j ↦ ξ j s) (fun t i ↦ ω t i s) (x₀ s) (m + 1)) := by
        have heq : (fun s ↦ popovV Y g subgradSel d₀ β Fhat αseq Nseq
            (fun j ↦ ξ j s) (fun t i ↦ ω t i s) (x₀ s) (m + 1)) = fun s ↦
            Optimization.metricProj Y (popovX Y g subgradSel d₀ β Fhat αseq Nseq
              (fun j ↦ ξ j s) (fun t i ↦ ω t i s) (x₀ s) m -
              αseq m • Fhat (popovU Y g subgradSel d₀ β Fhat αseq Nseq
                (fun j ↦ ξ j s) (fun t i ↦ ω t i s) (x₀ s) (m + 1)) (ξ (m + 1) s)) := by
          ext s; exact popovV_succ _ _ _ _ _ _ _ _ _ _ _ m
        rw [heq]
        exact (Optimization.continuous_metricProj Y).measurable.comp
          (hxm_V.sub ((hFhat.comp (hu_V.prodMk hξm1_V)).const_smul (αseq m)))
      have heq_x : (fun s ↦ popovX Y g subgradSel d₀ β Fhat αseq Nseq
          (fun j ↦ ξ j s) (fun t i ↦ ω t i s) (x₀ s) (m + 1)) = fun s ↦
          feasIter Y g subgradSel d₀ β (popovV Y g subgradSel d₀ β Fhat αseq Nseq
            (fun j ↦ ξ j s) (fun t i ↦ ω t i s) (x₀ s) (m + 1))
            (fun i ↦ ω (m + 1) i s) (Nseq (m + 1)) := by
        ext s; exact popovX_succ _ _ _ _ _ _ _ _ _ _ _ m
      rw [heq_x, popovFiltX_succ]
      exact ⟨measurable_feasIter_filt d₀ β hg hsel hv_V (ω (m + 1)) (Nseq (m + 1)),
        hu_V.mono (by rw [← popovFiltX_succ]; exact popovFiltV_le_popovFiltX_succ _ _ _ _ m)
          le_rfl⟩

/-- Filtration measurability of `popovX ... k` with respect to `popovFiltX ... k`. -/
theorem measurable_popovX_filt {m₀ : MeasurableSpace Ω} {Y : Set H}
    {g : α → H → ℝ} {subgradSel : α → H → H} (d₀ : H) (β : ℝ)
    (hg : Measurable (Function.uncurry g)) (hsel : Measurable (Function.uncurry subgradSel))
    {Fhat : H → Ξ → H} (hFhat : Measurable (Function.uncurry Fhat))
    (αseq : ℕ → ℝ) (Nseq : ℕ → ℕ) (ξ : ℕ → Ω → Ξ) (ω : ℕ → ℕ → Ω → α)
    {x₀ : Ω → H} (hx₀ : Measurable[m₀] x₀) (k : ℕ) :
    Measurable[popovFiltX m₀ ξ ω Nseq k]
      (fun s ↦ popovX Y g subgradSel d₀ β Fhat αseq Nseq
        (fun j ↦ ξ j s) (fun t i ↦ ω t i s) (x₀ s) k) :=
  (measurable_popovXU_filt d₀ β hg hsel hFhat αseq Nseq ξ ω hx₀ k).1

/-- Filtration measurability of `popovU ... k` with respect to `popovFiltX ... k`. -/
theorem measurable_popovU_filt {m₀ : MeasurableSpace Ω} {Y : Set H}
    {g : α → H → ℝ} {subgradSel : α → H → H} (d₀ : H) (β : ℝ)
    (hg : Measurable (Function.uncurry g)) (hsel : Measurable (Function.uncurry subgradSel))
    {Fhat : H → Ξ → H} (hFhat : Measurable (Function.uncurry Fhat))
    (αseq : ℕ → ℝ) (Nseq : ℕ → ℕ) (ξ : ℕ → Ω → Ξ) (ω : ℕ → ℕ → Ω → α)
    {x₀ : Ω → H} (hx₀ : Measurable[m₀] x₀) (k : ℕ) :
    Measurable[popovFiltX m₀ ξ ω Nseq k]
      (fun s ↦ popovU Y g subgradSel d₀ β Fhat αseq Nseq
        (fun j ↦ ξ j s) (fun t i ↦ ω t i s) (x₀ s) k) :=
  (measurable_popovXU_filt d₀ β hg hsel hFhat αseq Nseq ξ ω hx₀ k).2

/-- Measurability of `popovU ... (k + 1)` with respect to `popovFiltU m₀ ξ ω Nseq k`. -/
theorem measurable_popovU_succ_filt {m₀ : MeasurableSpace Ω} {Y : Set H}
    {g : α → H → ℝ} {subgradSel : α → H → H} (d₀ : H) (β : ℝ)
    (hg : Measurable (Function.uncurry g)) (hsel : Measurable (Function.uncurry subgradSel))
    {Fhat : H → Ξ → H} (hFhat : Measurable (Function.uncurry Fhat))
    (αseq : ℕ → ℝ) (Nseq : ℕ → ℕ) (ξ : ℕ → Ω → Ξ) (ω : ℕ → ℕ → Ω → α)
    {x₀ : Ω → H} (hx₀ : Measurable[m₀] x₀) (k : ℕ) :
    Measurable[popovFiltU m₀ ξ ω Nseq k]
      (fun s ↦ popovU Y g subgradSel d₀ β Fhat αseq Nseq
        (fun j ↦ ξ j s) (fun t i ↦ ω t i s) (x₀ s) (k + 1)) := by
  have hξk : Measurable[popovFiltU m₀ ξ ω Nseq k] (ξ k) := by
    rw [popovFiltU_def]; exact (measurable_iff_comap_le.mpr le_rfl).mono le_sup_right le_rfl
  have hxk := (measurable_popovX_filt (Y := Y) (g := g) (subgradSel := subgradSel)
    d₀ β hg hsel hFhat αseq Nseq ξ ω hx₀ k).mono (popovFiltX_le_popovFiltU m₀ ξ ω Nseq k) le_rfl
  have huk := (measurable_popovU_filt (Y := Y) (g := g) (subgradSel := subgradSel)
    d₀ β hg hsel hFhat αseq Nseq ξ ω hx₀ k).mono (popovFiltX_le_popovFiltU m₀ ξ ω Nseq k) le_rfl
  have heq : (fun s ↦ popovU Y g subgradSel d₀ β Fhat αseq Nseq
      (fun j ↦ ξ j s) (fun t i ↦ ω t i s) (x₀ s) (k + 1)) = fun s ↦
      Optimization.metricProj Y (popovX Y g subgradSel d₀ β Fhat αseq Nseq
        (fun j ↦ ξ j s) (fun t i ↦ ω t i s) (x₀ s) k -
        αseq k • Fhat (popovU Y g subgradSel d₀ β Fhat αseq Nseq
          (fun j ↦ ξ j s) (fun t i ↦ ω t i s) (x₀ s) k) (ξ k s)) := by
    ext s; exact popovU_succ _ _ _ _ _ _ _ _ _ _ _ k
  rw [heq]
  exact (Optimization.continuous_metricProj Y).measurable.comp
    (hxk.sub ((hFhat.comp (huk.prodMk hξk)).const_smul (αseq k)))

/-- Measurability of `popovV ... (k + 1)` with respect to `popovFiltV m₀ ξ ω Nseq k`. -/
theorem measurable_popovV_succ_filt {m₀ : MeasurableSpace Ω} {Y : Set H}
    {g : α → H → ℝ} {subgradSel : α → H → H} (d₀ : H) (β : ℝ)
    (hg : Measurable (Function.uncurry g)) (hsel : Measurable (Function.uncurry subgradSel))
    {Fhat : H → Ξ → H} (hFhat : Measurable (Function.uncurry Fhat))
    (αseq : ℕ → ℝ) (Nseq : ℕ → ℕ) (ξ : ℕ → Ω → Ξ) (ω : ℕ → ℕ → Ω → α)
    {x₀ : Ω → H} (hx₀ : Measurable[m₀] x₀) (k : ℕ) :
    Measurable[popovFiltV m₀ ξ ω Nseq k]
      (fun s ↦ popovV Y g subgradSel d₀ β Fhat αseq Nseq
        (fun j ↦ ξ j s) (fun t i ↦ ω t i s) (x₀ s) (k + 1)) := by
  have hξk1 : Measurable[popovFiltV m₀ ξ ω Nseq k] (ξ (k + 1)) := by
    rw [popovFiltV_def]; exact (measurable_iff_comap_le.mpr le_rfl).mono le_sup_right le_rfl
  have hxk := (measurable_popovX_filt (Y := Y) (g := g) (subgradSel := subgradSel)
    d₀ β hg hsel hFhat αseq Nseq ξ ω hx₀ k).mono
    ((popovFiltX_le_popovFiltU m₀ ξ ω Nseq k).trans (popovFiltU_le_popovFiltV m₀ ξ ω Nseq k))
    le_rfl
  have huk1 := (measurable_popovU_succ_filt (Y := Y) (g := g) (subgradSel := subgradSel)
    d₀ β hg hsel hFhat αseq Nseq ξ ω hx₀ k).mono (popovFiltU_le_popovFiltV m₀ ξ ω Nseq k) le_rfl
  have heq : (fun s ↦ popovV Y g subgradSel d₀ β Fhat αseq Nseq
      (fun j ↦ ξ j s) (fun t i ↦ ω t i s) (x₀ s) (k + 1)) = fun s ↦
      Optimization.metricProj Y (popovX Y g subgradSel d₀ β Fhat αseq Nseq
        (fun j ↦ ξ j s) (fun t i ↦ ω t i s) (x₀ s) k -
        αseq k • Fhat (popovU Y g subgradSel d₀ β Fhat αseq Nseq
          (fun j ↦ ξ j s) (fun t i ↦ ω t i s) (x₀ s) (k + 1)) (ξ (k + 1) s)) := by
    ext s; exact popovV_succ _ _ _ _ _ _ _ _ _ _ _ k
  rw [heq]
  exact (Optimization.continuous_metricProj Y).measurable.comp
    (hxk.sub ((hFhat.comp (huk1.prodMk hξk1)).const_smul (αseq k)))

/-- Filtration measurability of `projErrSeq` driven by `popovFiltV`-measurable errors `err (k + 1)`.
-/
theorem measurable_projErrSeq_popov {m₀ : MeasurableSpace Ω} (S : Set H)
    (ξ : ℕ → Ω → Ξ) (ω : ℕ → ℕ → Ω → α) (Nseq : ℕ → ℕ)
    {err : ℕ → Ω → H} (herr : ∀ k : ℕ, Measurable[popovFiltV m₀ ξ ω Nseq k] (err (k + 1)))
    (αseq : ℕ → ℝ) (h₀ : H) (k : ℕ) :
    Measurable[popovFiltX m₀ ξ ω Nseq k] (fun s ↦ projErrSeq S (fun j ↦ err j s) αseq h₀ k) := by
  induction k with
  | zero =>
      have heq : (fun s ↦ projErrSeq S (fun j ↦ err j s) αseq h₀ 0) = fun _ ↦ h₀ := by
        ext s; exact projErrSeq_zero _ _ _ _
      rw [heq]; exact measurable_const
  | succ m ih =>
      have hm_V : Measurable[popovFiltV m₀ ξ ω Nseq m]
          (fun s ↦ projErrSeq S (fun j ↦ err j s) αseq h₀ m) :=
        ih.mono ((popovFiltX_le_popovFiltU m₀ ξ ω Nseq m).trans
          (popovFiltU_le_popovFiltV m₀ ξ ω Nseq m)) le_rfl
      have hsucc : Measurable[popovFiltV m₀ ξ ω Nseq m]
          (fun s ↦ Optimization.metricProj S
            (projErrSeq S (fun j ↦ err j s) αseq h₀ m - αseq m • err (m + 1) s)) :=
        (Optimization.continuous_metricProj S).measurable.comp
          (hm_V.sub ((herr m).const_smul (αseq m)))
      have heq : (fun s ↦ projErrSeq S (fun j ↦ err j s) αseq h₀ (m + 1)) =
          fun s ↦ Optimization.metricProj S
            (projErrSeq S (fun j ↦ err j s) αseq h₀ m - αseq m • err (m + 1) s) := by
        ext s; exact projErrSeq_succ _ _ _ _ m
      rw [heq]
      exact hsucc.mono (popovFiltV_le_popovFiltX_succ m₀ ξ ω Nseq m) le_rfl

end PopovVectorMeasurability

end PopovFiltration

section PopovL2Aux

variable {H α Ξ Ω : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]
  [mα : MeasurableSpace α] [mΞ : MeasurableSpace Ξ]
  {m : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- L2 version of `stochError_inner_integrable_and_integral_eq_zero`: replaces uniform boundedness
of `W` with square-integrability `Integrable (fun s ↦ ‖W s‖ ^ 2) P`. -/
theorem stochError_inner_L2_integrable_and_integral_eq_zero
    (hm : m ≤ mΩ) {Y : Set H} (hY_meas : MeasurableSet Y) {F : H → H} {Fhat : H → Ξ → H}
    {σ : ℝ} (hF_meas : Measurable F) (hFhat_meas : Measurable (Function.uncurry Fhat))
    {U W : Ω → H} (hU_meas : Measurable[m] U) (hW_meas : Measurable[m] W)
    (hU_mem : ∀ s, U s ∈ Y) (hW_L2 : Integrable (fun s ↦ ‖W s‖ ^ 2) P)
    {ξ : Ω → Ξ} (hξ_meas : Measurable ξ) (hindep : Indep (mΞ.comap ξ) m P)
    (hFhat_int : ∀ x ∈ Y, Integrable (fun s ↦ Fhat x (ξ s)) P)
    (hunbiased : ∀ x ∈ Y, ∫ s, Fhat x (ξ s) ∂P = F x)
    (hInt : ∀ x ∈ Y, Integrable (fun s ↦ ‖Fhat x (ξ s) - F x‖ ^ 2) P)
    (hvar : ∀ x ∈ Y, ∫ s, ‖Fhat x (ξ s) - F x‖ ^ 2 ∂P ≤ σ ^ 2) :
    Integrable (fun s ↦ ⟪F (U s) - Fhat (U s) (ξ s), W s⟫_ℝ) P ∧
      ∫ s, ⟪F (U s) - Fhat (U s) (ξ s), W s⟫_ℝ ∂P = 0 := by
  have hsq_int := (stochError_sq_integrable_and_integral_le hm hY_meas hF_meas hFhat_meas
    hU_meas hU_mem hξ_meas hindep hInt hvar).1
  have hU_amb : Measurable U := hU_meas.mono hm le_rfl
  have hW_amb : Measurable W := hW_meas.mono hm le_rfl
  have hinner_meas : Measurable (fun s ↦ ⟪F (U s) - Fhat (U s) (ξ s), W s⟫_ℝ) :=
    continuous_inner.measurable.comp
      (((hF_meas.comp hU_amb).sub (hFhat_meas.comp (hU_amb.prodMk hξ_meas))).prodMk hW_amb)
  have hint_dom : Integrable (fun s ↦ (2⁻¹ : ℝ) *
      (‖F (U s) - Fhat (U s) (ξ s)‖ ^ 2 + ‖W s‖ ^ 2)) P :=
    (hsq_int.add hW_L2).const_mul (2⁻¹ : ℝ)
  have hint_inner : Integrable (fun s ↦ ⟪F (U s) - Fhat (U s) (ξ s), W s⟫_ℝ) P := by
    refine hint_dom.mono' hinner_meas.aestronglyMeasurable (ae_of_all P fun s ↦ ?_)
    have h1 : ‖⟪F (U s) - Fhat (U s) (ξ s), W s⟫_ℝ‖ =
        |⟪F (U s) - Fhat (U s) (ξ s), W s⟫_ℝ| := Real.norm_eq_abs _
    have h2 : |⟪F (U s) - Fhat (U s) (ξ s), W s⟫_ℝ| ≤
        ‖F (U s) - Fhat (U s) (ξ s)‖ * ‖W s‖ := abs_real_inner_le_norm _ _
    have h3 : ‖F (U s) - Fhat (U s) (ξ s)‖ * ‖W s‖ ≤
        (2⁻¹ : ℝ) * (‖F (U s) - Fhat (U s) (ξ s)‖ ^ 2 + ‖W s‖ ^ 2) := by
      nlinarith [sq_nonneg (‖F (U s) - Fhat (U s) (ξ s)‖ - ‖W s‖)]
    exact h1.trans_le (h2.trans h3)
  refine ⟨hint_inner, ?_⟩
  let f : (H × H) × Ξ → ℝ := fun p ↦ ⟪F p.1.1 - Fhat p.1.1 p.2, p.1.2⟫_ℝ
  have hf_meas : StronglyMeasurable f :=
    (continuous_inner.measurable.comp
      (((hF_meas.comp (measurable_fst.comp measurable_fst)).sub
        (hFhat_meas.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd))).prodMk
        (measurable_snd.comp measurable_fst))).stronglyMeasurable
  have hfreeze := TauCeti.Probability.condExp_comp_prodMk_ae_eq_integral_of_indep
    hm (hU_meas.prodMk hW_meas) hξ_meas hindep hf_meas hint_inner
  have hce_zero : P[fun s ↦ ⟪F (U s) - Fhat (U s) (ξ s), W s⟫_ℝ | m] =ᵐ[P] 0 := by
    filter_upwards [hfreeze] with s hs
    have hmeas_y : Measurable (fun y : Ξ ↦ ⟪F (U s) - Fhat (U s) y, W s⟫_ℝ) :=
      continuous_inner.measurable.comp
        ((measurable_const.sub (hFhat_meas.comp (measurable_const.prodMk measurable_id))).prodMk
          measurable_const)
    have hmap_eval : ∫ y, f ((U s, W s), y) ∂(P.map ξ) =
        ∫ s', ⟪F (U s) - Fhat (U s) (ξ s'), W s⟫_ℝ ∂P :=
      integral_map hξ_meas.aemeasurable hmeas_y.aestronglyMeasurable
    have hsub_int : Integrable (fun s' ↦ F (U s) - Fhat (U s) (ξ s')) P :=
      (integrable_const _).sub (hFhat_int (U s) (hU_mem s))
    have hpull : ∫ s', ⟪F (U s) - Fhat (U s) (ξ s'), W s⟫_ℝ ∂P =
        ⟪W s, ∫ s', (F (U s) - Fhat (U s) (ξ s')) ∂P⟫_ℝ := by
      have hcomm : (fun s' ↦ ⟪F (U s) - Fhat (U s) (ξ s'), W s⟫_ℝ) =
          fun s' ↦ ⟪W s, F (U s) - Fhat (U s) (ξ s')⟫_ℝ := by
        ext s'; exact real_inner_comm _ _
      rw [hcomm]
      exact integral_inner hsub_int (W s)
    have hval : ∫ s', (F (U s) - Fhat (U s) (ξ s')) ∂P = 0 := by
      rw [integral_sub (integrable_const _) (hFhat_int (U s) (hU_mem s)), integral_const]
      simp [hunbiased (U s) (hU_mem s)]
    have h0 : ∫ y, f ((U s, W s), y) ∂(P.map ξ) = 0 := by
      rw [hmap_eval, hpull, hval, inner_zero_right]
    change P[fun s ↦ ⟪F (U s) - Fhat (U s) (ξ s), W s⟫_ℝ | m] s = 0
    exact hs.trans h0
  calc ∫ s, ⟪F (U s) - Fhat (U s) (ξ s), W s⟫_ℝ ∂P
      = ∫ s, P[fun s ↦ ⟪F (U s) - Fhat (U s) (ξ s), W s⟫_ℝ | m] s ∂P :=
          (integral_condExp hm).symm
    _ = ∫ _s : Ω, (0 : ℝ) ∂P := integral_congr_ae hce_zero
    _ = 0 := by simp

end PopovL2Aux

section PopovExpectation

variable {H α Ξ Ω : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]
  [mα : MeasurableSpace α] [mΞ : MeasurableSpace Ξ]
  {m₀ : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- General weighted expected modified dual-gap bound for Algorithm 3 (`popovX`) given a
pathwise weighted summed inequality `hpath_sum`, yielding the sharp variance coefficient `5 * σ^2`.
-/
theorem popov_expectation_weighted {Y : Set H}
    (hYcl : IsClosed Y) (hYconv : Convex ℝ Y)
    {g : α → H → ℝ} {subgradSel : α → H → H} (d₀ : H) {β M_g D c : ℝ}
    (hβ₀ : 0 < β) (hβ₂ : β < 2) (hg_meas : Measurable (Function.uncurry g))
    (hsel_meas : Measurable (Function.uncurry subgradSel))
    (hgcont : ∀ a, Continuous (g a)) (hgconv : ∀ a, ConvexOn ℝ Set.univ (g a))
    (hsel : ∀ a, ∀ z ∈ Y, 0 < max (g a z) 0 →
      subgradSel a z ∈ Optimization.hilbertSubdiff (fun y ↦ max (g a y) 0) z)
    (hMg_pos : 0 < M_g)
    (hbd : ∀ a, ∀ z ∈ Y, ∀ d ∈ Optimization.hilbertSubdiff (g a) z, ‖d‖ ≤ M_g)
    (hSne : (feasibleSet Y g).Nonempty) (hdiam : ∀ u ∈ Y, ∀ v ∈ Y, ‖u - v‖ ^ 2 ≤ D)
    {F : H → H} {Fhat : H → Ξ → H} {L M σ : ℝ} (hF_meas : Measurable F)
    (hFhat_meas : Measurable (Function.uncurry Fhat)) (hL : 0 ≤ L) (hM : 0 ≤ M)
    (hgrowth : ∀ u ∈ Y, ∀ v ∈ Y, ‖F u - F v‖ ≤ L * ‖u - v‖ + M)
    {xref h₀ : H} (hxRef : xref ∈ Y) (hh₀ : h₀ ∈ feasibleSet Y g) {T : ℕ} (hT : 1 ≤ T)
    (αseq γ : ℕ → ℝ) (Nseq : ℕ → ℕ)
    (hN_pos : ∀ k ∈ Finset.Icc 1 T, 1 ≤ Nseq k)
    (hα_pos : ∀ k ∈ Finset.Icc 1 T, 0 < αseq k)
    (hγ_pos : ∀ k ∈ Finset.Icc 1 T, 0 < γ k)
    (hm₀ : m₀ ≤ mΩ) {x₀ : Ω → H} (hx₀_meas : Measurable[m₀] x₀) (hx₀_mem : ∀ s, x₀ s ∈ Y)
    (ξ : ℕ → Ω → Ξ) (ω : ℕ → ℕ → Ω → α)
    (hξ_meas : ∀ j ≤ T + 1, Measurable (ξ j))
    (hω_meas : ∀ t ∈ Finset.Icc 1 T, ∀ i ∈ Finset.Icc 1 (Nseq t), Measurable (ω t i))
    (hξ_indep : ∀ k ∈ Finset.Icc 1 (T + 1),
      Indep (mΞ.comap (ξ k)) (popovFiltU m₀ ξ ω Nseq (k - 1)) P)
    (hω_indep : ∀ t ∈ Finset.Icc 1 T, ∀ i ∈ Finset.Icc 1 (Nseq t),
      Indep (mα.comap (ω t i)) (feasFilt (popovFiltV m₀ ξ ω Nseq (t - 1)) (ω t) (i - 1)) P)
    (hc_pos : 0 < c) (hq_lt : β * (2 - β) / (c * M_g ^ 2) < 1)
    (hc_reg : ∀ t ∈ Finset.Icc 1 T, ∀ i ∈ Finset.Icc 1 (Nseq t), ∀ x ∈ Y,
      Metric.infDist x (feasibleSet Y g) ^ 2 ≤ c * ∫ s, (max (g (ω t i s) x) 0) ^ 2 ∂P)
    (hFhat_int : ∀ k ∈ Finset.Icc 1 (T + 1), ∀ x ∈ Y, Integrable (fun s ↦ Fhat x (ξ k s)) P)
    (hunbiased : ∀ k ∈ Finset.Icc 1 (T + 1), ∀ x ∈ Y, ∫ s, Fhat x (ξ k s) ∂P = F x)
    (hvarInt : ∀ k ∈ Finset.Icc 1 (T + 1), ∀ x ∈ Y,
      Integrable (fun s ↦ ‖Fhat x (ξ k s) - F x‖ ^ 2) P)
    (hvar : ∀ k ∈ Finset.Icc 1 (T + 1), ∀ x ∈ Y, ∫ s, ‖Fhat x (ξ k s) - F x‖ ^ 2 ∂P ≤ σ ^ 2)
    {initBound C_B : ℝ}
    (hpath_sum : ∀ s : Ω, ∀ x ∈ feasibleSet Y g,
      let u := fun k ↦ popovU Y g subgradSel d₀ β Fhat αseq Nseq
        (fun j ↦ ξ j s) (fun t i ↦ ω t i s) (x₀ s) k
      let v := fun k ↦ popovV Y g subgradSel d₀ β Fhat αseq Nseq
        (fun j ↦ ξ j s) (fun t i ↦ ω t i s) (x₀ s) k
      let xIt := fun k ↦ popovX Y g subgradSel d₀ β Fhat αseq Nseq
        (fun j ↦ ξ j s) (fun t i ↦ ω t i s) (x₀ s) k
      let b : ℕ → H := fun j ↦ F (u j) - Fhat (u j) (ξ j s)
      let h := projErrSeq (feasibleSet Y g) b αseq h₀
      2 * (∑ k ∈ Finset.Icc 1 T, γ k) *
          ⟪F x, projectedWeightedAvg (feasibleSet Y g) T γ xIt - x⟫_ℝ ≤
        initBound - (β * (2 - β) / M_g ^ 2) * ∑ k ∈ Finset.Icc 1 T, (γ k / αseq k) *
            ∑ i ∈ Finset.Icc 1 (Nseq k), (max (g (ω k i s)
              (feasIter Y g subgradSel d₀ β (v k) (fun i ↦ ω k i s) (i - 1))) 0) ^ 2 +
          (β * (2 - β) / (c * M_g ^ 2) / (1 - β * (2 - β) / (c * M_g ^ 2))) *
            ∑ k ∈ Finset.Icc 1 T, (γ k / αseq k) * Metric.infDist (xIt k) (feasibleSet Y g) ^ 2 +
          2 * ∑ k ∈ Finset.Icc 1 T, γ k * ⟪b (k + 1), u (k + 1) - h k⟫_ℝ +
          ∑ k ∈ Finset.Icc 1 T, (γ k * αseq k) *
            (C_B * (boundedOpConst F L M D xref) ^ 2 +
              2 * ‖b (k + 1) - b k‖ ^ 2 + ‖b (k + 1)‖ ^ 2)) :
    let B : ℝ := boundedOpConst F L M D xref
    let xIt : ℕ → Ω → H := fun k s ↦ popovX Y g subgradSel d₀ β Fhat αseq Nseq
      (fun j ↦ ξ j s) (fun t i ↦ ω t i s) (x₀ s) k
    ∫ s, modDualGap (feasibleSet Y g) F
        (weightedAvg T γ (fun k ↦ xIt k s)) ∂P ≤
      initBound / (2 * ∑ k ∈ Finset.Icc 1 T, γ k) +
        ((C_B * B ^ 2 + 5 * σ ^ 2) * ∑ k ∈ Finset.Icc 1 T, γ k * αseq k) /
          (2 * ∑ k ∈ Finset.Icc 1 T, γ k) +
        ∫ s, infeasTerm (feasibleSet Y g) F
          (weightedAvg T γ (fun k ↦ xIt k s))
          (projectedWeightedAvg (feasibleSet Y g) T γ (fun k ↦ xIt k s)) ∂P := by
  intro B xIt
  obtain ⟨xStar, hxStar⟩ := hSne
  have hYne : Y.Nonempty := ⟨xStar, feasibleSet_subset_base Y g hxStar⟩
  have hScl := isClosed_feasibleSet_of_continuous hYcl hgcont
  have hSconv := convex_feasibleSet hYconv hgconv
  have hB : 0 ≤ B := boundedOpConst_nonneg F hL hM D xref
  have hF_bd_S : ∀ x ∈ feasibleSet Y g, ‖F x‖ ≤ B := fun x hx ↦
    norm_le_boundedOpConst hL hxRef hdiam hgrowth (feasibleSet_subset_base Y g hx)
  have hγ_nonneg : ∀ k ∈ Finset.Icc 1 T, 0 ≤ γ k := fun k hk ↦ (hγ_pos k hk).le
  have hγ_sum_pos : 0 < ∑ k ∈ Finset.Icc 1 T, γ k :=
    Finset.sum_pos hγ_pos ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hT⟩⟩
  let uIt : ℕ → Ω → H := fun k s ↦ popovU Y g subgradSel d₀ β Fhat αseq Nseq
    (fun j ↦ ξ j s) (fun t i ↦ ω t i s) (x₀ s) k
  let vIt : ℕ → Ω → H := fun k s ↦ popovV Y g subgradSel d₀ β Fhat αseq Nseq
    (fun j ↦ ξ j s) (fun t i ↦ ω t i s) (x₀ s) k
  let b : ℕ → Ω → H := fun j s ↦ F (uIt j s) - Fhat (uIt j s) (ξ j s)
  let hIt : ℕ → Ω → H := fun k s ↦ projErrSeq (feasibleSet Y g) (fun j ↦ b j s) αseq h₀ k
  let xHat : Ω → H := fun s ↦ weightedAvg T γ (fun k ↦ xIt k s)
  let xTil : Ω → H := fun s ↦ projectedWeightedAvg (feasibleSet Y g) T γ (fun k ↦ xIt k s)
  have hξ_T : ∀ j ≤ T, Measurable (ξ j) := fun j hj ↦ hξ_meas j (hj.trans (Nat.le_succ T))
  have hx_meas : ∀ k ∈ Finset.Icc 1 T, Measurable (xIt k) := fun k hk ↦
    (measurable_popovX_filt d₀ β hg_meas hsel_meas hFhat_meas αseq Nseq ξ ω hx₀_meas k).mono
      (popovFiltX_le hm₀ hξ_T hω_meas (Finset.mem_Icc.mp hk).2) le_rfl
  have hx_mem : ∀ k ∈ Finset.Icc 1 T, ∀ s, xIt k s ∈ Y := fun k _ s ↦
    popovX_mem hYne hYcl hYconv g subgradSel d₀ β Fhat αseq Nseq _ _ (hx₀_mem s) k
  have hxHat_meas : Measurable xHat := measurable_weightedAvg T γ hx_meas
  have hxTil_meas : Measurable xTil := measurable_projectedWeightedAvg (feasibleSet Y g) T γ hx_meas
  have hxHat_mem : ∀ s, xHat s ∈ Y := fun s ↦
    weightedAvg_mem_of_convex hYconv hγ_nonneg hγ_sum_pos fun k hk ↦ hx_mem k hk s
  have hxTil_mem : ∀ s, xTil s ∈ feasibleSet Y g := fun s ↦
    projectedWeightedAvg_mem ⟨xStar, hxStar⟩ hScl hSconv (fun k ↦ xIt k s) hγ_nonneg hγ_sum_pos
  have hint_dg := integrable_dualGap (P := P) ⟨xStar, hxStar⟩ (feasibleSet_subset_base Y g) hdiam
    hF_bd_S hxTil_meas (ae_of_all P fun s ↦ feasibleSet_subset_base Y g (hxTil_mem s))
  have hb_sq : ∀ j ∈ Finset.Icc 1 (T + 1),
      Integrable (fun s ↦ ‖b j s‖ ^ 2) P ∧ ∫ s, ‖b j s‖ ^ 2 ∂P ≤ σ ^ 2 := fun j hj ↦ by
    have hj_b := Finset.mem_Icc.mp hj
    have hj_eq : j = (j - 1) + 1 := by omega
    have hj_le : j - 1 ≤ T := by omega
    have hm_le : popovFiltU m₀ ξ ω Nseq (j - 1) ≤ mΩ := popovFiltU_le hm₀ hξ_T hω_meas hj_le
    have hu_filt : Measurable[popovFiltU m₀ ξ ω Nseq (j - 1)] (uIt j) := by
      have hu1 := measurable_popovU_succ_filt (Y := Y) (g := g) (subgradSel := subgradSel)
        d₀ β hg_meas hsel_meas hFhat_meas αseq Nseq ξ ω hx₀_meas (j - 1)
      have heq : uIt j = fun s ↦ popovU Y g subgradSel d₀ β Fhat αseq Nseq
          (fun m ↦ ξ m s) (fun t i ↦ ω t i s) (x₀ s) ((j - 1) + 1) := by
        ext s; dsimp [uIt]; rw [← hj_eq]
      rwa [heq]
    have hu_mem : ∀ s, uIt j s ∈ Y := fun s ↦
      popovU_mem hYne hYcl hYconv g subgradSel d₀ β Fhat αseq Nseq _ _ (hx₀_mem s) j
    have hind := hξ_indep j hj
    exact stochError_sq_integrable_and_integral_le hm_le hYcl.measurableSet hF_meas hFhat_meas
      hu_filt hu_mem (hξ_meas j hj_b.2) hind (hvarInt j hj) (hvar j hj)
  have hcross_zero : ∀ k ∈ Finset.Icc 1 T,
      Integrable (fun s ↦ ⟪b (k + 1) s, b k s⟫_ℝ) P ∧
        ∫ s, ⟪b (k + 1) s, b k s⟫_ℝ ∂P = 0 := fun k hk ↦ by
    have hk_le : k ≤ T := (Finset.mem_Icc.mp hk).2
    have hk_mem' : k ∈ Finset.Icc 1 (T + 1) :=
      Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hk).1, hk_le.trans (Nat.le_succ T)⟩
    have hk1_mem : k + 1 ∈ Finset.Icc 1 (T + 1) :=
      Finset.mem_Icc.mpr ⟨Nat.succ_pos k, Nat.succ_le_succ hk_le⟩
    have hm_le : popovFiltU m₀ ξ ω Nseq k ≤ mΩ := popovFiltU_le hm₀ hξ_T hω_meas hk_le
    have hu_filt := measurable_popovU_succ_filt (Y := Y) d₀ β hg_meas hsel_meas hFhat_meas
      αseq Nseq ξ ω hx₀_meas k
    have huk_U : Measurable[popovFiltU m₀ ξ ω Nseq k] (uIt k) :=
      (measurable_popovU_filt d₀ β hg_meas hsel_meas hFhat_meas αseq Nseq ξ ω hx₀_meas k).mono
        (popovFiltX_le_popovFiltU m₀ ξ ω Nseq k) le_rfl
    have hξk_U : Measurable[popovFiltU m₀ ξ ω Nseq k] (ξ k) := by
      rw [popovFiltU_def]; exact (measurable_iff_comap_le.mpr le_rfl).mono le_sup_right le_rfl
    have hbk_U : Measurable[popovFiltU m₀ ξ ω Nseq k] (b k) :=
      (hF_meas.comp huk_U).sub (hFhat_meas.comp (huk_U.prodMk hξk_U))
    have hu_mem : ∀ s, uIt (k + 1) s ∈ Y := fun s ↦
      popovU_mem hYne hYcl hYconv g subgradSel d₀ β Fhat αseq Nseq _ _ (hx₀_mem s) (k + 1)
    have hind := hξ_indep (k + 1) hk1_mem
    simp only [Nat.add_sub_cancel] at hind
    exact stochError_inner_L2_integrable_and_integral_eq_zero hm_le hYcl.measurableSet hF_meas
      hFhat_meas hu_filt hbk_U hu_mem (hb_sq k hk_mem').1
      (hξ_meas (k + 1) (Nat.succ_le_succ hk_le)) hind (hFhat_int (k + 1) hk1_mem)
      (hunbiased (k + 1) hk1_mem) (hvarInt (k + 1) hk1_mem) (hvar (k + 1) hk1_mem)
  have hb_V : ∀ m : ℕ, Measurable[popovFiltV m₀ ξ ω Nseq m] (b (m + 1)) := fun m ↦ by
    have hu_V : Measurable[popovFiltV m₀ ξ ω Nseq m] (uIt (m + 1)) :=
      (measurable_popovU_succ_filt d₀ β hg_meas hsel_meas hFhat_meas αseq Nseq ξ ω hx₀_meas m).mono
        (popovFiltU_le_popovFiltV m₀ ξ ω Nseq m) le_rfl
    have hξ_V : Measurable[popovFiltV m₀ ξ ω Nseq m] (ξ (m + 1)) := by
      rw [popovFiltV_def]; exact (measurable_iff_comap_le.mpr le_rfl).mono le_sup_right le_rfl
    exact (hF_meas.comp hu_V).sub (hFhat_meas.comp (hu_V.prodMk hξ_V))
  have hinner_zero : ∀ k ∈ Finset.Icc 1 T,
      Integrable (fun s ↦ ⟪b (k + 1) s, uIt (k + 1) s - hIt k s⟫_ℝ) P ∧
        ∫ s, ⟪b (k + 1) s, uIt (k + 1) s - hIt k s⟫_ℝ ∂P = 0 := fun k hk ↦ by
    have hk_le : k ≤ T := (Finset.mem_Icc.mp hk).2
    have hk1_mem : k + 1 ∈ Finset.Icc 1 (T + 1) :=
      Finset.mem_Icc.mpr ⟨Nat.succ_pos k, Nat.succ_le_succ hk_le⟩
    have hm_le : popovFiltU m₀ ξ ω Nseq k ≤ mΩ := popovFiltU_le hm₀ hξ_T hω_meas hk_le
    have hu_U := measurable_popovU_succ_filt (Y := Y) d₀ β hg_meas hsel_meas hFhat_meas
      αseq Nseq ξ ω hx₀_meas k
    have hh_U : Measurable[popovFiltU m₀ ξ ω Nseq k] (hIt k) :=
      (measurable_projErrSeq_popov (feasibleSet Y g) ξ ω Nseq hb_V αseq h₀ k).mono
        (popovFiltX_le_popovFiltU m₀ ξ ω Nseq k) le_rfl
    have hu_mem : ∀ s, uIt (k + 1) s ∈ Y := fun s ↦
      popovU_mem hYne hYcl hYconv g subgradSel d₀ β Fhat αseq Nseq _ _ (hx₀_mem s) (k + 1)
    have hW_bd : ∀ s, ‖uIt (k + 1) s - hIt k s‖ ≤ Real.sqrt D := fun s ↦
      norm_sub_le_sqrt_diam hdiam (hu_mem s)
        (feasibleSet_subset_base Y g (projErrSeq_mem hScl hSconv _ αseq hh₀ k))
    have hind := hξ_indep (k + 1) hk1_mem
    simp only [Nat.add_sub_cancel] at hind
    exact stochError_inner_integrable_and_integral_eq_zero hm_le hYcl.measurableSet hF_meas
      hFhat_meas hu_U (hu_U.sub hh_U) hu_mem hW_bd (hξ_meas (k + 1) (Nat.succ_le_succ hk_le)) hind
      (hFhat_int (k + 1) hk1_mem) (hunbiased (k + 1) hk1_mem)
      (hvarInt (k + 1) hk1_mem) (hvar (k + 1) hk1_mem)
  let q : ℝ := β * (2 - β) / (c * M_g ^ 2)
  let ζ : ℝ := q / (1 - q)
  let feasTerm : ℕ → Ω → ℝ := fun k s ↦ (γ k / αseq k) *
    ∑ i ∈ Finset.Icc 1 (Nseq k), (max (g (ω k i s)
      (feasIter Y g subgradSel d₀ β (vIt k s) (fun i ↦ ω k i s) (i - 1))) 0) ^ 2
  let distTerm : ℕ → Ω → ℝ := fun k s ↦
    (γ k / αseq k) * Metric.infDist (xIt k s) (feasibleSet Y g) ^ 2
  let innTerm : ℕ → Ω → ℝ := fun k s ↦ γ k * ⟪b (k + 1) s, uIt (k + 1) s - hIt k s⟫_ℝ
  let errTerm : ℕ → Ω → ℝ := fun k s ↦ (γ k * αseq k) *
    (C_B * B ^ 2 + 2 * ‖b (k + 1) s - b k s‖ ^ 2 + ‖b (k + 1) s‖ ^ 2)
  have hmV_le : ∀ k ∈ Finset.Icc 1 T, popovFiltV m₀ ξ ω Nseq (k - 1) ≤ mΩ := fun k hk ↦
    popovFiltV_le hm₀ hξ_meas hω_meas (by have := (Finset.mem_Icc.mp hk).2; omega)
  have hv_filt : ∀ k ∈ Finset.Icc 1 T,
      Measurable[popovFiltV m₀ ξ ω Nseq (k - 1)] (vIt k) := fun k hk ↦ by
    have hk_eq : k = (k - 1) + 1 := by have := (Finset.mem_Icc.mp hk).1; omega
    have hv1 := measurable_popovV_succ_filt (Y := Y) (g := g) (subgradSel := subgradSel)
      d₀ β hg_meas hsel_meas hFhat_meas αseq Nseq ξ ω hx₀_meas (k - 1)
    have heq : vIt k = fun s ↦ popovV Y g subgradSel d₀ β Fhat αseq Nseq
        (fun j ↦ ξ j s) (fun t i ↦ ω t i s) (x₀ s) ((k - 1) + 1) := by
      ext s; dsimp [vIt]; rw [← hk_eq]
    rwa [heq]
  have hv_mem : ∀ k s, vIt k s ∈ Y := fun k s ↦
    popovV_mem hYne hYcl hYconv g subgradSel d₀ β Fhat αseq Nseq _ _ (hx₀_mem s) k
  have hi_int : ∀ k ∈ Finset.Icc 1 T, ∀ i ∈ Finset.Icc 1 (Nseq k),
      Integrable (fun s ↦ (max (g (ω k i s)
        (feasIter Y g subgradSel d₀ β (vIt k s) (fun j ↦ ω k j s) (i - 1))) 0) ^ 2) P :=
    fun k hk i hi ↦ by
      have hz_meas : Measurable (fun s ↦
          feasIter Y g subgradSel d₀ β (vIt k s) (fun j ↦ ω k j s) (i - 1)) :=
        measurable_feasIter (hmV_le k hk) d₀ β hg_meas hsel_meas (hv_filt k hk)
          fun j hj1 hji ↦ hω_meas k hk j (Finset.mem_Icc.mpr ⟨hj1,
            hji.trans ((Nat.sub_le i 1).trans (Finset.mem_Icc.mp hi).2)⟩)
      have hz_mem : ∀ s,
          feasIter Y g subgradSel d₀ β (vIt k s) (fun j ↦ ω k j s) (i - 1) ∈ Y := fun s ↦
        feasIter_mem hYne hYcl hYconv g subgradSel d₀ β (hv_mem k s) (fun j ↦ ω k j s) (i - 1)
      exact integrable_max_g_sq hdiam hg_meas hgcont hgconv hsel hMg_pos hbd ⟨xStar, hxStar⟩
        (hω_meas k hk i hi) hz_meas (ae_of_all P hz_mem)
  have h_feas_int : ∀ k ∈ Finset.Icc 1 T, Integrable (feasTerm k) P := fun k hk ↦
    (MeasureTheory.integrable_finsetSum (Finset.Icc 1 (Nseq k)) (hi_int k hk)).const_mul _
  have h_dist_int : ∀ k ∈ Finset.Icc 1 T, Integrable (distTerm k) P := fun k hk ↦
    (integrable_infDist_sq_of_mem ⟨xStar, hxStar⟩ (feasibleSet_subset_base Y g) hdiam
      (hx_meas k hk) (ae_of_all P (hx_mem k hk))).const_mul _
  have h_inn_int : ∀ k ∈ Finset.Icc 1 T, Integrable (innTerm k) P := fun k hk ↦
    (hinner_zero k hk).1.const_mul _
  have herr_eq : ∀ k s, errTerm k s = (γ k * αseq k) *
      (C_B * B ^ 2 + 3 * ‖b (k + 1) s‖ ^ 2 + 2 * ‖b k s‖ ^ 2 -
        4 * ⟪b (k + 1) s, b k s⟫_ℝ) := fun k s ↦ by
    dsimp [errTerm]; rw [norm_sub_sq_real]; ring
  have h_err_int : ∀ k ∈ Finset.Icc 1 T, Integrable (errTerm k) P := fun k hk ↦ by
    have hk_le : k ≤ T := (Finset.mem_Icc.mp hk).2
    have hk_mem' : k ∈ Finset.Icc 1 (T + 1) :=
      Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hk).1, hk_le.trans (Nat.le_succ T)⟩
    have hk1_mem : k + 1 ∈ Finset.Icc 1 (T + 1) :=
      Finset.mem_Icc.mpr ⟨Nat.succ_pos k, Nat.succ_le_succ hk_le⟩
    have h1 : Integrable (fun _ : Ω ↦ C_B * B ^ 2) P := integrable_const _
    have h2 : Integrable (fun s ↦ 3 * ‖b (k + 1) s‖ ^ 2) P := (hb_sq (k + 1) hk1_mem).1.const_mul 3
    have h3 : Integrable (fun s ↦ 2 * ‖b k s‖ ^ 2) P := (hb_sq k hk_mem').1.const_mul 2
    have h4 : Integrable (fun s ↦ 4 * ⟪b (k + 1) s, b k s⟫_ℝ) P := (hcross_zero k hk).1.const_mul 4
    have h12 : Integrable (fun s ↦ C_B * B ^ 2 + 3 * ‖b (k + 1) s‖ ^ 2) P := h1.add h2
    have h123 : Integrable (fun s ↦
        C_B * B ^ 2 + 3 * ‖b (k + 1) s‖ ^ 2 + 2 * ‖b k s‖ ^ 2) P := h12.add h3
    have h1234 : Integrable (fun s ↦ (γ k * αseq k) *
        (C_B * B ^ 2 + 3 * ‖b (k + 1) s‖ ^ 2 + 2 * ‖b k s‖ ^ 2 -
          4 * ⟪b (k + 1) s, b k s⟫_ℝ)) P := (h123.sub h4).const_mul (γ k * αseq k)
    exact h1234.congr (ae_of_all P fun s ↦ (herr_eq k s).symm)
  have h_sum_feas_int : Integrable (fun s ↦ ∑ k ∈ Finset.Icc 1 T, feasTerm k s) P := by
    simpa only [Finset.sum_apply] using MeasureTheory.integrable_finsetSum _ h_feas_int
  have h_sum_dist_int : Integrable (fun s ↦ ∑ k ∈ Finset.Icc 1 T, distTerm k s) P := by
    simpa only [Finset.sum_apply] using MeasureTheory.integrable_finsetSum _ h_dist_int
  have h_sum_inn_int : Integrable (fun s ↦ ∑ k ∈ Finset.Icc 1 T, innTerm k s) P := by
    simpa only [Finset.sum_apply] using MeasureTheory.integrable_finsetSum _ h_inn_int
  have h_sum_err_int : Integrable (fun s ↦ ∑ k ∈ Finset.Icc 1 T, errTerm k s) P := by
    simpa only [Finset.sum_apply] using MeasureTheory.integrable_finsetSum _ h_err_int
  have hpath_dg : ∀ s : Ω,
      (2 * ∑ k ∈ Finset.Icc 1 T, γ k) * dualGap (feasibleSet Y g) F (xTil s) ≤
        initBound - (β * (2 - β) / M_g ^ 2) * (∑ k ∈ Finset.Icc 1 T, feasTerm k s) +
          ζ * (∑ k ∈ Finset.Icc 1 T, distTerm k s) +
          2 * (∑ k ∈ Finset.Icc 1 T, innTerm k s) +
          (∑ k ∈ Finset.Icc 1 T, errTerm k s) := fun s ↦ by
    have hle_all : ∀ x ∈ feasibleSet Y g,
        ⟪F x, xTil s - x⟫_ℝ ≤
          (initBound - (β * (2 - β) / M_g ^ 2) * (∑ k ∈ Finset.Icc 1 T, feasTerm k s) +
            ζ * (∑ k ∈ Finset.Icc 1 T, distTerm k s) +
            2 * (∑ k ∈ Finset.Icc 1 T, innTerm k s) +
            (∑ k ∈ Finset.Icc 1 T, errTerm k s)) / (2 * ∑ k ∈ Finset.Icc 1 T, γ k) :=
      fun x hx ↦ by
        rw [le_div_iff₀ (by positivity)]
        have hp := hpath_sum s x hx
        have hp' : 2 * (∑ k ∈ Finset.Icc 1 T, γ k) * ⟪F x, xTil s - x⟫_ℝ ≤
            initBound - (β * (2 - β) / M_g ^ 2) * (∑ k ∈ Finset.Icc 1 T, feasTerm k s) +
              ζ * (∑ k ∈ Finset.Icc 1 T, distTerm k s) +
              2 * (∑ k ∈ Finset.Icc 1 T, innTerm k s) +
              (∑ k ∈ Finset.Icc 1 T, errTerm k s) := by
          simpa [feasTerm, distTerm, innTerm, errTerm, b, uIt, xIt, hIt, vIt, xTil, B, q, ζ]
            using hp
        linarith [show ⟪F x, xTil s - x⟫_ℝ * (2 * ∑ k ∈ Finset.Icc 1 T, γ k) =
          2 * (∑ k ∈ Finset.Icc 1 T, γ k) * ⟪F x, xTil s - x⟫_ℝ by ring]
    have hdg := dualGap_le_of_forall ⟨xStar, hxStar⟩ hle_all
    exact (mul_le_mul_of_nonneg_left hdg (by positivity :
      0 ≤ 2 * ∑ k ∈ Finset.Icc 1 T, γ k)).trans_eq (by rw [mul_div_cancel₀ _ (by positivity)])
  have hint_rhs : Integrable (fun s ↦
      initBound - (β * (2 - β) / M_g ^ 2) * (∑ k ∈ Finset.Icc 1 T, feasTerm k s) +
        ζ * (∑ k ∈ Finset.Icc 1 T, distTerm k s) +
        2 * (∑ k ∈ Finset.Icc 1 T, innTerm k s) +
        (∑ k ∈ Finset.Icc 1 T, errTerm k s)) P :=
    ((((integrable_const initBound).sub (h_sum_feas_int.const_mul _)).add
      (h_sum_dist_int.const_mul _)).add (h_sum_inn_int.const_mul _)).add h_sum_err_int
  have hint_main := integral_mono (hint_dg.const_mul (2 * ∑ k ∈ Finset.Icc 1 T, γ k)) hint_rhs
    hpath_dg
  have h_inn_eval : ∫ s, 2 * ∑ k ∈ Finset.Icc 1 T, innTerm k s ∂P = 0 := by
    rw [integral_const_mul, MeasureTheory.integral_finsetSum _ h_inn_int]
    have hterm0 : ∀ k ∈ Finset.Icc 1 T, ∫ s, innTerm k s ∂P = 0 := fun k hk ↦ by
      change ∫ s, γ k * ⟪b (k + 1) s, uIt (k + 1) s - hIt k s⟫_ℝ ∂P = 0
      rw [integral_const_mul, (hinner_zero k hk).2, mul_zero]
    rw [Finset.sum_eq_zero hterm0, mul_zero]
  have h_err_eval : ∫ s, ∑ k ∈ Finset.Icc 1 T, errTerm k s ∂P ≤
      (C_B * B ^ 2 + 5 * σ ^ 2) * ∑ k ∈ Finset.Icc 1 T, γ k * αseq k := by
    rw [MeasureTheory.integral_finsetSum _ h_err_int, Finset.mul_sum]
    refine Finset.sum_le_sum fun k hk ↦ ?_
    have hk_le : k ≤ T := (Finset.mem_Icc.mp hk).2
    have hk_mem' : k ∈ Finset.Icc 1 (T + 1) :=
      Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hk).1, hk_le.trans (Nat.le_succ T)⟩
    have hk1_mem : k + 1 ∈ Finset.Icc 1 (T + 1) :=
      Finset.mem_Icc.mpr ⟨Nat.succ_pos k, Nat.succ_le_succ hk_le⟩
    have h1 : Integrable (fun _ : Ω ↦ C_B * B ^ 2) P := integrable_const _
    have h2 : Integrable (fun s ↦ 3 * ‖b (k + 1) s‖ ^ 2) P := (hb_sq (k + 1) hk1_mem).1.const_mul 3
    have h3 : Integrable (fun s ↦ 2 * ‖b k s‖ ^ 2) P := (hb_sq k hk_mem').1.const_mul 2
    have h4 : Integrable (fun s ↦ 4 * ⟪b (k + 1) s, b k s⟫_ℝ) P :=
      (hcross_zero k hk).1.const_mul 4
    have h12 : Integrable (fun s ↦ C_B * B ^ 2 + 3 * ‖b (k + 1) s‖ ^ 2) P := h1.add h2
    have h123 : Integrable (fun s ↦
        C_B * B ^ 2 + 3 * ‖b (k + 1) s‖ ^ 2 + 2 * ‖b k s‖ ^ 2) P := h12.add h3
    have heq : ∫ s, errTerm k s ∂P =
        (γ k * αseq k) * (C_B * B ^ 2 + 3 * ∫ s, ‖b (k + 1) s‖ ^ 2 ∂P +
          2 * ∫ s, ‖b k s‖ ^ 2 ∂P - 4 * ∫ s, ⟪b (k + 1) s, b k s⟫_ℝ ∂P) := by
      simp_rw [herr_eq k]
      rw [integral_const_mul, integral_sub h123 h4, integral_add h12 h3,
        integral_add h1 h2, integral_const, integral_const_mul, integral_const_mul,
        integral_const_mul]
      simp
    rw [heq, (hcross_zero k hk).2, mul_zero, sub_zero]
    have hcoeff_nn : 0 ≤ γ k * αseq k := mul_nonneg (hγ_pos k hk).le (hα_pos k hk).le
    have hle_inner : C_B * B ^ 2 + 3 * ∫ s, ‖b (k + 1) s‖ ^ 2 ∂P +
        2 * ∫ s, ‖b k s‖ ^ 2 ∂P ≤ C_B * B ^ 2 + 5 * σ ^ 2 := by
      linarith [(hb_sq (k + 1) hk1_mem).2, (hb_sq k hk_mem').2]
    exact (mul_le_mul_of_nonneg_left hle_inner hcoeff_nn).trans_eq (by ring)
  have h_feas_cancel :
      ζ * ∫ s, ∑ k ∈ Finset.Icc 1 T, distTerm k s ∂P -
        (β * (2 - β) / M_g ^ 2) * ∫ s, ∑ k ∈ Finset.Icc 1 T, feasTerm k s ∂P ≤ 0 := by
    rw [MeasureTheory.integral_finsetSum _ h_dist_int,
      MeasureTheory.integral_finsetSum _ h_feas_int,
      Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_nonpos fun k hk ↦ ?_
    have hk_eq : k = (k - 1) + 1 := by have := (Finset.mem_Icc.mp hk).1; omega
    have hce := thm_inf_updates_condExp_sum (P := P) hYcl hYconv d₀ hβ₀ hβ₂ hg_meas hsel_meas
      hgcont hgconv hsel hMg_pos hbd ⟨xStar, hxStar⟩ hdiam (hmV_le k hk) (hv_filt k hk)
      (hv_mem k) (hω_meas k hk) (hω_indep k hk) hc_pos hq_lt (hc_reg k hk)
    have hxIt_pt : ∀ s, feasIter Y g subgradSel d₀ β (vIt k s) (fun j ↦ ω k j s) (Nseq k) =
        xIt k s := fun s ↦ by
      dsimp [xIt, vIt]
      conv_rhs => rw [hk_eq, popovX_succ, ← hk_eq]
    dsimp only at hce
    simp_rw [hxIt_pt] at hce
    have hceL : Integrable (fun s ↦
        ((1 - q)⁻¹ ^ Nseq k - 1) *
          P[fun s ↦ Metric.infDist (xIt k s) (feasibleSet Y g) ^ 2 |
            popovFiltV m₀ ξ ω Nseq (k - 1)] s) P :=
      integrable_condExp.const_mul _
    have hceR : Integrable (fun s ↦
        (β * (2 - β) / M_g ^ 2) * ∑ i ∈ Finset.Icc 1 (Nseq k),
          P[fun s ↦ (max (g (ω k i s) (feasIter Y g subgradSel d₀ β (vIt k s)
            (fun j ↦ ω k j s) (i - 1))) 0) ^ 2 |
            popovFiltV m₀ ξ ω Nseq (k - 1)] s) P :=
      (MeasureTheory.integrable_finsetSum _ fun _ _ ↦ integrable_condExp).const_mul _
    have hce_pt : (fun s ↦
        ((1 - q)⁻¹ ^ Nseq k - 1) *
          P[fun s ↦ Metric.infDist (xIt k s) (feasibleSet Y g) ^ 2 |
            popovFiltV m₀ ξ ω Nseq (k - 1)] s) ≤ᵐ[P] fun s ↦
        (β * (2 - β) / M_g ^ 2) * ∑ i ∈ Finset.Icc 1 (Nseq k),
          P[fun s ↦ (max (g (ω k i s) (feasIter Y g subgradSel d₀ β (vIt k s)
            (fun j ↦ ω k j s) (i - 1))) 0) ^ 2 |
            popovFiltV m₀ ξ ω Nseq (k - 1)] s :=
      hce.mono fun s hs ↦ by
        simpa only [Pi.smul_apply, smul_eq_mul, Finset.sum_apply] using hs
    have hint_ce := integral_mono_ae hceL hceR hce_pt
    rw [integral_const_mul, integral_const_mul, integral_condExp (hmV_le k hk),
      MeasureTheory.integral_finsetSum _ (fun _ _ ↦ integrable_condExp)] at hint_ce
    have hsum_ce : ∑ i ∈ Finset.Icc 1 (Nseq k), ∫ s,
        P[fun s ↦ (max (g (ω k i s)
          (feasIter Y g subgradSel d₀ β (vIt k s) (fun j ↦ ω k j s) (i - 1))) 0) ^ 2 |
          popovFiltV m₀ ξ ω Nseq (k - 1)] s ∂P =
        ∫ s, ∑ i ∈ Finset.Icc 1 (Nseq k), (max (g (ω k i s)
          (feasIter Y g subgradSel d₀ β (vIt k s) (fun j ↦ ω k j s) (i - 1))) 0) ^ 2 ∂P := by
      rw [MeasureTheory.integral_finsetSum _ (hi_int k hk)]
      exact Finset.sum_congr rfl fun i _ ↦ integral_condExp (hmV_le k hk)
    rw [hsum_ce] at hint_ce
    have hq_nn : 0 ≤ q :=
      div_nonneg (mul_nonneg hβ₀.le (sub_nonneg.mpr hβ₂.le)) (mul_nonneg hc_pos.le (sq_nonneg M_g))
    have h1q_pos : 0 < 1 - q := sub_pos.mpr hq_lt
    have hinv_gt1 : 1 ≤ (1 - q)⁻¹ := (one_le_inv₀ h1q_pos).mpr (by linarith)
    have hζ_le : ζ ≤ (1 - q)⁻¹ ^ Nseq k - 1 := by
      have hpow : (1 - q)⁻¹ ≤ (1 - q)⁻¹ ^ Nseq k :=
        le_self_pow₀ hinv_gt1 (Nat.one_le_iff_ne_zero.mp (hN_pos k hk))
      have hζ_eq : ζ = (1 - q)⁻¹ - 1 := by dsimp [ζ]; field_simp [h1q_pos.ne']; ring
      linarith
    have hdist_nn : 0 ≤ ∫ s, Metric.infDist (xIt k s) (feasibleSet Y g) ^ 2 ∂P :=
      integral_nonneg fun _ ↦ sq_nonneg _
    have hcomb : ζ * ∫ s, Metric.infDist (xIt k s) (feasibleSet Y g) ^ 2 ∂P ≤
        (β * (2 - β) / M_g ^ 2) * ∫ s, ∑ i ∈ Finset.Icc 1 (Nseq k), (max (g (ω k i s)
          (feasIter Y g subgradSel d₀ β (vIt k s) (fun j ↦ ω k j s) (i - 1))) 0) ^ 2 ∂P :=
      (mul_le_mul_of_nonneg_right hζ_le hdist_nn).trans (by simpa [smul_eq_mul] using hint_ce)
    have hmul := mul_le_mul_of_nonneg_left hcomb (div_nonneg (hγ_pos k hk).le (hα_pos k hk).le)
    have hd_eq : ∫ s, distTerm k s ∂P =
        (γ k / αseq k) * ∫ s, Metric.infDist (xIt k s) (feasibleSet Y g) ^ 2 ∂P :=
      integral_const_mul _ _
    have hf_eq : ∫ s, feasTerm k s ∂P =
        (γ k / αseq k) * ∫ s, ∑ i ∈ Finset.Icc 1 (Nseq k), (max (g (ω k i s)
          (feasIter Y g subgradSel d₀ β (vIt k s) (fun j ↦ ω k j s) (i - 1))) 0) ^ 2 ∂P :=
      integral_const_mul _ _
    have hd_alg : ζ * ∫ s, distTerm k s ∂P =
        (γ k / αseq k) * (ζ * ∫ s, Metric.infDist (xIt k s) (feasibleSet Y g) ^ 2 ∂P) := by
      rw [hd_eq]; ring
    have hf_alg : (β * (2 - β) / M_g ^ 2) * ∫ s, feasTerm k s ∂P =
        (γ k / αseq k) * ((β * (2 - β) / M_g ^ 2) * ∫ s, ∑ i ∈ Finset.Icc 1 (Nseq k),
          (max (g (ω k i s)
            (feasIter Y g subgradSel d₀ β (vIt k s) (fun j ↦ ω k j s) (i - 1))) 0) ^ 2 ∂P) := by
      rw [hf_eq]; ring
    linarith [hmul, hd_alg, hf_alg]
  have hrhs_split :
      ∫ s, initBound - (β * (2 - β) / M_g ^ 2) * (∑ k ∈ Finset.Icc 1 T, feasTerm k s) +
          ζ * (∑ k ∈ Finset.Icc 1 T, distTerm k s) +
          2 * (∑ k ∈ Finset.Icc 1 T, innTerm k s) +
          (∑ k ∈ Finset.Icc 1 T, errTerm k s) ∂P =
        initBound - (β * (2 - β) / M_g ^ 2) * (∫ s, ∑ k ∈ Finset.Icc 1 T, feasTerm k s ∂P) +
          ζ * (∫ s, ∑ k ∈ Finset.Icc 1 T, distTerm k s ∂P) +
          (∫ s, 2 * (∑ k ∈ Finset.Icc 1 T, innTerm k s) ∂P) +
          (∫ s, ∑ k ∈ Finset.Icc 1 T, errTerm k s ∂P) := by
    have h0 : Integrable (fun s ↦
        initBound - (β * (2 - β) / M_g ^ 2) * (∑ k ∈ Finset.Icc 1 T, feasTerm k s)) P :=
      (integrable_const initBound).sub (h_sum_feas_int.const_mul (β * (2 - β) / M_g ^ 2))
    have h1 : Integrable (fun s ↦
        initBound - (β * (2 - β) / M_g ^ 2) * (∑ k ∈ Finset.Icc 1 T, feasTerm k s) +
          ζ * (∑ k ∈ Finset.Icc 1 T, distTerm k s)) P :=
      h0.add (h_sum_dist_int.const_mul ζ)
    have h2 : Integrable (fun s ↦
        initBound - (β * (2 - β) / M_g ^ 2) * (∑ k ∈ Finset.Icc 1 T, feasTerm k s) +
          ζ * (∑ k ∈ Finset.Icc 1 T, distTerm k s) +
          2 * (∑ k ∈ Finset.Icc 1 T, innTerm k s)) P :=
      h1.add (h_sum_inn_int.const_mul 2)
    rw [integral_add h2 h_sum_err_int, integral_add h1 (h_sum_inn_int.const_mul 2),
      integral_add h0 (h_sum_dist_int.const_mul ζ),
      integral_sub (integrable_const initBound) (h_sum_feas_int.const_mul (β * (2 - β) / M_g ^ 2)),
      integral_const, integral_const_mul, integral_const_mul]
    simp
  rw [integral_const_mul, hrhs_split, h_inn_eval] at hint_main
  have hdg_bound : (2 * ∑ k ∈ Finset.Icc 1 T, γ k) * ∫ s, dualGap (feasibleSet Y g) F (xTil s) ∂P ≤
      initBound + (C_B * B ^ 2 + 5 * σ ^ 2) * ∑ k ∈ Finset.Icc 1 T, γ k * αseq k := by
    linarith [hint_main, h_feas_cancel, h_err_eval]
  have hdg_div : ∫ s, dualGap (feasibleSet Y g) F (xTil s) ∂P ≤
      initBound / (2 * ∑ k ∈ Finset.Icc 1 T, γ k) +
        ((C_B * B ^ 2 + 5 * σ ^ 2) * ∑ k ∈ Finset.Icc 1 T, γ k * αseq k) /
          (2 * ∑ k ∈ Finset.Icc 1 T, γ k) := by
    rw [← add_div, le_div_iff₀ (by positivity)]
    linarith
  have hsplit := integral_modDualGap_le_add_infeasTerm (P := P) ⟨xStar, hxStar⟩
    (feasibleSet_subset_base Y g) hdiam hF_bd_S hxHat_meas hxTil_meas
    (ae_of_all P hxHat_mem) (ae_of_all P hxTil_mem)
  change ∫ s, modDualGap (feasibleSet Y g) F (xHat s) ∂P ≤
    ∫ s, dualGap (feasibleSet Y g) F (xTil s) ∂P +
      ∫ s, infeasTerm (feasibleSet Y g) F (xHat s) (xTil s) ∂P at hsplit
  linarith

/-- Corollary of `popov_expectation_weighted` replacing the sharp `5 * σ^2` variance coefficient
with the paper's `8 * σ^2` constant. -/
theorem popov_expectation_weighted_eight {Y : Set H}
    (hYcl : IsClosed Y) (hYconv : Convex ℝ Y)
    {g : α → H → ℝ} {subgradSel : α → H → H} (d₀ : H) {β M_g D c : ℝ}
    (hβ₀ : 0 < β) (hβ₂ : β < 2) (hg_meas : Measurable (Function.uncurry g))
    (hsel_meas : Measurable (Function.uncurry subgradSel))
    (hgcont : ∀ a, Continuous (g a)) (hgconv : ∀ a, ConvexOn ℝ Set.univ (g a))
    (hsel : ∀ a, ∀ z ∈ Y, 0 < max (g a z) 0 →
      subgradSel a z ∈ Optimization.hilbertSubdiff (fun y ↦ max (g a y) 0) z)
    (hMg_pos : 0 < M_g)
    (hbd : ∀ a, ∀ z ∈ Y, ∀ d ∈ Optimization.hilbertSubdiff (g a) z, ‖d‖ ≤ M_g)
    (hSne : (feasibleSet Y g).Nonempty) (hdiam : ∀ u ∈ Y, ∀ v ∈ Y, ‖u - v‖ ^ 2 ≤ D)
    {F : H → H} {Fhat : H → Ξ → H} {L M σ : ℝ} (hF_meas : Measurable F)
    (hFhat_meas : Measurable (Function.uncurry Fhat)) (hL : 0 ≤ L) (hM : 0 ≤ M)
    (hgrowth : ∀ u ∈ Y, ∀ v ∈ Y, ‖F u - F v‖ ≤ L * ‖u - v‖ + M)
    {xref h₀ : H} (hxRef : xref ∈ Y) (hh₀ : h₀ ∈ feasibleSet Y g) {T : ℕ} (hT : 1 ≤ T)
    (αseq γ : ℕ → ℝ) (Nseq : ℕ → ℕ)
    (hN_pos : ∀ k ∈ Finset.Icc 1 T, 1 ≤ Nseq k)
    (hα_pos : ∀ k ∈ Finset.Icc 1 T, 0 < αseq k)
    (hγ_pos : ∀ k ∈ Finset.Icc 1 T, 0 < γ k)
    (hm₀ : m₀ ≤ mΩ) {x₀ : Ω → H} (hx₀_meas : Measurable[m₀] x₀) (hx₀_mem : ∀ s, x₀ s ∈ Y)
    (ξ : ℕ → Ω → Ξ) (ω : ℕ → ℕ → Ω → α)
    (hξ_meas : ∀ j ≤ T + 1, Measurable (ξ j))
    (hω_meas : ∀ t ∈ Finset.Icc 1 T, ∀ i ∈ Finset.Icc 1 (Nseq t), Measurable (ω t i))
    (hξ_indep : ∀ k ∈ Finset.Icc 1 (T + 1),
      Indep (mΞ.comap (ξ k)) (popovFiltU m₀ ξ ω Nseq (k - 1)) P)
    (hω_indep : ∀ t ∈ Finset.Icc 1 T, ∀ i ∈ Finset.Icc 1 (Nseq t),
      Indep (mα.comap (ω t i)) (feasFilt (popovFiltV m₀ ξ ω Nseq (t - 1)) (ω t) (i - 1)) P)
    (hc_pos : 0 < c) (hq_lt : β * (2 - β) / (c * M_g ^ 2) < 1)
    (hc_reg : ∀ t ∈ Finset.Icc 1 T, ∀ i ∈ Finset.Icc 1 (Nseq t), ∀ x ∈ Y,
      Metric.infDist x (feasibleSet Y g) ^ 2 ≤ c * ∫ s, (max (g (ω t i s) x) 0) ^ 2 ∂P)
    (hFhat_int : ∀ k ∈ Finset.Icc 1 (T + 1), ∀ x ∈ Y, Integrable (fun s ↦ Fhat x (ξ k s)) P)
    (hunbiased : ∀ k ∈ Finset.Icc 1 (T + 1), ∀ x ∈ Y, ∫ s, Fhat x (ξ k s) ∂P = F x)
    (hvarInt : ∀ k ∈ Finset.Icc 1 (T + 1), ∀ x ∈ Y,
      Integrable (fun s ↦ ‖Fhat x (ξ k s) - F x‖ ^ 2) P)
    (hvar : ∀ k ∈ Finset.Icc 1 (T + 1), ∀ x ∈ Y, ∫ s, ‖Fhat x (ξ k s) - F x‖ ^ 2 ∂P ≤ σ ^ 2)
    {initBound C_B : ℝ}
    (hpath_sum : ∀ s : Ω, ∀ x ∈ feasibleSet Y g,
      let u := fun k ↦ popovU Y g subgradSel d₀ β Fhat αseq Nseq
        (fun j ↦ ξ j s) (fun t i ↦ ω t i s) (x₀ s) k
      let v := fun k ↦ popovV Y g subgradSel d₀ β Fhat αseq Nseq
        (fun j ↦ ξ j s) (fun t i ↦ ω t i s) (x₀ s) k
      let xIt := fun k ↦ popovX Y g subgradSel d₀ β Fhat αseq Nseq
        (fun j ↦ ξ j s) (fun t i ↦ ω t i s) (x₀ s) k
      let b : ℕ → H := fun j ↦ F (u j) - Fhat (u j) (ξ j s)
      let h := projErrSeq (feasibleSet Y g) b αseq h₀
      2 * (∑ k ∈ Finset.Icc 1 T, γ k) *
          ⟪F x, projectedWeightedAvg (feasibleSet Y g) T γ xIt - x⟫_ℝ ≤
        initBound - (β * (2 - β) / M_g ^ 2) * ∑ k ∈ Finset.Icc 1 T, (γ k / αseq k) *
            ∑ i ∈ Finset.Icc 1 (Nseq k), (max (g (ω k i s)
              (feasIter Y g subgradSel d₀ β (v k) (fun i ↦ ω k i s) (i - 1))) 0) ^ 2 +
          (β * (2 - β) / (c * M_g ^ 2) / (1 - β * (2 - β) / (c * M_g ^ 2))) *
            ∑ k ∈ Finset.Icc 1 T, (γ k / αseq k) * Metric.infDist (xIt k) (feasibleSet Y g) ^ 2 +
          2 * ∑ k ∈ Finset.Icc 1 T, γ k * ⟪b (k + 1), u (k + 1) - h k⟫_ℝ +
          ∑ k ∈ Finset.Icc 1 T, (γ k * αseq k) *
            (C_B * (boundedOpConst F L M D xref) ^ 2 +
              2 * ‖b (k + 1) - b k‖ ^ 2 + ‖b (k + 1)‖ ^ 2)) :
    let B : ℝ := boundedOpConst F L M D xref
    let xIt : ℕ → Ω → H := fun k s ↦ popovX Y g subgradSel d₀ β Fhat αseq Nseq
      (fun j ↦ ξ j s) (fun t i ↦ ω t i s) (x₀ s) k
    ∫ s, modDualGap (feasibleSet Y g) F
        (weightedAvg T γ (fun k ↦ xIt k s)) ∂P ≤
      initBound / (2 * ∑ k ∈ Finset.Icc 1 T, γ k) +
        ((C_B * B ^ 2 + 8 * σ ^ 2) * ∑ k ∈ Finset.Icc 1 T, γ k * αseq k) /
          (2 * ∑ k ∈ Finset.Icc 1 T, γ k) +
        ∫ s, infeasTerm (feasibleSet Y g) F
          (weightedAvg T γ (fun k ↦ xIt k s))
          (projectedWeightedAvg (feasibleSet Y g) T γ (fun k ↦ xIt k s)) ∂P := by
  intro B xIt
  have h5 := popov_expectation_weighted hYcl hYconv d₀ hβ₀ hβ₂ hg_meas hsel_meas hgcont hgconv
    hsel hMg_pos hbd hSne hdiam hF_meas hFhat_meas hL hM hgrowth hxRef hh₀ hT αseq γ Nseq hN_pos
    hα_pos hγ_pos hm₀ hx₀_meas hx₀_mem ξ ω hξ_meas hω_meas hξ_indep hω_indep hc_pos hq_lt
    hc_reg hFhat_int hunbiased hvarInt hvar hpath_sum
  have hsum_nn : 0 ≤ ∑ k ∈ Finset.Icc 1 T, γ k * αseq k :=
    Finset.sum_nonneg fun k hk ↦ mul_nonneg (hγ_pos k hk).le (hα_pos k hk).le
  have hγ_sum_pos : 0 < ∑ k ∈ Finset.Icc 1 T, γ k :=
    Finset.sum_pos hγ_pos ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hT⟩⟩
  have h58 : C_B * B ^ 2 + 5 * σ ^ 2 ≤ C_B * B ^ 2 + 8 * σ ^ 2 := by linarith [sq_nonneg σ]
  have hdiv : ((C_B * B ^ 2 + 5 * σ ^ 2) * ∑ k ∈ Finset.Icc 1 T, γ k * αseq k) /
        (2 * ∑ k ∈ Finset.Icc 1 T, γ k) ≤
      ((C_B * B ^ 2 + 8 * σ ^ 2) * ∑ k ∈ Finset.Icc 1 T, γ k * αseq k) /
        (2 * ∑ k ∈ Finset.Icc 1 T, γ k) :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h58 hsum_nn) (by positivity)
  linarith

end PopovExpectation

end

end Papers.arxiv_2509_12613
