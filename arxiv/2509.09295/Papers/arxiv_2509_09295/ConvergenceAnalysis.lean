module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kansei Ushiyama, "A $\sqrt{2}$-accelerated
   FISTA for composite strongly convex problems", arXiv:2509.09295,
   https://arxiv.org/abs/2509.09295. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_09295.DiscretizedScheme

import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Analysis.Convex.Strong

/-!
# Convergence Rate Analysis of SR2 Strongly Convex FISTA

This module completes the discrete-time convergence analysis of the implicit discretized ITEM
scheme and explicit SR2 strongly convex FISTA algorithm (Algorithm 1) from Kansei Ushiyama,
*A $\sqrt{2}$-accelerated FISTA for composite strongly convex problems* (`arXiv:2509.09295`),
proved under standard Lean axioms.

## Main declarations

* **Sharp `E_1` contraction and telescoping iterate-deviation bound (`Papers.arxiv_2509_09295`)**:
  `itemDiscreteLyapunov_one_le_e1Fac`, `itemDiscreteLyapunov_sr2Fista_le_e1Fac`,
  `norm_sr2FistaX_sub_le_telescoping`, `compositeObj_sr2FistaX_sub_le_exp_rate`.
* **Implicit ITEM scheme convergence bounds**:
  `compositeObj_sub_le_tanh_div_of_isItemSchemeStep_seq`,
  `compositeObj_sub_le_tanh_mul_div_sinh_sq_of_isItemSchemeStep_seq`,
  `compositeObj_sub_le_three_div_of_isItemSchemeStep_seq`,
  `compositeObj_sub_le_one_div_of_isItemSchemeStep_seq_zero`.
* **Explicit SR2 strongly convex FISTA convergence rates**:
  `compositeObj_sr2FistaX_sub_le_general`, `compositeObj_sr2FistaX_sub_le_of_nonneg`,
  `compositeObj_sr2FistaX_sub_le_strongly_convex_case`.

## Source correspondence

Anchoring to `main.tex`:

* `\label{thm6first}` (lines 844–853, 859–906):
  `compositeObj_sub_le_tanh_div_of_isItemSchemeStep_seq`,
  `compositeObj_sub_le_tanh_mul_div_sinh_sq_of_isItemSchemeStep_seq`,
  `compositeObj_sub_le_three_div_of_isItemSchemeStep_seq`,
  `compositeObj_sub_le_one_div_of_isItemSchemeStep_seq_zero`.
* `\label{cord21}` (lines 200–215, 854–855, 907–920):
  `itemDiscreteLyapunov_one_le_e1Fac`, `itemDiscreteLyapunov_sr2Fista_le_e1Fac`,
  `norm_sr2FistaX_sub_le_telescoping`, `compositeObj_sr2FistaX_sub_le_exp_rate`,
  `compositeObj_sr2FistaX_sub_le_general`, `compositeObj_sr2FistaX_sub_le_of_nonneg`.
  (The negative-`\mu_g` objective-level counterexample `not_cord21_of_neg_mu_g` lives in
  `Papers.arxiv_2509_09295.BenchmarkAndCounterexample`.)
* `\label{q1rate}` (lines 922–927):
  `compositeObj_sr2FistaX_sub_le_strongly_convex_case`.

## Formalization Notes

See `README.md#formalization-notes` and `Papers/arxiv_2509_09295/ParameterSchedule.lean`: in
`\label{cord21}` (lines 202–207) and its proof (lines 909–912), the sublinear constants `6 * L_g`
and `2 * L_g` hold whenever `0 ≤ μ_g` (`compositeObj_sr2FistaX_sub_le_of_nonneg`), while for
general `μ_g < L_g` with `0 ≤ μ_g + μ_h` (including `μ_g < 0`) the exact sublinear constants are
`6 * (L_g - μ_g)` and `2 * (L_g - μ_g)` (`compositeObj_sr2FistaX_sub_le_general`);
`Papers.arxiv_2509_09295.not_cord21_of_neg_mu_g` (in `BenchmarkAndCounterexample.lean`) exhibits a
concrete composite objective with `μ_g = -1 < 0` violating the `2 * L_g / k ^ 2` bound at `k = 8`.
-/

@[expose] public section

noncomputable section

open Filter InnerProductSpace Set Topology
open scoped NNReal Gradient RealInnerProductSpace

namespace Papers.arxiv_2509_09295

/-! ### 1. Sharp `E_1` Contraction and Telescoping Iterate-Deviation Bound -/

section SharpExponentialRate

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

private lemma shifted_smooth_cocoercivity_upper {L : ℝ} {φ : H → ℝ}
    (hφ_diff : Differentiable ℝ φ) (hφ_conv : StrongConvexOn Set.univ 0 φ)
    (hL : 0 < L) (hφ_lip : ∀ x y : H, ‖∇ φ x - ∇ φ y‖ ≤ L * ‖x - y‖) (x z : H) :
    1 / (2 * L) * ‖∇ φ x - ∇ φ z‖ ^ 2 ≤ φ x - φ z - ⟪∇ φ z, x - z⟫_ℝ := by
  have hbh := baillon_haddad_shifted_grad hφ_diff hφ_conv hL hφ_lip x z
  simpa using hbh

omit [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] in
private lemma isMinOn_erealCompositeObj_ne_top {g : H → ℝ} {h : H → EReal} {xStar : H}
    (hh : TauCeti.IsProper h)
    (hmin : IsMinOn (TauCeti.erealCompositeObj g h) Set.univ xStar) :
    h xStar ≠ ⊤ := by
  obtain ⟨w, hw_top⟩ := (isProper_erealCompositeObj g hh).exists_ne_top
  intro htop
  have hle := hmin (Set.mem_univ w)
  rw [TauCeti.erealCompositeObj_def, htop, EReal.coe_add_top] at hle
  exact hw_top (top_le_iff.1 hle)

omit [CompleteSpace H] in
private lemma pep_first_step_e1_bound {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {d₀ w t₀ t₁ : H} {f₀ f₁ h₁ : ℝ}
    (hC0 : f₀ + (1 / 2 : ℝ) * ‖t₀‖ ^ 2 ≤ ⟪t₀, d₀⟫_ℝ)
    (hC4 : (1 / 2 : ℝ) * ‖t₁‖ ^ 2 ≤ f₁)
    (hC2ub : f₁ + (1 / 2 : ℝ) * ‖t₁‖ ^ 2 ≤ ⟪t₁, w⟫_ℝ)
    (hC3 : f₁ + ⟪t₁, d₀ - w⟫_ℝ + (1 / 2 : ℝ) * ‖t₁ - t₀‖ ^ 2 ≤ f₀)
    (hC5 : (α / (1 - α)) / 2 * ‖w‖ ^ 2 ≤ h₁)
    (hC6 : h₁ + (α / (1 - α)) / 2 * ‖w‖ ^ 2 ≤ ⟪d₀ - t₀ - w, w⟫_ℝ) :
    2 * f₁ + 2 * h₁ + (1 + α / (1 - α)) * ‖w‖ ^ 2 ≤ (1 - α ^ 2) * ‖d₀‖ ^ 2 := by
  have h1α : 0 < 1 - α := sub_pos.2 hα1
  set l₁ : ℝ := 2 * (1 - α ^ 2)
  set l₂ : ℝ := 2 * α
  set l₃ : ℝ := 2 * α * (1 + α)
  set l₄ : ℝ := 2 * (1 - α ^ 2)
  set l₅ : ℝ := 2 * α
  set l₆ : ℝ := 2 * (1 + α)
  have hl₁ : 0 ≤ l₁ := by dsimp [l₁]; nlinarith
  have hl₂ : 0 ≤ l₂ := by positivity
  have hl₃ : 0 ≤ l₃ := by positivity
  have hl₄ : 0 ≤ l₄ := by dsimp [l₄]; nlinarith
  have hl₅ : 0 ≤ l₅ := by positivity
  have hl₆ : 0 ≤ l₆ := by positivity
  have hcomb :
      0 ≤ l₁ * (⟪t₀, d₀⟫_ℝ - f₀ - (1 / 2 : ℝ) * ‖t₀‖ ^ 2) +
          l₂ * (f₁ - (1 / 2 : ℝ) * ‖t₁‖ ^ 2) +
          l₃ * (⟪t₁, w⟫_ℝ - f₁ - (1 / 2 : ℝ) * ‖t₁‖ ^ 2) +
          l₄ * (f₀ - f₁ - ⟪t₁, d₀ - w⟫_ℝ - (1 / 2 : ℝ) * ‖t₁ - t₀‖ ^ 2) +
          l₅ * (h₁ - (α / (1 - α)) / 2 * ‖w‖ ^ 2) +
          l₆ * (⟪d₀ - t₀ - w, w⟫_ℝ - h₁ - (α / (1 - α)) / 2 * ‖w‖ ^ 2) := by
    have h1 : 0 ≤ ⟪t₀, d₀⟫_ℝ - f₀ - (1 / 2 : ℝ) * ‖t₀‖ ^ 2 := by linarith
    have h2 : 0 ≤ f₁ - (1 / 2 : ℝ) * ‖t₁‖ ^ 2 := sub_nonneg.2 hC4
    have h3 : 0 ≤ ⟪t₁, w⟫_ℝ - f₁ - (1 / 2 : ℝ) * ‖t₁‖ ^ 2 := by linarith
    have h4 : 0 ≤ f₀ - f₁ - ⟪t₁, d₀ - w⟫_ℝ - (1 / 2 : ℝ) * ‖t₁ - t₀‖ ^ 2 := by linarith
    have h5 : 0 ≤ h₁ - (α / (1 - α)) / 2 * ‖w‖ ^ 2 := sub_nonneg.2 hC5
    have h6 : 0 ≤ ⟪d₀ - t₀ - w, w⟫_ℝ - h₁ - (α / (1 - α)) / 2 * ‖w‖ ^ 2 := by linarith
    positivity
  set q : H := w - (1 - α) • (d₀ - t₀ + t₁)
  have hsq_q :
      ‖q‖ ^ 2 =
        ‖w‖ ^ 2 - 2 * (1 - α) * (⟪w, d₀⟫_ℝ - ⟪w, t₀⟫_ℝ + ⟪w, t₁⟫_ℝ) +
          (1 - α) ^ 2 *
            (‖d₀‖ ^ 2 + ‖t₀‖ ^ 2 + ‖t₁‖ ^ 2 - 2 * ⟪t₀, d₀⟫_ℝ +
              2 * ⟪t₁, d₀⟫_ℝ - 2 * ⟪t₁, t₀⟫_ℝ) := by
    dsimp [q]
    have h1 : ‖w - (1 - α) • (d₀ - t₀ + t₁)‖ ^ 2 =
        ‖w‖ ^ 2 - 2 * ⟪w, (1 - α) • (d₀ - t₀ + t₁)⟫_ℝ +
          ‖(1 - α) • (d₀ - t₀ + t₁)‖ ^ 2 := norm_sub_sq_real _ _
    have h2 : ‖(d₀ - t₀) + t₁‖ ^ 2 =
        ‖d₀ - t₀‖ ^ 2 + 2 * ⟪d₀ - t₀, t₁⟫_ℝ + ‖t₁‖ ^ 2 := norm_add_sq_real _ _
    rw [h1, norm_smul, Real.norm_of_nonneg h1α.le, mul_pow, h2, norm_sub_sq_real,
      inner_smul_right, inner_add_right, inner_sub_right, inner_sub_left,
      real_inner_comm t₀ d₀, real_inner_comm t₁ d₀, real_inner_comm t₁ t₀]
    ring
  have ht₁₀ : ‖t₁ - t₀‖ ^ 2 = ‖t₁‖ ^ 2 - 2 * ⟪t₁, t₀⟫_ℝ + ‖t₀‖ ^ 2 := norm_sub_sq_real t₁ t₀
  have hdw : ⟪d₀ - t₀ - w, w⟫_ℝ = ⟪w, d₀⟫_ℝ - ⟪w, t₀⟫_ℝ - ‖w‖ ^ 2 := by
    rw [inner_sub_left, inner_sub_left, real_inner_comm d₀ w, real_inner_comm t₀ w,
      real_inner_self_eq_norm_sq]
  have htd : ⟪t₁, d₀ - w⟫_ℝ = ⟪t₁, d₀⟫_ℝ - ⟪w, t₁⟫_ℝ := by
    rw [inner_sub_right, real_inner_comm t₁ w]
  have hid :
      (1 - α ^ 2) * ‖d₀‖ ^ 2 - (2 * f₁ + 2 * h₁ + (1 + α / (1 - α)) * ‖w‖ ^ 2) =
        (l₁ * (⟪t₀, d₀⟫_ℝ - f₀ - (1 / 2 : ℝ) * ‖t₀‖ ^ 2) +
          l₂ * (f₁ - (1 / 2 : ℝ) * ‖t₁‖ ^ 2) +
          l₃ * (⟪t₁, w⟫_ℝ - f₁ - (1 / 2 : ℝ) * ‖t₁‖ ^ 2) +
          l₄ * (f₀ - f₁ - ⟪t₁, d₀ - w⟫_ℝ - (1 / 2 : ℝ) * ‖t₁ - t₀‖ ^ 2) +
          l₅ * (h₁ - (α / (1 - α)) / 2 * ‖w‖ ^ 2) +
          l₆ * (⟪d₀ - t₀ - w, w⟫_ℝ - h₁ - (α / (1 - α)) / 2 * ‖w‖ ^ 2)) +
        ((1 + α) / (1 - α)) * ‖q‖ ^ 2 + (1 - α ^ 2) * ‖t₀‖ ^ 2 + α * (α + 2) * ‖t₁‖ ^ 2 := by
    rw [hsq_q, ht₁₀, hdw, htd, real_inner_comm t₁ w]
    dsimp [l₁, l₂, l₃, l₄, l₅, l₆]
    field_simp [h1α.ne']
    ring
  have hq_nonneg : 0 ≤ ((1 + α) / (1 - α)) * ‖q‖ ^ 2 := by positivity
  have ht₀_nonneg : 0 ≤ (1 - α ^ 2) * ‖t₀‖ ^ 2 := by
    have : 0 ≤ 1 - α ^ 2 := by nlinarith
    positivity
  have ht₁_nonneg : 0 ≤ α * (α + 2) * ‖t₁‖ ^ 2 := by positivity
  linarith

/-- Sharp one-step Lyapunov contraction at `k = 1` for SR2 Strongly Convex FISTA when
`0 < μ_g + μ_h`:
`itemDiscreteLyapunov (erealCompositeObj g h) (μ_g + μ_h) xStar (sr2WeightSeq L_g μ_g μ_h 1)
  (sr2FistaX g h L_g μ_g μ_h x₀ 1) (sr2FistaV g h L_g μ_g μ_h x₀ 1) ≤
  (1 - (μ_g + μ_h) ^ 2 / (L_g + μ_h) ^ 2) * ‖x₀ - xStar‖ ^ 2`. -/
theorem itemDiscreteLyapunov_one_le_e1Fac
    {g : H → ℝ} {h : H → EReal} {L_g μ_g μ_h : ℝ} {xStar : H}
    (hg_diff : Differentiable ℝ g) (hg_conv : StrongConvexOn Set.univ μ_g g)
    (hL : 0 < L_g) (hμL : μ_g < L_g) (hg_lip : ∀ x y : H, ‖∇ g x - ∇ g y‖ ≤ L_g * ‖x - y‖)
    (hh : TauCeti.IsProper h) (hlsc : LowerSemicontinuous h)
    (hgc : TauCeti.GeodesicallyConvex μ_h h) (hμ : 0 < μ_g + μ_h)
    (hmin : IsMinOn (TauCeti.erealCompositeObj g h) Set.univ xStar) (x₀ : H) :
    itemDiscreteLyapunov (TauCeti.erealCompositeObj g h) (μ_g + μ_h) xStar
        (sr2WeightSeq L_g μ_g μ_h 1)
        (sr2FistaX g h L_g μ_g μ_h x₀ 1) (sr2FistaV g h L_g μ_g μ_h x₀ 1) ≤
      (1 - (μ_g + μ_h) ^ 2 / (L_g + μ_h) ^ 2) * ‖x₀ - xStar‖ ^ 2 := by
  set L : ℝ := L_g - μ_g
  set μ : ℝ := μ_g + μ_h
  set x₁ : H := sr2FistaX g h L_g μ_g μ_h x₀ 1
  set v₁ : H := sr2FistaV g h L_g μ_g μ_h x₀ 1
  have hL_pos : 0 < L := sub_pos.2 hμL
  have hM_pos : 0 < L_g + μ_h := by linarith
  set α : ℝ := μ / (L_g + μ_h)
  have hα0 : 0 < α := div_pos hμ hM_pos
  have hα1 : α < 1 := (div_lt_one hM_pos).2 (by linarith)
  have h1α : 0 < 1 - α := sub_pos.2 hα1
  have hμ_rel : α / (1 - α) = μ / L := by
    have h1a : 1 - α = L / (L_g + μ_h) := by
      dsimp [α, L, μ]; field_simp [hM_pos.ne']; ring
    dsimp [α]; rw [h1a, div_div_div_cancel_right₀ hM_pos.ne']
  have hf_prop : TauCeti.IsProper (TauCeti.erealCompositeObj g h) :=
    isProper_erealCompositeObj g hh
  have hf_gc : TauCeti.GeodesicallyConvex μ (TauCeti.erealCompositeObj g h) :=
    geodesicallyConvex_erealCompositeObj hg_conv hh.ne_bot hgc
  have hxStar_top : TauCeti.erealCompositeObj g h xStar ≠ ⊤ := by
    obtain ⟨w, hw_top⟩ := hf_prop.exists_ne_top
    intro htop
    have hle := hmin (Set.mem_univ w)
    rw [htop] at hle
    exact hw_top (top_le_iff.1 hle)
  have hxStar_h_top : h xStar ≠ ⊤ := by
    intro htop; apply hxStar_top
    rw [TauCeti.erealCompositeObj_def, htop, EReal.coe_add_top]
  have hx₁_h_top : h x₁ ≠ ⊤ := apply_sr2FistaX_succ_ne_top hL hμL hμ.le hh hlsc hgc x₀ 0
  have hv₁_eq : v₁ = x₁ := sr2FistaV_one_eq_sr2FistaX_one g h L_g μ_g μ_h x₀
  have hA0 : sr2WeightSeq L_g μ_g μ_h 0 = 0 := sr2WeightSeq_zero L_g μ_g μ_h
  have hA1 : sr2WeightSeq L_g μ_g μ_h 1 = 2 / L := sr2WeightSeq_one L_g μ_g μ_h
  have hA1_ne : sr2WeightSeq L_g μ_g μ_h (0 + 1) ≠ 0 := by
    rw [zero_add, hA1]; exact div_ne_zero two_ne_zero hL_pos.ne'
  have hstep0 := (isItemSchemeStep_sr2Fista (g := g) hL hμL hμ.le hh hlsc hgc x₀ 0).1
  rw [sr2FistaX_zero, sr2FistaV_zero, hA0, hA1,
      sr2ExtrapolateZ_of_eq_zero rfl hA1_ne] at hstep0
  obtain ⟨_, _, u, hu_wdg, hv_eq⟩ := hstep0
  rw [show (0 + 1 : ℕ) = 1 from rfl] at hv_eq
  change v₁ - x₀ = ((2 / L - 0) / (2 * (1 + (μ_g + μ_h) * 0))) •
    (μ_g • x₀ + μ_h • x₁ - (μ_g + μ_h) • v₁ - u) at hv_eq
  rw [hv₁_eq, sub_zero, mul_zero, add_zero, mul_one] at hv_eq
  have hu_eq : u = L_g • (x₀ - x₁) := by
    have hmul : L • (x₁ - x₀) = μ_g • x₀ + μ_h • x₁ - μ • x₁ - u := by
      calc L • (x₁ - x₀) = L • (((2 / L) / 2) • (μ_g • x₀ + μ_h • x₁ - μ • x₁ - u)) := by
            rw [← hv_eq]
        _ = (L * ((2 / L) / 2)) • (μ_g • x₀ + μ_h • x₁ - μ • x₁ - u) := smul_smul _ _ _
        _ = μ_g • x₀ + μ_h • x₁ - μ • x₁ - u := by
            have h1 : L * ((2 / L) / 2) = 1 := by field_simp [hL_pos.ne']
            rw [h1, one_smul]
    have hsub : L • (x₁ - x₀) - (μ_g • x₀ + μ_h • x₁ - μ • x₁) = -u := by
      rw [hmul]; abel
    have hlin : L • (x₁ - x₀) - (μ_g • x₀ + μ_h • x₁ - μ • x₁) = -(L_g • (x₀ - x₁)) := by
      dsimp [L, μ]; module
    rw [hlin] at hsub
    exact neg_inj.1 hsub.symm
  have hzero_sub := (zero_mem_innerFrechetSubdiff_iff_isMinOn hf_prop hμ.le hf_gc).2 hmin
  have hξStar : -∇ g xStar ∈ VariationalAnalysis.innerFrechetSubdiff h xStar := by
    have hmem := (mem_innerFrechetSubdiff_erealCompositeObj_iff (hg_diff xStar)).1 hzero_sub
    simpa using hmem
  have hξ₁ : L_g • (x₀ - x₁) - ∇ g x₀ ∈ VariationalAnalysis.innerFrechetSubdiff h x₁ := by
    rw [mem_compositeWdg_iff, hu_eq] at hu_wdg
    exact hu_wdg
  set φ : H → ℝ := fun x ↦ g x - μ_g / 2 * ‖x‖ ^ 2
  have hφ_diff : Differentiable ℝ φ :=
    hg_diff.sub ((differentiable_id.norm_sq ℝ).const_mul (μ_g / 2))
  have hφ_grad : ∀ x : H, ∇ φ x = ∇ g x - μ_g • x := by
    intro x
    have h1 : HasGradientAt g (∇ g x) x := (hg_diff x).hasGradientAt
    have h2 : HasGradientAt (fun z : H ↦ μ_g / 2 * ‖z‖ ^ 2) (μ_g • x) x := by
      have hfd := (hasFDerivAt_id x).norm_sq.const_mul (μ_g / 2)
      refine hfd.congr_fderiv ?_
      ext y
      simp
      ring
    have hsub : HasGradientAt φ (∇ g x - μ_g • x) x := by
      have h12 := h1.sub h2
      rwa [← map_sub] at h12
    exact hsub.gradient
  have hφ_conv : StrongConvexOn Set.univ 0 φ := by
    rw [strongConvexOn_iff_convex] at hg_conv ⊢
    simpa [φ] using hg_conv
  have hφ_lip : ∀ x y : H, ‖∇ φ x - ∇ φ y‖ ≤ L * ‖x - y‖ := by
    intro x y
    have hbh := baillon_haddad_shifted_grad hg_diff hg_conv hμL hg_lip x y
    have hgrad_diff : ∇ φ x - ∇ φ y = (∇ g x - ∇ g y) - μ_g • (x - y) := by
      rw [hφ_grad x, hφ_grad y]; module
    rw [hgrad_diff]
    have hconv_ub : g x - g y - ⟪∇ g y, x - y⟫_ℝ - μ_g / 2 * ‖x - y‖ ^ 2 ≤
        L / 2 * ‖x - y‖ ^ 2 := by
      have hsm := (hasLipschitzGrad_of_differentiable_of_lipschitz hg_diff hL.le
        hg_lip).apply_le_add_inner_add_div_norm_sq y x
      rw [show L = L_g - μ_g from rfl]; linarith
    have hsq_le : ‖(∇ g x - ∇ g y) - μ_g • (x - y)‖ ^ 2 ≤ (L * ‖x - y‖) ^ 2 := by
      have h1 : 1 / (2 * L) * ‖(∇ g x - ∇ g y) - μ_g • (x - y)‖ ^ 2 ≤ L / 2 * ‖x - y‖ ^ 2 := by
        rw [← show L = L_g - μ_g from rfl] at hbh; linarith
      have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 2 * L)
      have h3 : 2 * L * (1 / (2 * L) * ‖(∇ g x - ∇ g y) - μ_g • (x - y)‖ ^ 2) =
          ‖(∇ g x - ∇ g y) - μ_g • (x - y)‖ ^ 2 := by field_simp [hL_pos.ne']
      have h4 : 2 * L * (L / 2 * ‖x - y‖ ^ 2) = (L * ‖x - y‖) ^ 2 := by ring
      linarith
    nlinarith [norm_nonneg ((∇ g x - ∇ g y) - μ_g • (x - y)),
      mul_nonneg hL_pos.le (norm_nonneg (x - y))]
  set d₀ : H := x₀ - xStar
  set w : H := x₁ - xStar
  set t₀ : H := L⁻¹ • (∇ φ x₀ - ∇ φ xStar)
  set t₁ : H := L⁻¹ • (∇ φ x₁ - ∇ φ xStar)
  set f₀ : ℝ := L⁻¹ * (φ x₀ - φ xStar - ⟪∇ φ xStar, d₀⟫_ℝ)
  set f₁ : ℝ := L⁻¹ * (φ x₁ - φ xStar - ⟪∇ φ xStar, w⟫_ℝ)
  set h₁ : ℝ := L⁻¹ * ((h x₁).toReal - (h xStar).toReal + ⟪∇ g xStar, w⟫_ℝ +
    μ_g / 2 * ‖w‖ ^ 2)
  have ht₀_norm : ‖t₀‖ ^ 2 = L⁻¹ ^ 2 * ‖∇ φ x₀ - ∇ φ xStar‖ ^ 2 := by
    dsimp [t₀]; rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hL_pos.le), mul_pow]
  have ht₁_norm : ‖t₁‖ ^ 2 = L⁻¹ ^ 2 * ‖∇ φ x₁ - ∇ φ xStar‖ ^ 2 := by
    dsimp [t₁]; rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hL_pos.le), mul_pow]
  have ht₁₀_norm : ‖t₁ - t₀‖ ^ 2 = L⁻¹ ^ 2 * ‖∇ φ x₁ - ∇ φ x₀‖ ^ 2 := by
    have hsub : t₁ - t₀ = L⁻¹ • (∇ φ x₁ - ∇ φ x₀) := by dsimp [t₁, t₀]; rw [← smul_sub]; abel_nf
    rw [hsub, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hL_pos.le), mul_pow]
  have hC0 : f₀ + (1 / 2 : ℝ) * ‖t₀‖ ^ 2 ≤ ⟪t₀, d₀⟫_ℝ := by
    have hbh := shifted_smooth_cocoercivity_upper hφ_diff hφ_conv hL_pos hφ_lip xStar x₀
    rw [ht₀_norm]; dsimp [f₀, t₀, d₀]
    rw [inner_smul_left, RCLike.conj_to_real]
    have h1 : (1 / 2 : ℝ) * (L⁻¹ ^ 2 * ‖∇ φ x₀ - ∇ φ xStar‖ ^ 2) =
        L⁻¹ * (1 / (2 * L) * ‖∇ φ xStar - ∇ φ x₀‖ ^ 2) := by
      rw [norm_sub_rev]; field_simp [hL_pos.ne']
    have h2 : ⟪∇ φ x₀ - ∇ φ xStar, x₀ - xStar⟫_ℝ =
        -⟪∇ φ xStar, x₀ - xStar⟫_ℝ - ⟪∇ φ x₀, xStar - x₀⟫_ℝ := by
      rw [inner_sub_left, show xStar - x₀ = -(x₀ - xStar) by abel, inner_neg_right]; ring
    rw [h1, ← mul_add]
    exact mul_le_mul_of_nonneg_left (by linarith) (inv_nonneg.2 hL_pos.le)
  have hC4 : (1 / 2 : ℝ) * ‖t₁‖ ^ 2 ≤ f₁ := by
    have hbh := shifted_smooth_cocoercivity_upper hφ_diff hφ_conv hL_pos hφ_lip x₁ xStar
    rw [ht₁_norm]; dsimp [f₁, w]
    have h1 : (1 / 2 : ℝ) * (L⁻¹ ^ 2 * ‖∇ φ x₁ - ∇ φ xStar‖ ^ 2) =
        L⁻¹ * (1 / (2 * L) * ‖∇ φ x₁ - ∇ φ xStar‖ ^ 2) := by field_simp [hL_pos.ne']
    rw [h1]
    exact mul_le_mul_of_nonneg_left hbh (inv_nonneg.2 hL_pos.le)
  have hC2ub : f₁ + (1 / 2 : ℝ) * ‖t₁‖ ^ 2 ≤ ⟪t₁, w⟫_ℝ := by
    have hbh := shifted_smooth_cocoercivity_upper hφ_diff hφ_conv hL_pos hφ_lip xStar x₁
    rw [ht₁_norm]; dsimp [f₁, t₁, w]
    rw [inner_smul_left, RCLike.conj_to_real]
    have h1 : (1 / 2 : ℝ) * (L⁻¹ ^ 2 * ‖∇ φ x₁ - ∇ φ xStar‖ ^ 2) =
        L⁻¹ * (1 / (2 * L) * ‖∇ φ xStar - ∇ φ x₁‖ ^ 2) := by
      rw [norm_sub_rev]; field_simp [hL_pos.ne']
    have h2 : ⟪∇ φ x₁ - ∇ φ xStar, x₁ - xStar⟫_ℝ =
        -⟪∇ φ xStar, x₁ - xStar⟫_ℝ - ⟪∇ φ x₁, xStar - x₁⟫_ℝ := by
      rw [inner_sub_left, show xStar - x₁ = -(x₁ - xStar) by abel, inner_neg_right]; ring
    rw [h1, ← mul_add]
    exact mul_le_mul_of_nonneg_left (by linarith) (inv_nonneg.2 hL_pos.le)
  have hC3 : f₁ + ⟪t₁, d₀ - w⟫_ℝ + (1 / 2 : ℝ) * ‖t₁ - t₀‖ ^ 2 ≤ f₀ := by
    have hbh := shifted_smooth_cocoercivity_upper hφ_diff hφ_conv hL_pos hφ_lip x₀ x₁
    rw [ht₁₀_norm]; dsimp [f₀, f₁, t₁, d₀, w]
    rw [inner_smul_left, RCLike.conj_to_real]
    have h1 : (1 / 2 : ℝ) * (L⁻¹ ^ 2 * ‖∇ φ x₁ - ∇ φ x₀‖ ^ 2) =
        L⁻¹ * (1 / (2 * L) * ‖∇ φ x₀ - ∇ φ x₁‖ ^ 2) := by
      rw [norm_sub_rev]; field_simp [hL_pos.ne']
    have h2 : ⟪∇ φ xStar, x₀ - x₁⟫_ℝ =
        ⟪∇ φ xStar, x₀ - xStar⟫_ℝ - ⟪∇ φ xStar, x₁ - xStar⟫_ℝ := by
      rw [show x₀ - x₁ = (x₀ - xStar) - (x₁ - xStar) by abel, inner_sub_right]
    have h3 : ⟪∇ φ x₁ - ∇ φ xStar, (x₀ - xStar) - (x₁ - xStar)⟫_ℝ =
        ⟪∇ φ x₁, x₀ - x₁⟫_ℝ - ⟪∇ φ xStar, x₀ - x₁⟫_ℝ := by
      rw [show (x₀ - xStar) - (x₁ - xStar) = x₀ - x₁ by abel, inner_sub_left]
    rw [h1, h3, ← mul_add, ← mul_add]
    exact mul_le_mul_of_nonneg_left (by linarith) (inv_nonneg.2 hL_pos.le)
  have hC5 : (α / (1 - α)) / 2 * ‖w‖ ^ 2 ≤ h₁ := by
    have hsub := toReal_sub_toReal_le_of_mem_innerFrechetSubdiff hh.ne_bot hgc hξStar hx₁_h_top
    rw [hμ_rel]; dsimp [h₁, w]
    have h2 : ⟪-∇ g xStar, xStar - x₁⟫_ℝ = ⟪∇ g xStar, x₁ - xStar⟫_ℝ := by
      rw [show xStar - x₁ = -(x₁ - xStar) by abel, inner_neg_left, inner_neg_right]; ring
    have hcoeff : (μ / L) / 2 * ‖x₁ - xStar‖ ^ 2 = L⁻¹ * ((μ / 2) * ‖x₁ - xStar‖ ^ 2) := by ring
    rw [norm_sub_rev xStar x₁] at hsub
    rw [hcoeff]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 hL_pos.le)
    dsimp [μ]
    linarith
  have hC6 : h₁ + (α / (1 - α)) / 2 * ‖w‖ ^ 2 ≤ ⟪d₀ - t₀ - w, w⟫_ℝ := by
    have hsub := toReal_sub_toReal_le_of_mem_innerFrechetSubdiff hh.ne_bot hgc hξ₁ hxStar_h_top
    rw [hμ_rel]; dsimp [h₁, d₀, t₀, w]
    have hvec : d₀ - t₀ - w =
        L⁻¹ • ((L_g • (x₀ - x₁) - ∇ g x₀) + ∇ g xStar + μ_g • (x₁ - xStar)) := by
      have h1 : L • (d₀ - t₀ - w) =
          (L_g • (x₀ - x₁) - ∇ g x₀) + ∇ g xStar + μ_g • (x₁ - xStar) := by
        dsimp [d₀, t₀, w]
        rw [hφ_grad x₀, hφ_grad xStar, smul_sub, smul_sub, smul_smul,
          mul_inv_cancel₀ hL_pos.ne', one_smul, show L = L_g - μ_g from rfl]
        module
      calc d₀ - t₀ - w = (L⁻¹ * L) • (d₀ - t₀ - w) := by
            rw [inv_mul_cancel₀ hL_pos.ne', one_smul]
        _ = L⁻¹ • (L • (d₀ - t₀ - w)) := (smul_smul _ _ _).symm
        _ = L⁻¹ • ((L_g • (x₀ - x₁) - ∇ g x₀) + ∇ g xStar + μ_g • (x₁ - xStar)) := by rw [h1]
    rw [hvec, inner_smul_left, RCLike.conj_to_real]
    have hinner_id : ⟪(L_g • (x₀ - x₁) - ∇ g x₀) + ∇ g xStar + μ_g • (x₁ - xStar), x₁ - xStar⟫_ℝ =
        ⟪L_g • (x₀ - x₁) - ∇ g x₀, x₁ - xStar⟫_ℝ + ⟪∇ g xStar, x₁ - xStar⟫_ℝ +
          μ_g * ‖x₁ - xStar‖ ^ 2 := by
      rw [inner_add_left, inner_add_left, inner_smul_left, RCLike.conj_to_real,
        real_inner_self_eq_norm_sq]
    have hcoeff : (μ / L) / 2 * ‖x₁ - xStar‖ ^ 2 = L⁻¹ * ((μ / 2) * ‖x₁ - xStar‖ ^ 2) := by ring
    rw [hcoeff, ← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 hL_pos.le)
    dsimp [μ]
    linarith
  have hpep := pep_first_step_e1_bound hα0 hα1 hC0 hC4 hC2ub hC3 hC5 hC6
  have hf₁_h₁ : 2 * f₁ + 2 * h₁ =
      (2 / L) * (TauCeti.compositeObj g h x₁ - TauCeti.compositeObj g h xStar) := by
    dsimp [f₁, h₁, w]
    rw [show φ x₁ = g x₁ - μ_g / 2 * ‖x₁‖ ^ 2 from rfl,
      show φ xStar = g xStar - μ_g / 2 * ‖xStar‖ ^ 2 from rfl,
      TauCeti.compositeObj_def, TauCeti.compositeObj_def, hφ_grad xStar, inner_sub_left,
      inner_smul_left, RCLike.conj_to_real]
    have hsq : μ_g / 2 * ‖x₁‖ ^ 2 - μ_g / 2 * ‖xStar‖ ^ 2 - μ_g * ⟪xStar, x₁ - xStar⟫_ℝ =
        μ_g / 2 * ‖x₁ - xStar‖ ^ 2 := by
      have hx1 : x₁ = xStar + (x₁ - xStar) := by abel
      conv_lhs => lhs; lhs; rhs; rw [hx1]
      rw [norm_add_sq_real]; ring
    have h2L : 2 * L⁻¹ = 2 / L := by ring
    rw [← h2L, mul_assoc, ← mul_add, ← mul_add]
    congr 2
    linarith
  have hlyap_eq :
      itemDiscreteLyapunov (TauCeti.erealCompositeObj g h) μ xStar (sr2WeightSeq L_g μ_g μ_h 1)
        x₁ v₁ = 2 * f₁ + 2 * h₁ + (1 + α / (1 - α)) * ‖w‖ ^ 2 := by
    rw [itemDiscreteLyapunov_erealCompositeObj hh.ne_bot hx₁_h_top hxStar_h_top, hA1, hv₁_eq,
      hμ_rel, hf₁_h₁]
    dsimp [w]
    have hcoeff : (2 / L) * (-(μ / 2)) + (1 + μ * (2 / L)) = 1 + μ / L := by
      field_simp [hL_pos.ne']; ring
    calc (2 / L) * (TauCeti.compositeObj g h x₁ - TauCeti.compositeObj g h xStar -
            μ / 2 * ‖x₁ - xStar‖ ^ 2) + (1 + μ * (2 / L)) * ‖x₁ - xStar‖ ^ 2
        = (2 / L) * (TauCeti.compositeObj g h x₁ - TauCeti.compositeObj g h xStar) +
            ((2 / L) * (-(μ / 2)) + (1 + μ * (2 / L))) * ‖x₁ - xStar‖ ^ 2 := by ring
      _ = (2 / L) * (TauCeti.compositeObj g h x₁ - TauCeti.compositeObj g h xStar) +
            (1 + μ / L) * ‖x₁ - xStar‖ ^ 2 := by rw [hcoeff]
  rw [hlyap_eq]
  dsimp [α, d₀] at hpep
  rw [div_pow] at hpep
  exact hpep

/-- For every `k ≥ 1`, the discrete Lyapunov energy along SR2 Strongly Convex FISTA satisfies
`E_k ≤ (1 - (μ_g + μ_h) ^ 2 / (L_g + μ_h) ^ 2) * ‖x₀ - xStar‖ ^ 2`. -/
theorem itemDiscreteLyapunov_sr2Fista_le_e1Fac
    {g : H → ℝ} {h : H → EReal} {L_g μ_g μ_h : ℝ} {xStar : H}
    (hg_diff : Differentiable ℝ g) (hg_conv : StrongConvexOn Set.univ μ_g g)
    (hL : 0 < L_g) (hμL : μ_g < L_g) (hg_lip : ∀ x y : H, ‖∇ g x - ∇ g y‖ ≤ L_g * ‖x - y‖)
    (hh : TauCeti.IsProper h) (hlsc : LowerSemicontinuous h)
    (hgc : TauCeti.GeodesicallyConvex μ_h h) (hμ : 0 < μ_g + μ_h)
    (hmin : IsMinOn (TauCeti.erealCompositeObj g h) Set.univ xStar)
    (x₀ : H) {k : ℕ} (hk : 1 ≤ k) :
    itemDiscreteLyapunov (TauCeti.erealCompositeObj g h) (μ_g + μ_h) xStar
        (sr2WeightSeq L_g μ_g μ_h k)
        (sr2FistaX g h L_g μ_g μ_h x₀ k) (sr2FistaV g h L_g μ_g μ_h x₀ k) ≤
      (1 - (μ_g + μ_h) ^ 2 / (L_g + μ_h) ^ 2) * ‖x₀ - xStar‖ ^ 2 := by
  have hxStar_top : TauCeti.erealCompositeObj g h xStar ≠ ⊤ := by
    obtain ⟨w, hw_top⟩ := (isProper_erealCompositeObj g hh).exists_ne_top
    intro htop
    have hle := hmin (Set.mem_univ w)
    rw [htop] at hle
    exact hw_top (top_le_iff.1 hle)
  have hant := antitone_itemDiscreteLyapunov_sr2Fista hg_diff hg_conv hL hμL hg_lip hh hlsc hgc
    hμ.le hxStar_top x₀
  exact (hant hk).trans (itemDiscreteLyapunov_one_le_e1Fac hg_diff hg_conv hL hμL hg_lip hh hlsc
    hgc hμ hmin x₀)

/-- Telescoping iterate-deviation bound for SR2 Strongly Convex FISTA for all `k ≥ 1` when
`0 < μ_g + μ_h`: `‖x_k - xStar‖ ≤ (S_{k-1} + (A_k - A_{k-1}) * u_k) / A_k * ‖x₀ - xStar‖`. -/
theorem norm_sr2FistaX_sub_le_telescoping
    {g : H → ℝ} {h : H → EReal} {L_g μ_g μ_h : ℝ} {xStar : H}
    (hg_diff : Differentiable ℝ g) (hg_conv : StrongConvexOn Set.univ μ_g g)
    (hL : 0 < L_g) (hμL : μ_g < L_g) (hg_lip : ∀ x y : H, ‖∇ g x - ∇ g y‖ ≤ L_g * ‖x - y‖)
    (hh : TauCeti.IsProper h) (hlsc : LowerSemicontinuous h)
    (hgc : TauCeti.GeodesicallyConvex μ_h h) (hμ : 0 < μ_g + μ_h)
    (hmin : IsMinOn (TauCeti.erealCompositeObj g h) Set.univ xStar)
    {x₀ : H} (hx₀ : x₀ ≠ xStar) {k : ℕ} (hk : 1 ≤ k) :
    let A := sr2WeightSeq L_g μ_g μ_h
    let E := 1 - (μ_g + μ_h) ^ 2 / (L_g + μ_h) ^ 2
    let S_prev := Real.sqrt E * ∑ j ∈ Finset.range (k - 1),
      (A (j + 1) - A j) / Real.sqrt (1 + (μ_g + μ_h) * A (j + 1))
    let u := ‖sr2FistaV g h L_g μ_g μ_h x₀ k - xStar‖ / ‖x₀ - xStar‖
    ‖sr2FistaX g h L_g μ_g μ_h x₀ k - xStar‖ ≤
      ((S_prev + (A k - A (k - 1)) * u) / A k) * ‖x₀ - xStar‖ := by
  intro A E S_prev u
  set μ : ℝ := μ_g + μ_h
  set x : ℕ → H := sr2FistaX g h L_g μ_g μ_h x₀
  set v : ℕ → H := sr2FistaV g h L_g μ_g μ_h x₀
  set y : ℕ → H := fun j ↦ A j • (x j - xStar)
  have hd₀_pos : 0 < ‖x₀ - xStar‖ := norm_pos_iff.2 (sub_ne_zero.2 hx₀)
  have hAk_pos : 0 < A k := by
    rw [show k = k - 1 + 1 by omega]; exact sr2WeightSeq_pos_succ hμL hμ.le (k - 1)
  have hy₀ : y 0 = 0 := by dsimp [y, A]; rw [zero_smul]
  have hy_step : ∀ j : ℕ, y (j + 1) - y j = (A (j + 1) - A j) • (v (j + 1) - xStar) := by
    intro j
    have hstep := (isItemSchemeStep_sr2Fista (g := g) hL hμL hμ.le hh hlsc hgc x₀ j).1
    have hsmul := hstep.smul_v_sub_x_eq
    dsimp [y]
    calc A (j + 1) • (x (j + 1) - xStar) - A j • (x j - xStar)
        = (A (j + 1) - A j) • (x (j + 1) - xStar) + A j • (x (j + 1) - x j) := by module
      _ = (A (j + 1) - A j) • (x (j + 1) - xStar) +
            (A (j + 1) - A j) • (v (j + 1) - x (j + 1)) := by rw [hsmul]
      _ = (A (j + 1) - A j) • (v (j + 1) - xStar) := by module
  have hy_norm : ∀ j : ℕ, ‖y (j + 1) - y j‖ ≤
      ((A (j + 1) - A j) / Real.sqrt (1 + μ * A (j + 1))) * (Real.sqrt E * ‖x₀ - xStar‖) := by
    intro j
    have hAj1_pos : 0 < A (j + 1) := sr2WeightSeq_pos_succ hμL hμ.le j
    have hsub_nonneg : 0 ≤ A (j + 1) - A j :=
      sub_nonneg.2 (sr2WeightSeq_strictMono hμL hμ.le (Nat.lt_succ_self j)).le
    have hden_pos : 0 < 1 + μ * A (j + 1) := by positivity
    have hlyap_j1 := itemDiscreteLyapunov_sr2Fista_le_e1Fac hg_diff hg_conv hL hμL hg_lip hh hlsc
      hgc hμ hmin x₀ (Nat.le_add_left 1 j)
    have hxj1_top : h (x (j + 1)) ≠ ⊤ :=
      apply_sr2FistaX_succ_ne_top hL hμL hμ.le hh hlsc hgc x₀ j
    have hxStar_top : h xStar ≠ ⊤ := isMinOn_erealCompositeObj_ne_top hh hmin
    have hbreg := toReal_sub_half_norm_sq_nonneg_of_isMinOn (isProper_erealCompositeObj g hh) hμ.le
      (geodesicallyConvex_erealCompositeObj hg_conv hh.ne_bot hgc) hmin
      ((TauCeti.erealCompositeObj_eq_top_iff).not.2 hxj1_top)
    rw [toReal_erealCompositeObj (hh.ne_bot _) hxj1_top,
      toReal_erealCompositeObj (hh.ne_bot _) hxStar_top] at hbreg
    rw [itemDiscreteLyapunov_erealCompositeObj hh.ne_bot hxj1_top hxStar_top] at hlyap_j1
    have hv_sq : ‖v (j + 1) - xStar‖ ^ 2 ≤ (E * ‖x₀ - xStar‖ ^ 2) / (1 + μ * A (j + 1)) := by
      rw [le_div_iff₀ hden_pos]
      have hnonneg : 0 ≤ A (j + 1) * (TauCeti.compositeObj g h (x (j + 1)) -
          TauCeti.compositeObj g h xStar - μ / 2 * ‖x (j + 1) - xStar‖ ^ 2) :=
        mul_nonneg hAj1_pos.le hbreg
      linarith
    have hv_norm : ‖v (j + 1) - xStar‖ ≤
        (Real.sqrt E * ‖x₀ - xStar‖) / Real.sqrt (1 + μ * A (j + 1)) := by
      have hE_nonneg : 0 ≤ E := (e1Fac_pos hμL hμ.le).le
      have hsq_eq : ((Real.sqrt E * ‖x₀ - xStar‖) / Real.sqrt (1 + μ * A (j + 1))) ^ 2 =
          (E * ‖x₀ - xStar‖ ^ 2) / (1 + μ * A (j + 1)) := by
        rw [div_pow, mul_pow, Real.sq_sqrt hE_nonneg, Real.sq_sqrt hden_pos.le]
      rw [← hsq_eq] at hv_sq
      nlinarith [norm_nonneg (v (j + 1) - xStar),
        show 0 ≤ (Real.sqrt E * ‖x₀ - xStar‖) / Real.sqrt (1 + μ * A (j + 1)) by positivity]
    rw [hy_step j, norm_smul, Real.norm_of_nonneg hsub_nonneg]
    calc (A (j + 1) - A j) * ‖v (j + 1) - xStar‖
        ≤ (A (j + 1) - A j) * ((Real.sqrt E * ‖x₀ - xStar‖) / Real.sqrt (1 + μ * A (j + 1))) :=
          mul_le_mul_of_nonneg_left hv_norm hsub_nonneg
      _ = ((A (j + 1) - A j) / Real.sqrt (1 + μ * A (j + 1))) * (Real.sqrt E * ‖x₀ - xStar‖) := by
          ring
  have hy_sum : y k = ∑ j ∈ Finset.range k, (y (j + 1) - y j) := by
    rw [Finset.sum_range_sub y k, hy₀, sub_zero]
  have hy_split : ∑ j ∈ Finset.range k, ‖y (j + 1) - y j‖ =
      ∑ j ∈ Finset.range (k - 1), ‖y (j + 1) - y j‖ + ‖y k - y (k - 1)‖ := by
    have hk_eq : k = (k - 1) + 1 := by omega
    conv_lhs => rw [hk_eq, Finset.sum_range_succ]
    congr 1; rw [← hk_eq]
  have hy_last : ‖y k - y (k - 1)‖ = (A k - A (k - 1)) * u * ‖x₀ - xStar‖ := by
    have hsub_nonneg : 0 ≤ A k - A (k - 1) :=
      sub_nonneg.2 (sr2WeightSeq_strictMono hμL hμ.le (by omega)).le
    have hdiff : y k - y (k - 1) = (A k - A (k - 1)) • (v k - xStar) := by
      have hst := hy_step (k - 1)
      rwa [show k - 1 + 1 = k by omega] at hst
    rw [hdiff, norm_smul, Real.norm_of_nonneg hsub_nonneg]
    dsimp [u, v]; field_simp [hd₀_pos.ne']
  have hy_prev : ∑ j ∈ Finset.range (k - 1), ‖y (j + 1) - y j‖ ≤ S_prev * ‖x₀ - xStar‖ := by
    calc ∑ j ∈ Finset.range (k - 1), ‖y (j + 1) - y j‖
        ≤ ∑ j ∈ Finset.range (k - 1),
            ((A (j + 1) - A j) / Real.sqrt (1 + μ * A (j + 1))) * (Real.sqrt E * ‖x₀ - xStar‖) :=
          Finset.sum_le_sum fun j _ ↦ hy_norm j
      _ = (∑ j ∈ Finset.range (k - 1), (A (j + 1) - A j) / Real.sqrt (1 + μ * A (j + 1))) *
            (Real.sqrt E * ‖x₀ - xStar‖) := by rw [← Finset.sum_mul]
      _ = S_prev * ‖x₀ - xStar‖ := by dsimp [S_prev]; ring
  have hyk_norm : ‖y k‖ ≤ (S_prev + (A k - A (k - 1)) * u) * ‖x₀ - xStar‖ := by
    rw [hy_sum]
    calc ‖∑ j ∈ Finset.range k, (y (j + 1) - y j)‖
        ≤ ∑ j ∈ Finset.range k, ‖y (j + 1) - y j‖ := norm_sum_le _ _
      _ = ∑ j ∈ Finset.range (k - 1), ‖y (j + 1) - y j‖ + ‖y k - y (k - 1)‖ := hy_split
      _ ≤ S_prev * ‖x₀ - xStar‖ + (A k - A (k - 1)) * u * ‖x₀ - xStar‖ := by linarith [hy_last]
      _ = (S_prev + (A k - A (k - 1)) * u) * ‖x₀ - xStar‖ := by ring
  have hxk_eq : ‖x k - xStar‖ = ‖y k‖ / A k := by
    dsimp [y]; rw [norm_smul, Real.norm_of_nonneg hAk_pos.le]; field_simp [hAk_pos.ne']
  rw [hxk_eq]
  calc ‖y k‖ / A k
      ≤ ((S_prev + (A k - A (k - 1)) * u) * ‖x₀ - xStar‖) / A k :=
        div_le_div_of_nonneg_right hyk_norm hAk_pos.le
    _ = ((S_prev + (A k - A (k - 1)) * u) / A k) * ‖x₀ - xStar‖ := by ring

/-- Sharp exponential convergence rate of SR2 Strongly Convex FISTA for all `k ≥ 1` when
`0 < μ_g + μ_h`:
`compositeObj g h (sr2FistaX g h L_g μ_g μ_h x₀ k) - compositeObj g h xStar ≤
  (L_g - μ_g) / 2 * (sr2GrowthFactor L_g μ_g μ_h ^ (k - 1))⁻¹ * ‖x₀ - xStar‖ ^ 2`. -/
theorem compositeObj_sr2FistaX_sub_le_exp_rate
    {g : H → ℝ} {h : H → EReal} {L_g μ_g μ_h : ℝ} {xStar : H}
    (hg_diff : Differentiable ℝ g) (hg_conv : StrongConvexOn Set.univ μ_g g)
    (hL : 0 < L_g) (hμL : μ_g < L_g) (hg_lip : ∀ x y : H, ‖∇ g x - ∇ g y‖ ≤ L_g * ‖x - y‖)
    (hh : TauCeti.IsProper h) (hlsc : LowerSemicontinuous h)
    (hgc : TauCeti.GeodesicallyConvex μ_h h) (hμ : 0 < μ_g + μ_h)
    (hmin : IsMinOn (TauCeti.erealCompositeObj g h) Set.univ xStar)
    (x₀ : H) {k : ℕ} (hk : 1 ≤ k) :
    TauCeti.compositeObj g h (sr2FistaX g h L_g μ_g μ_h x₀ k) -
        TauCeti.compositeObj g h xStar ≤
      ((L_g - μ_g) / 2) * (sr2GrowthFactor L_g μ_g μ_h ^ (k - 1))⁻¹ * ‖x₀ - xStar‖ ^ 2 := by
  set A := sr2WeightSeq L_g μ_g μ_h
  set μ := μ_g + μ_h
  set r := sr2GrowthFactor L_g μ_g μ_h
  set E := 1 - μ ^ 2 / (L_g + μ_h) ^ 2
  set xk := sr2FistaX g h L_g μ_g μ_h x₀ k
  set vk := sr2FistaV g h L_g μ_g μ_h x₀ k
  have hAk_pos : 0 < A k := by
    rw [show k = k - 1 + 1 by omega]; exact sr2WeightSeq_pos_succ hμL hμ.le (k - 1)
  have hxk_top : h xk ≠ ⊤ := by
    dsimp [xk]; rw [show k = k - 1 + 1 by omega]
    exact apply_sr2FistaX_succ_ne_top hL hμL hμ.le hh hlsc hgc x₀ _
  have hxStar_top : h xStar ≠ ⊤ := isMinOn_erealCompositeObj_ne_top hh hmin
  by_cases hx₀ : x₀ = xStar
  · subst hx₀
    have hv_eq : ∀ m : ℕ, sr2FistaV g h L_g μ_g μ_h x₀ m = x₀ := by
      intro m
      cases m with
      | zero => exact sr2FistaV_zero g h L_g μ_g μ_h x₀
      | succ m =>
        have hlyap := itemDiscreteLyapunov_sr2Fista_le_e1Fac hg_diff hg_conv hL hμL hg_lip hh hlsc
          hgc hμ hmin x₀ (Nat.succ_pos m)
        have hxm1_top : h (sr2FistaX g h L_g μ_g μ_h x₀ (m + 1)) ≠ ⊤ :=
          apply_sr2FistaX_succ_ne_top hL hμL hμ.le hh hlsc hgc x₀ m
        rw [itemDiscreteLyapunov_erealCompositeObj hh.ne_bot hxm1_top hxStar_top] at hlyap
        have hbreg := toReal_sub_half_norm_sq_nonneg_of_isMinOn (isProper_erealCompositeObj g hh)
          hμ.le (geodesicallyConvex_erealCompositeObj hg_conv hh.ne_bot hgc) hmin
          ((TauCeti.erealCompositeObj_eq_top_iff).not.2 hxm1_top)
        rw [toReal_erealCompositeObj (hh.ne_bot _) hxm1_top,
          toReal_erealCompositeObj (hh.ne_bot x₀) hxStar_top] at hbreg
        have hAm1_pos : 0 < A (m + 1) := sr2WeightSeq_pos_succ hμL hμ.le m
        have hden_pos : 0 < 1 + μ * A (m + 1) := by linarith [mul_pos hμ hAm1_pos]
        simp only [sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
          mul_zero] at hlyap
        have hterm1 : 0 ≤ A (m + 1) * (TauCeti.compositeObj g h
            (sr2FistaX g h L_g μ_g μ_h x₀ (m + 1)) - TauCeti.compositeObj g h x₀ -
            μ / 2 * ‖sr2FistaX g h L_g μ_g μ_h x₀ (m + 1) - x₀‖ ^ 2) :=
          mul_nonneg hAm1_pos.le hbreg
        have hterm2_nonpos :
            (1 + μ * A (m + 1)) * ‖sr2FistaV g h L_g μ_g μ_h x₀ (m + 1) - x₀‖ ^ 2 ≤ 0 := by
          linarith
        have hnorm_sq : ‖sr2FistaV g h L_g μ_g μ_h x₀ (m + 1) - x₀‖ ^ 2 = 0 :=
          le_antisymm (nonpos_of_mul_nonpos_right hterm2_nonpos hden_pos) (sq_nonneg _)
        exact sub_eq_zero.1 (norm_le_zero_iff.1
          (by nlinarith [norm_nonneg (sr2FistaV g h L_g μ_g μ_h x₀ (m + 1) - x₀)]))
    have hx_eq : ∀ m : ℕ, sr2FistaX g h L_g μ_g μ_h x₀ m = x₀ := by
      intro m
      induction m with
      | zero => exact sr2FistaX_zero g h L_g μ_g μ_h x₀
      | succ m ih =>
        have hsmul :=
          (isItemSchemeStep_sr2Fista (g := g) hL hμL hμ.le hh hlsc hgc x₀ m).1.smul_v_sub_x_eq
        rw [hv_eq (m + 1), ih] at hsmul
        have hAm1_pos : 0 < A (m + 1) := sr2WeightSeq_pos_succ hμL hμ.le m
        have hcomb : A (m + 1) • (sr2FistaX g h L_g μ_g μ_h x₀ (m + 1) - x₀) = 0 := by
          calc A (m + 1) • (sr2FistaX g h L_g μ_g μ_h x₀ (m + 1) - x₀)
              = A m • (sr2FistaX g h L_g μ_g μ_h x₀ (m + 1) - x₀) -
                  (A (m + 1) - A m) • (x₀ - sr2FistaX g h L_g μ_g μ_h x₀ (m + 1)) := by module
            _ = 0 := by rw [hsmul, sub_self]
        exact sub_eq_zero.1 ((smul_eq_zero.1 hcomb).resolve_left hAm1_pos.ne')
    dsimp [xk]
    simp [hx_eq k]
  · have hd₀_pos : 0 < ‖x₀ - xStar‖ := norm_pos_iff.2 (sub_ne_zero.2 hx₀)
    have hd₀_sq_pos : 0 < ‖x₀ - xStar‖ ^ 2 := sq_pos_of_pos hd₀_pos
    have hE_nonneg : 0 ≤ E := (e1Fac_pos hμL hμ.le).le
    set S_prev := Real.sqrt E * ∑ j ∈ Finset.range (k - 1),
      (A (j + 1) - A j) / Real.sqrt (1 + μ * A (j + 1))
    set u := ‖vk - xStar‖ / ‖x₀ - xStar‖
    have hS0 : 0 ≤ S_prev := by
      dsimp [S_prev]
      refine mul_nonneg (Real.sqrt_nonneg _) (Finset.sum_nonneg fun j _ ↦ ?_)
      have hsub : 0 ≤ A (j + 1) - A j :=
        sub_nonneg.2 (sr2WeightSeq_strictMono hμL hμ.le (Nat.lt_succ_self j)).le
      positivity
    have hu0 : 0 ≤ u := by positivity
    have hS_bound :
        (k = 1 → S_prev = 0) ∧
        (k = 2 → S_prev ≤ Real.sqrt (E * A 1 / μ)) ∧
        (3 ≤ k → S_prev ≤ (1 + 1 / Real.sqrt r) * Real.sqrt (E * A (k - 1) / μ)) := by
      refine ⟨fun hk1 ↦ ?_, fun hk2 ↦ ?_, fun hk3 ↦ ?_⟩
      · simp [S_prev, hk1]
      · subst hk2
        dsimp [S_prev]
        rw [Finset.sum_singleton]
        calc Real.sqrt E * ((A 1 - A 0) / Real.sqrt (1 + μ * A 1))
            ≤ Real.sqrt E * Real.sqrt (A 1 / μ) :=
              mul_le_mul_of_nonneg_left (sr2WeightSeq_one_div_sqrt_le hμL hμ) (Real.sqrt_nonneg _)
          _ = Real.sqrt (E * A 1 / μ) := by
              rw [← Real.sqrt_mul hE_nonneg]; congr 1; ring
      · dsimp [S_prev]
        calc Real.sqrt E * ∑ j ∈ Finset.range (k - 1),
              (A (j + 1) - A j) / Real.sqrt (1 + μ * A (j + 1))
            ≤ Real.sqrt E * ((1 + 1 / Real.sqrt r) * Real.sqrt (A (k - 1) / μ)) :=
              mul_le_mul_of_nonneg_left (telescoping_sqrt_bound hL hμL hμ (by omega))
                (Real.sqrt_nonneg _)
          _ = (1 + 1 / Real.sqrt r) * (Real.sqrt E * Real.sqrt (A (k - 1) / μ)) := by ring
          _ = (1 + 1 / Real.sqrt r) * Real.sqrt (E * A (k - 1) / μ) := by
              rw [← Real.sqrt_mul hE_nonneg]; congr 1; ring
    have hlyap := itemDiscreteLyapunov_sr2Fista_le_e1Fac hg_diff hg_conv hL hμL hg_lip hh hlsc hgc
      hμ hmin x₀ hk
    rw [itemDiscreteLyapunov_erealCompositeObj hh.ne_bot hxk_top hxStar_top] at hlyap
    have hv_eq : ‖vk - xStar‖ ^ 2 = u ^ 2 * ‖x₀ - xStar‖ ^ 2 := by
      dsimp [u]; rw [div_pow]; field_simp [hd₀_sq_pos.ne']
    have hbreg_le :
        TauCeti.compositeObj g h xk - TauCeti.compositeObj g h xStar - μ / 2 * ‖xk - xStar‖ ^ 2 ≤
          ((E - (1 + μ * A k) * u ^ 2) / A k) * ‖x₀ - xStar‖ ^ 2 := by
      rw [hv_eq] at hlyap
      have hmul : A k * (TauCeti.compositeObj g h xk - TauCeti.compositeObj g h xStar -
          μ / 2 * ‖xk - xStar‖ ^ 2) ≤ (E - (1 + μ * A k) * u ^ 2) * ‖x₀ - xStar‖ ^ 2 := by
        linarith
      calc TauCeti.compositeObj g h xk - TauCeti.compositeObj g h xStar - μ / 2 * ‖xk - xStar‖ ^ 2
          = (A k * (TauCeti.compositeObj g h xk - TauCeti.compositeObj g h xStar -
              μ / 2 * ‖xk - xStar‖ ^ 2)) / A k := by
            rw [mul_div_cancel_left₀ _ hAk_pos.ne']
        _ ≤ ((E - (1 + μ * A k) * u ^ 2) * ‖x₀ - xStar‖ ^ 2) / A k :=
            div_le_div_of_nonneg_right hmul hAk_pos.le
        _ = ((E - (1 + μ * A k) * u ^ 2) / A k) * ‖x₀ - xStar‖ ^ 2 := by ring
    have hx_norm := norm_sr2FistaX_sub_le_telescoping hg_diff hg_conv hL hμL hg_lip hh hlsc hgc hμ
      hmin hx₀ hk
    have hquad_le :
        μ / 2 * ‖xk - xStar‖ ^ 2 ≤
          (μ / 2) * ((S_prev + (A k - A (k - 1)) * u) / A k) ^ 2 * ‖x₀ - xStar‖ ^ 2 := by
      have hsub_nonneg : 0 ≤ A k - A (k - 1) :=
        sub_nonneg.2 (sr2WeightSeq_strictMono hμL hμ.le (by omega)).le
      have hrhs_nonneg : 0 ≤ ((S_prev + (A k - A (k - 1)) * u) / A k) * ‖x₀ - xStar‖ := by
        positivity
      have hsq : ‖xk - xStar‖ ^ 2 ≤
          (((S_prev + (A k - A (k - 1)) * u) / A k) * ‖x₀ - xStar‖) ^ 2 := by
        nlinarith [norm_nonneg (xk - xStar)]
      calc μ / 2 * ‖xk - xStar‖ ^ 2
          ≤ μ / 2 * ((((S_prev + (A k - A (k - 1)) * u) / A k) * ‖x₀ - xStar‖) ^ 2) :=
            mul_le_mul_of_nonneg_left hsq (by positivity)
        _ = (μ / 2) * ((S_prev + (A k - A (k - 1)) * u) / A k) ^ 2 * ‖x₀ - xStar‖ ^ 2 := by ring
    have hsharp := sharp_lyapunov_to_exp_rate hL hμL hμ hk hS0 hS_bound hu0
    calc TauCeti.compositeObj g h xk - TauCeti.compositeObj g h xStar
        = (TauCeti.compositeObj g h xk - TauCeti.compositeObj g h xStar -
            μ / 2 * ‖xk - xStar‖ ^ 2) + μ / 2 * ‖xk - xStar‖ ^ 2 := by ring
      _ ≤ (((E - (1 + μ * A k) * u ^ 2) / A k) +
            (μ / 2) * ((S_prev + (A k - A (k - 1)) * u) / A k) ^ 2) * ‖x₀ - xStar‖ ^ 2 := by
          linarith
      _ ≤ (((L_g - μ_g) / 2) * (r ^ (k - 1))⁻¹) * ‖x₀ - xStar‖ ^ 2 :=
          mul_le_mul_of_nonneg_right hsharp hd₀_sq_pos.le

end SharpExponentialRate

/-! ### 2. Theorem 6: Implicit ITEM Scheme and Explicit SR2 FISTA Rates -/

section TheoremSixRates

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private lemma tanh_half_mul_sq_le_one (u : ℝ) : Real.tanh u ^ 2 ≤ 1 := by
  have hcs := Real.cosh_sq_sub_sinh_sq u
  have hc_pos : 0 < Real.cosh u ^ 2 := sq_pos_of_pos (Real.cosh_pos u)
  rw [Real.tanh_eq_sinh_div_cosh, div_pow, div_le_one hc_pos]
  linarith [sq_nonneg (Real.sinh u)]

omit [InnerProductSpace ℝ H] in
private lemma norm_sub_le_two_cosh_sub_one_div_sinh_sq {μ t : ℝ} {x xStar x₀ : H}
    (hμ : 0 < μ) (ht : t ≠ 0)
    (hbound : Real.sinh (Real.sqrt μ * t) ^ 2 * ‖x - xStar‖ ≤
      2 * (Real.cosh (Real.sqrt μ * t) - 1) * ‖x₀ - xStar‖) :
    μ / 2 * ‖x - xStar‖ ^ 2 ≤
      2 * μ * Real.tanh (Real.sqrt μ / 2 * t) ^ 2 / Real.sinh (Real.sqrt μ * t) ^ 2 *
        ‖x₀ - xStar‖ ^ 2 := by
  have hs_ne : Real.sinh (Real.sqrt μ * t) ≠ 0 :=
    Real.sinh_ne_zero.2 (mul_ne_zero (Real.sqrt_pos.2 hμ).ne' ht)
  have hs_sq_pos : 0 < Real.sinh (Real.sqrt μ * t) ^ 2 := sq_pos_of_ne_zero hs_ne
  have hcosh_ge : 1 ≤ Real.cosh (Real.sqrt μ * t) := Real.one_le_cosh _
  have hnorm_le : ‖x - xStar‖ ≤
      2 * (Real.cosh (Real.sqrt μ * t) - 1) / Real.sinh (Real.sqrt μ * t) ^ 2 * ‖x₀ - xStar‖ := by
    rw [div_mul_eq_mul_div, le_div_iff₀' hs_sq_pos]
    exact hbound
  have hsq : ‖x - xStar‖ ^ 2 ≤
      (2 * (Real.cosh (Real.sqrt μ * t) - 1) / Real.sinh (Real.sqrt μ * t) ^ 2 *
        ‖x₀ - xStar‖) ^ 2 := by
    nlinarith [norm_nonneg (x - xStar),
      show 0 ≤ 2 * (Real.cosh (Real.sqrt μ * t) - 1) / Real.sinh (Real.sqrt μ * t) ^ 2 *
        ‖x₀ - xStar‖ by positivity]
  have hhalf_arg : Real.sqrt μ * t = 2 * (Real.sqrt μ / 2 * t) := by ring
  have hsinh_dbl : Real.sinh (Real.sqrt μ * t) =
      2 * Real.sinh (Real.sqrt μ / 2 * t) * Real.cosh (Real.sqrt μ / 2 * t) := by
    rw [hhalf_arg, Real.sinh_two_mul]
  have hcosh_dbl : Real.cosh (Real.sqrt μ * t) - 1 =
      2 * Real.sinh (Real.sqrt μ / 2 * t) ^ 2 := by
    have hcs := Real.cosh_sq_sub_sinh_sq (Real.sqrt μ / 2 * t)
    rw [hhalf_arg, Real.cosh_two_mul]; linarith
  have hcosh_half_ne : Real.cosh (Real.sqrt μ / 2 * t) ≠ 0 := (Real.cosh_pos _).ne'
  have hid :
      μ / 2 * (2 * (Real.cosh (Real.sqrt μ * t) - 1) / Real.sinh (Real.sqrt μ * t) ^ 2) ^ 2 =
        2 * μ * Real.tanh (Real.sqrt μ / 2 * t) ^ 2 / Real.sinh (Real.sqrt μ * t) ^ 2 := by
    rw [hcosh_dbl, hsinh_dbl, Real.tanh_eq_sinh_div_cosh]
    field_simp [hs_ne, hcosh_half_ne]
  calc μ / 2 * ‖x - xStar‖ ^ 2
      ≤ μ / 2 * (2 * (Real.cosh (Real.sqrt μ * t) - 1) / Real.sinh (Real.sqrt μ * t) ^ 2 *
          ‖x₀ - xStar‖) ^ 2 := mul_le_mul_of_nonneg_left hsq (by positivity)
    _ = (μ / 2 * (2 * (Real.cosh (Real.sqrt μ * t) - 1) / Real.sinh (Real.sqrt μ * t) ^ 2) ^ 2) *
          ‖x₀ - xStar‖ ^ 2 := by ring
    _ = 2 * μ * Real.tanh (Real.sqrt μ / 2 * t) ^ 2 / Real.sinh (Real.sqrt μ * t) ^ 2 *
          ‖x₀ - xStar‖ ^ 2 := by rw [hid]

/-- Hyperbolic-tanh objective-gap bound in continuous-extension form covering both
`0 < μ_g + μ_h` and `μ_g + μ_h = 0` along any admissible sequence
`A j = itemSinhSqDiv (μ_g + μ_h) (t j)`:
`(f (x k)).toReal - (f xStar).toReal ≤
  (1 + 2 * Real.tanh (Real.sqrt (μ_g + μ_h) / 2 * t k) ^ 2) /
    itemSinhSqDiv (μ_g + μ_h) (t k) * ‖x 0 - xStar‖ ^ 2`. -/
theorem compositeObj_sub_le_tanh_div_of_isItemSchemeStep_seq
    {f : H → EReal} {L_g μ_g μ_h : ℝ} {wdg : H → H → Set H} {t : ℕ → ℝ}
    {x v z : ℕ → H} {xStar : H}
    (hf : TauCeti.IsProper f) (hgc : TauCeti.GeodesicallyConvex (μ_g + μ_h) f)
    (hwdg : IsWeakDiscreteGradient f L_g μ_g μ_h wdg)
    (hmin : IsMinOn f Set.univ xStar) (hμ : 0 ≤ μ_g + μ_h)
    (hA : IsAdmissibleStepSeq L_g μ_g μ_h (fun j ↦ itemSinhSqDiv (μ_g + μ_h) (t j)))
    (hv0 : v 0 = x 0)
    (hsteps : ∀ j : ℕ, IsItemSchemeStep μ_g μ_h wdg
      (itemSinhSqDiv (μ_g + μ_h) (t j)) (itemSinhSqDiv (μ_g + μ_h) (t (j + 1)))
      (x j) (v j) (z j) (x (j + 1)) (v (j + 1)))
    {k : ℕ} (hk : 1 ≤ k) :
    (f (x k)).toReal - (f xStar).toReal ≤
      (1 + 2 * Real.tanh (Real.sqrt (μ_g + μ_h) / 2 * t k) ^ 2) /
        itemSinhSqDiv (μ_g + μ_h) (t k) * ‖x 0 - xStar‖ ^ 2 := by
  set μ : ℝ := μ_g + μ_h
  set A : ℕ → ℝ := fun j ↦ itemSinhSqDiv μ (t j)
  have hxStar_top : f xStar ≠ ⊤ := by
    obtain ⟨w, hw_top⟩ := hf.exists_ne_top
    intro htop
    have hle := hmin (Set.mem_univ w)
    rw [htop] at hle
    exact hw_top (top_le_iff.1 hle)
  have hbreg := bregman_excess_le_div_of_isItemSchemeStep_seq hf.ne_bot hwdg hxStar_top hA hv0
    hsteps hk
  rcases eq_or_lt_of_le hμ with hμ0 | hμ_pos
  · have hμ0' : μ_g + μ_h = 0 := hμ0.symm
    dsimp [A, μ] at hbreg ⊢
    rw [hμ0', itemSinhSqDiv_zero_left] at hbreg ⊢
    simp only [zero_div, zero_mul, sub_zero, Real.sqrt_zero, Real.tanh_zero, ne_eq,
      OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, add_zero] at hbreg ⊢
    simpa [div_eq_mul_inv, mul_comm] using hbreg
  · have htk_ne : t k ≠ 0 := by
      intro htk0
      have hpos := hA.pos_succ (k - 1)
      rw [show k - 1 + 1 = k by omega] at hpos
      dsimp [A] at hpos
      rw [htk0, itemSinhSqDiv_zero_right] at hpos
      exact lt_irrefl 0 hpos
    have hAk_eq : A k = Real.sinh (Real.sqrt μ * t k) ^ 2 / μ := itemSinhSqDiv_of_pos hμ_pos (t k)
    have hAk_pos : 0 < A k := by
      rw [show k = k - 1 + 1 by omega]; exact hA.pos_succ (k - 1)
    set y : ℕ → H := fun j ↦ Real.sinh (Real.sqrt μ * t j) ^ 2 • (x j - xStar)
    have ht0 : t 0 = 0 := by
      have h0 := hA.zero
      dsimp [A] at h0
      rw [itemSinhSqDiv_of_pos hμ_pos, div_eq_zero_iff] at h0
      rcases h0 with hsinh0 | hμ_eq0
      · have harg0 : Real.sqrt μ * t 0 = 0 := Real.sinh_eq_zero.1 (sq_eq_zero_iff.1 hsinh0)
        exact (mul_eq_zero.1 harg0).resolve_left (Real.sqrt_pos.2 hμ_pos).ne'
      · exact absurd hμ_eq0 hμ_pos.ne'
    have hy0 : y 0 = 0 := by dsimp [y]; rw [ht0, mul_zero, Real.sinh_zero, sq, zero_mul, zero_smul]
    have hy_step : ∀ j : ℕ, y (j + 1) - y j =
        (Real.sinh (Real.sqrt μ * t (j + 1)) ^ 2 - Real.sinh (Real.sqrt μ * t j) ^ 2) •
          (v (j + 1) - xStar) := by
      intro j
      have hsmul := (hsteps j).smul_v_sub_x_eq
      rw [itemSinhSqDiv_of_pos hμ_pos, itemSinhSqDiv_of_pos hμ_pos] at hsmul
      have hmul : (Real.sinh (Real.sqrt μ * t (j + 1)) ^ 2 - Real.sinh (Real.sqrt μ * t j) ^ 2) •
            (v (j + 1) - x (j + 1)) =
          Real.sinh (Real.sqrt μ * t j) ^ 2 • (x (j + 1) - x j) := by
        have h1 : ((Real.sinh (Real.sqrt μ * t (j + 1)) ^ 2 / μ -
              Real.sinh (Real.sqrt μ * t j) ^ 2 / μ) • (v (j + 1) - x (j + 1))) =
            μ⁻¹ • ((Real.sinh (Real.sqrt μ * t (j + 1)) ^ 2 -
              Real.sinh (Real.sqrt μ * t j) ^ 2) • (v (j + 1) - x (j + 1))) := by
          rw [← sub_div, div_eq_mul_inv, mul_comm _ μ⁻¹, ← smul_smul]
        have h2 : (Real.sinh (Real.sqrt μ * t j) ^ 2 / μ) • (x (j + 1) - x j) =
            μ⁻¹ • (Real.sinh (Real.sqrt μ * t j) ^ 2 • (x (j + 1) - x j)) := by
          rw [div_eq_mul_inv, mul_comm _ μ⁻¹, ← smul_smul]
        rw [h1, h2] at hsmul
        exact smul_right_injective H (inv_ne_zero hμ_pos.ne') hsmul
      dsimp [y]
      calc Real.sinh (Real.sqrt μ * t (j + 1)) ^ 2 • (x (j + 1) - xStar) -
            Real.sinh (Real.sqrt μ * t j) ^ 2 • (x j - xStar)
          = (Real.sinh (Real.sqrt μ * t (j + 1)) ^ 2 - Real.sinh (Real.sqrt μ * t j) ^ 2) •
              (x (j + 1) - xStar) +
            Real.sinh (Real.sqrt μ * t j) ^ 2 • (x (j + 1) - x j) := by module
        _ = (Real.sinh (Real.sqrt μ * t (j + 1)) ^ 2 - Real.sinh (Real.sqrt μ * t j) ^ 2) •
              (x (j + 1) - xStar) +
            (Real.sinh (Real.sqrt μ * t (j + 1)) ^ 2 - Real.sinh (Real.sqrt μ * t j) ^ 2) •
              (v (j + 1) - x (j + 1)) := by rw [hmul]
        _ = (Real.sinh (Real.sqrt μ * t (j + 1)) ^ 2 - Real.sinh (Real.sqrt μ * t j) ^ 2) •
              (v (j + 1) - xStar) := by module
    have hy_norm : ∀ j : ℕ, ‖y (j + 1) - y j‖ ≤
        2 * (Real.cosh (Real.sqrt μ * t (j + 1)) - Real.cosh (Real.sqrt μ * t j)) *
          ‖x 0 - xStar‖ := by
      intro j
      have hAj_lt : A j < A (j + 1) := hA.strictMono (Nat.lt_succ_self j)
      dsimp [A] at hAj_lt
      rw [itemSinhSqDiv_of_pos hμ_pos, itemSinhSqDiv_of_pos hμ_pos] at hAj_lt
      have hs_diff : 0 ≤ Real.sinh (Real.sqrt μ * t (j + 1)) ^ 2 -
          Real.sinh (Real.sqrt μ * t j) ^ 2 := by
        have h1 := mul_lt_mul_of_pos_left hAj_lt hμ_pos
        have h2 : μ * (Real.sinh (Real.sqrt μ * t j) ^ 2 / μ) =
            Real.sinh (Real.sqrt μ * t j) ^ 2 := by field_simp [hμ_pos.ne']
        have h3 : μ * (Real.sinh (Real.sqrt μ * t (j + 1)) ^ 2 / μ) =
            Real.sinh (Real.sqrt μ * t (j + 1)) ^ 2 := by field_simp [hμ_pos.ne']
        linarith
      have hv_bound := norm_v_sub_sq_le_cosh_sq_of_isItemSchemeStep_seq hf hgc hwdg hmin hA hv0
        hsteps (j + 1)
      have hc_pos : 0 < Real.cosh (Real.sqrt μ * t (j + 1)) := Real.cosh_pos _
      have hv_norm : ‖v (j + 1) - xStar‖ ≤
          ‖x 0 - xStar‖ / Real.cosh (Real.sqrt μ * t (j + 1)) := by
        have hsq : ‖v (j + 1) - xStar‖ ^ 2 ≤
            (‖x 0 - xStar‖ / Real.cosh (Real.sqrt μ * t (j + 1))) ^ 2 := by
          rw [div_pow]; exact hv_bound
        nlinarith [norm_nonneg (v (j + 1) - xStar),
          show 0 ≤ ‖x 0 - xStar‖ / Real.cosh (Real.sqrt μ * t (j + 1)) by positivity]
      have hcosh_ineq :
          (Real.sinh (Real.sqrt μ * t (j + 1)) ^ 2 - Real.sinh (Real.sqrt μ * t j) ^ 2) /
              Real.cosh (Real.sqrt μ * t (j + 1)) ≤
            2 * (Real.cosh (Real.sqrt μ * t (j + 1)) - Real.cosh (Real.sqrt μ * t j)) := by
        rw [div_le_iff₀ hc_pos]
        have hs1 := Real.cosh_sq_sub_sinh_sq (Real.sqrt μ * t (j + 1))
        have hs2 := Real.cosh_sq_sub_sinh_sq (Real.sqrt μ * t j)
        have hsq := sq_nonneg (Real.cosh (Real.sqrt μ * t (j + 1)) - Real.cosh (Real.sqrt μ * t j))
        linarith
      rw [hy_step j, norm_smul, Real.norm_of_nonneg hs_diff]
      calc (Real.sinh (Real.sqrt μ * t (j + 1)) ^ 2 - Real.sinh (Real.sqrt μ * t j) ^ 2) *
            ‖v (j + 1) - xStar‖
          ≤ (Real.sinh (Real.sqrt μ * t (j + 1)) ^ 2 - Real.sinh (Real.sqrt μ * t j) ^ 2) *
              (‖x 0 - xStar‖ / Real.cosh (Real.sqrt μ * t (j + 1))) :=
            mul_le_mul_of_nonneg_left hv_norm hs_diff
        _ = ((Real.sinh (Real.sqrt μ * t (j + 1)) ^ 2 - Real.sinh (Real.sqrt μ * t j) ^ 2) /
              Real.cosh (Real.sqrt μ * t (j + 1))) * ‖x 0 - xStar‖ := by ring
        _ ≤ 2 * (Real.cosh (Real.sqrt μ * t (j + 1)) - Real.cosh (Real.sqrt μ * t j)) *
              ‖x 0 - xStar‖ := mul_le_mul_of_nonneg_right hcosh_ineq (norm_nonneg _)
    have hyk_bound : ‖y k‖ ≤ 2 * (Real.cosh (Real.sqrt μ * t k) - 1) * ‖x 0 - xStar‖ := by
      have htel : y k = ∑ j ∈ Finset.range k, (y (j + 1) - y j) := by
        rw [Finset.sum_range_sub y k, hy0, sub_zero]
      have hctel : ∑ j ∈ Finset.range k,
          2 * (Real.cosh (Real.sqrt μ * t (j + 1)) - Real.cosh (Real.sqrt μ * t j)) *
            ‖x 0 - xStar‖ =
          2 * (Real.cosh (Real.sqrt μ * t k) - 1) * ‖x 0 - xStar‖ := by
        have h1 : ∑ j ∈ Finset.range k,
            2 * (Real.cosh (Real.sqrt μ * t (j + 1)) - Real.cosh (Real.sqrt μ * t j)) *
              ‖x 0 - xStar‖ =
            2 * (∑ j ∈ Finset.range k,
              (Real.cosh (Real.sqrt μ * t (j + 1)) - Real.cosh (Real.sqrt μ * t j))) *
              ‖x 0 - xStar‖ := by
          rw [Finset.mul_sum, Finset.sum_mul]
        rw [h1, Finset.sum_range_sub (fun j ↦ Real.cosh (Real.sqrt μ * t j)) k, ht0, mul_zero,
          Real.cosh_zero]
      rw [htel]
      exact (norm_sum_le _ _).trans ((Finset.sum_le_sum fun j _ ↦ hy_norm j).trans_eq hctel)
    have hyk_norm : ‖y k‖ = Real.sinh (Real.sqrt μ * t k) ^ 2 * ‖x k - xStar‖ := by
      dsimp [y]; rw [norm_smul, Real.norm_of_nonneg (sq_nonneg _)]
    rw [hyk_norm] at hyk_bound
    have hquad := norm_sub_le_two_cosh_sub_one_div_sinh_sq hμ_pos htk_ne hyk_bound
    have hdiv_eq : 2 * μ * Real.tanh (Real.sqrt μ / 2 * t k) ^ 2 /
        Real.sinh (Real.sqrt μ * t k) ^ 2 =
        (2 * Real.tanh (Real.sqrt μ / 2 * t k) ^ 2) / A k := by
      rw [hAk_eq]; field_simp [hμ_pos.ne']
    rw [hdiv_eq] at hquad
    calc (f (x k)).toReal - (f xStar).toReal
        = ((f (x k)).toReal - (f xStar).toReal - μ / 2 * ‖x k - xStar‖ ^ 2) +
            μ / 2 * ‖x k - xStar‖ ^ 2 := by ring
      _ ≤ ‖x 0 - xStar‖ ^ 2 / A k +
            (2 * Real.tanh (Real.sqrt μ / 2 * t k) ^ 2) / A k * ‖x 0 - xStar‖ ^ 2 := by linarith
      _ = (1 + 2 * Real.tanh (Real.sqrt μ / 2 * t k) ^ 2) / A k * ‖x 0 - xStar‖ ^ 2 := by ring

/-- Positive-`μ` hyperbolic objective-gap bound along an implicit ITEM step sequence:
`(f (x k)).toReal - (f xStar).toReal ≤
  (1 + 2 * Real.tanh (Real.sqrt (μ_g + μ_h) / 2 * t k) ^ 2) *
    ((μ_g + μ_h) / Real.sinh (Real.sqrt (μ_g + μ_h) * t k) ^ 2) * ‖x 0 - xStar‖ ^ 2`. -/
theorem compositeObj_sub_le_tanh_mul_div_sinh_sq_of_isItemSchemeStep_seq
    {f : H → EReal} {L_g μ_g μ_h : ℝ} {wdg : H → H → Set H} {t : ℕ → ℝ}
    {x v z : ℕ → H} {xStar : H}
    (hf : TauCeti.IsProper f) (hgc : TauCeti.GeodesicallyConvex (μ_g + μ_h) f)
    (hwdg : IsWeakDiscreteGradient f L_g μ_g μ_h wdg)
    (hmin : IsMinOn f Set.univ xStar) (hμ : 0 < μ_g + μ_h)
    (hA : IsAdmissibleStepSeq L_g μ_g μ_h (fun j ↦ itemSinhSqDiv (μ_g + μ_h) (t j)))
    (hv0 : v 0 = x 0)
    (hsteps : ∀ j : ℕ, IsItemSchemeStep μ_g μ_h wdg
      (itemSinhSqDiv (μ_g + μ_h) (t j)) (itemSinhSqDiv (μ_g + μ_h) (t (j + 1)))
      (x j) (v j) (z j) (x (j + 1)) (v (j + 1)))
    {k : ℕ} (hk : 1 ≤ k) :
    (f (x k)).toReal - (f xStar).toReal ≤
      (1 + 2 * Real.tanh (Real.sqrt (μ_g + μ_h) / 2 * t k) ^ 2) *
        ((μ_g + μ_h) / Real.sinh (Real.sqrt (μ_g + μ_h) * t k) ^ 2) * ‖x 0 - xStar‖ ^ 2 := by
  have h1 := compositeObj_sub_le_tanh_div_of_isItemSchemeStep_seq hf hgc hwdg hmin hμ.le hA hv0
    hsteps hk
  rw [itemSinhSqDiv_of_pos hμ (t k), div_div_eq_mul_div] at h1
  convert h1 using 2
  ring

/-- Simplified `3 / A_k` objective-gap bound along an implicit ITEM step sequence when
`0 < μ_g + μ_h`:
`(f (x k)).toReal - (f xStar).toReal ≤ 3 / itemSinhSqDiv (μ_g + μ_h) (t k) * ‖x 0 - xStar‖ ^ 2`. -/
theorem compositeObj_sub_le_three_div_of_isItemSchemeStep_seq
    {f : H → EReal} {L_g μ_g μ_h : ℝ} {wdg : H → H → Set H} {t : ℕ → ℝ}
    {x v z : ℕ → H} {xStar : H}
    (hf : TauCeti.IsProper f) (hgc : TauCeti.GeodesicallyConvex (μ_g + μ_h) f)
    (hwdg : IsWeakDiscreteGradient f L_g μ_g μ_h wdg)
    (hmin : IsMinOn f Set.univ xStar) (hμ : 0 < μ_g + μ_h)
    (hA : IsAdmissibleStepSeq L_g μ_g μ_h (fun j ↦ itemSinhSqDiv (μ_g + μ_h) (t j)))
    (hv0 : v 0 = x 0)
    (hsteps : ∀ j : ℕ, IsItemSchemeStep μ_g μ_h wdg
      (itemSinhSqDiv (μ_g + μ_h) (t j)) (itemSinhSqDiv (μ_g + μ_h) (t (j + 1)))
      (x j) (v j) (z j) (x (j + 1)) (v (j + 1)))
    {k : ℕ} (hk : 1 ≤ k) :
    (f (x k)).toReal - (f xStar).toReal ≤
      3 / itemSinhSqDiv (μ_g + μ_h) (t k) * ‖x 0 - xStar‖ ^ 2 := by
  have h1 := compositeObj_sub_le_tanh_div_of_isItemSchemeStep_seq hf hgc hwdg hmin hμ.le hA hv0
    hsteps hk
  have hAk_pos : 0 < itemSinhSqDiv (μ_g + μ_h) (t k) := by
    rw [show k = k - 1 + 1 by omega]; exact hA.pos_succ (k - 1)
  have htanh := tanh_half_mul_sq_le_one (Real.sqrt (μ_g + μ_h) / 2 * t k)
  exact h1.trans (mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right (by linarith) hAk_pos.le) (sq_nonneg _))

/-- Simplified `1 / A_k` objective-gap bound along an implicit ITEM step sequence when
`μ_g + μ_h = 0`:
`(f (x k)).toReal - (f xStar).toReal ≤ 1 / itemSinhSqDiv 0 (t k) * ‖x 0 - xStar‖ ^ 2`. -/
theorem compositeObj_sub_le_one_div_of_isItemSchemeStep_seq_zero
    {f : H → EReal} {L_g μ_g μ_h : ℝ} {wdg : H → H → Set H} {t : ℕ → ℝ}
    {x v z : ℕ → H} {xStar : H}
    (hf : TauCeti.IsProper f)
    (hwdg : IsWeakDiscreteGradient f L_g μ_g μ_h wdg)
    (hmin : IsMinOn f Set.univ xStar) (hμ : μ_g + μ_h = 0)
    (hA : IsAdmissibleStepSeq L_g μ_g μ_h (fun j ↦ itemSinhSqDiv 0 (t j)))
    (hv0 : v 0 = x 0)
    (hsteps : ∀ j : ℕ, IsItemSchemeStep μ_g μ_h wdg
      (itemSinhSqDiv 0 (t j)) (itemSinhSqDiv 0 (t (j + 1)))
      (x j) (v j) (z j) (x (j + 1)) (v (j + 1)))
    {k : ℕ} (hk : 1 ≤ k) :
    (f (x k)).toReal - (f xStar).toReal ≤
      1 / itemSinhSqDiv 0 (t k) * ‖x 0 - xStar‖ ^ 2 := by
  have hxStar_top : f xStar ≠ ⊤ := by
    obtain ⟨w, hw_top⟩ := hf.exists_ne_top
    intro htop
    have hle := hmin (Set.mem_univ w)
    rw [htop] at hle
    exact hw_top (top_le_iff.1 hle)
  have hbreg := bregman_excess_le_div_of_isItemSchemeStep_seq hf.ne_bot hwdg hxStar_top hA hv0
    hsteps hk
  rw [hμ] at hbreg
  simp only [zero_div, zero_mul, sub_zero, one_div] at hbreg ⊢
  simpa [div_eq_mul_inv, mul_comm] using hbreg

section ExplicitFistaRates

variable [CompleteSpace H]

private lemma three_div_sr2WeightSeq_le_sub {L_g μ_g μ_h : ℝ} (hμL : μ_g < L_g)
    (hμ : 0 ≤ μ_g + μ_h) {k : ℕ} (hk : 1 ≤ k) :
    3 / sr2WeightSeq L_g μ_g μ_h k ≤ 6 * (L_g - μ_g) / (k : ℝ) ^ 2 := by
  have hLbar : 0 < L_g - μ_g := sub_pos.2 hμL
  have hk_pos : (0 : ℝ) < (k : ℝ) ^ 2 := sq_pos_of_pos (Nat.cast_pos.2 (by omega))
  have hAk_pos : 0 < sr2WeightSeq L_g μ_g μ_h k := by
    rw [show k = k - 1 + 1 by omega]; exact sr2WeightSeq_pos_succ hμL hμ (k - 1)
  have hquad := quad_growth_sub_le_sr2WeightSeq hμL hμ k
  rw [div_le_div_iff₀ hAk_pos hk_pos]
  have hmul : (k : ℝ) ^ 2 ≤ 2 * (L_g - μ_g) * sr2WeightSeq L_g μ_g μ_h k := by
    rw [div_le_iff₀ (by positivity)] at hquad; linarith
  linarith

private lemma one_div_sr2WeightSeq_le_sub {L_g μ_g μ_h : ℝ} (hμL : μ_g < L_g)
    (hμ : 0 ≤ μ_g + μ_h) {k : ℕ} (hk : 1 ≤ k) :
    1 / sr2WeightSeq L_g μ_g μ_h k ≤ 2 * (L_g - μ_g) / (k : ℝ) ^ 2 := by
  have hLbar : 0 < L_g - μ_g := sub_pos.2 hμL
  have hk_pos : (0 : ℝ) < (k : ℝ) ^ 2 := sq_pos_of_pos (Nat.cast_pos.2 (by omega))
  have hAk_pos : 0 < sr2WeightSeq L_g μ_g μ_h k := by
    rw [show k = k - 1 + 1 by omega]; exact sr2WeightSeq_pos_succ hμL hμ (k - 1)
  have hquad := quad_growth_sub_le_sr2WeightSeq hμL hμ k
  rw [div_le_div_iff₀ hAk_pos hk_pos]
  have hmul : (k : ℝ) ^ 2 ≤ 2 * (L_g - μ_g) * sr2WeightSeq L_g μ_g μ_h k := by
    rw [div_le_iff₀ (by positivity)] at hquad; linarith
  linarith

private lemma compositeObj_sr2FistaX_sub_le_three_div
    {g : H → ℝ} {h : H → EReal} {L_g μ_g μ_h : ℝ} {xStar : H}
    (hg_diff : Differentiable ℝ g) (hg_conv : StrongConvexOn Set.univ μ_g g)
    (hL : 0 < L_g) (hμL : μ_g < L_g) (hg_lip : ∀ x y : H, ‖∇ g x - ∇ g y‖ ≤ L_g * ‖x - y‖)
    (hh : TauCeti.IsProper h) (hlsc : LowerSemicontinuous h)
    (hgc : TauCeti.GeodesicallyConvex μ_h h) (hμ : 0 < μ_g + μ_h)
    (hmin : IsMinOn (TauCeti.erealCompositeObj g h) Set.univ xStar)
    (x₀ : H) {k : ℕ} (hk : 1 ≤ k) :
    TauCeti.compositeObj g h (sr2FistaX g h L_g μ_g μ_h x₀ k) -
        TauCeti.compositeObj g h xStar ≤
      (3 / sr2WeightSeq L_g μ_g μ_h k) * ‖x₀ - xStar‖ ^ 2 := by
  set A := sr2WeightSeq L_g μ_g μ_h
  set μ := μ_g + μ_h
  set x := sr2FistaX g h L_g μ_g μ_h x₀
  set v := sr2FistaV g h L_g μ_g μ_h x₀
  have hAk_pos : 0 < A k := by
    rw [show k = k - 1 + 1 by omega]; exact sr2WeightSeq_pos_succ hμL hμ.le (k - 1)
  have hbreg := bregman_excess_sr2FistaX_le hg_diff hg_conv hL hμL hg_lip hh hlsc hgc hμ.le hmin
    x₀ hk
  have hstep_norm : ∀ j : ℕ,
      ‖A (j + 1) • (x (j + 1) - xStar) - A j • (x j - xStar)‖ ≤
        (A (j + 1) - A j) * (‖x₀ - xStar‖ / Real.sqrt (1 + μ * A (j + 1))) := by
    intro j
    have hst := (isItemSchemeStep_sr2Fista (g := g) hL hμL hμ.le hh hlsc hgc x₀ j).1.smul_v_sub_x_eq
    have hvec : A (j + 1) • (x (j + 1) - xStar) - A j • (x j - xStar) =
        (A (j + 1) - A j) • (v (j + 1) - xStar) := by
      calc A (j + 1) • (x (j + 1) - xStar) - A j • (x j - xStar)
          = (A (j + 1) - A j) • (x (j + 1) - xStar) + A j • (x (j + 1) - x j) := by module
        _ = (A (j + 1) - A j) • (x (j + 1) - xStar) +
              (A (j + 1) - A j) • (v (j + 1) - x (j + 1)) := by rw [hst]
        _ = (A (j + 1) - A j) • (v (j + 1) - xStar) := by module
    have hsd : 0 ≤ A (j + 1) - A j :=
      sub_nonneg.2 (sr2WeightSeq_strictMono hμL hμ.le (Nat.lt_succ_self j)).le
    have hvj := norm_sr2FistaV_sub_sq_le hg_diff hg_conv hL hμL hg_lip hh hlsc hgc hμ.le hmin
      x₀ (j + 1)
    have hden : 0 < 1 + μ * A (j + 1) := by
      linarith [mul_pos hμ (sr2WeightSeq_pos_succ hμL hμ.le j)]
    have hvn : ‖v (j + 1) - xStar‖ ≤ ‖x₀ - xStar‖ / Real.sqrt (1 + μ * A (j + 1)) := by
      have hsq : ‖v (j + 1) - xStar‖ ^ 2 ≤
          (‖x₀ - xStar‖ / Real.sqrt (1 + μ * A (j + 1))) ^ 2 := by
        rw [div_pow, Real.sq_sqrt hden.le]; exact hvj
      nlinarith [norm_nonneg (v (j + 1) - xStar),
        show 0 ≤ ‖x₀ - xStar‖ / Real.sqrt (1 + μ * A (j + 1)) by positivity]
    rw [hvec, norm_smul, Real.norm_of_nonneg hsd]
    exact mul_le_mul_of_nonneg_left hvn hsd
  have hstep_cosh : ∀ j : ℕ,
      (A (j + 1) - A j) / Real.sqrt (1 + μ * A (j + 1)) ≤
        (2 / μ) * (Real.sqrt (1 + μ * A (j + 1)) - Real.sqrt (1 + μ * A j)) := by
    intro j
    have hAj_nonneg : 0 ≤ A j := sr2WeightSeq_nonneg hμL hμ.le j
    have hAj1_nonneg : 0 ≤ A (j + 1) := sr2WeightSeq_nonneg hμL hμ.le (j + 1)
    set c₀ := Real.sqrt (1 + μ * A j)
    set c₁ := Real.sqrt (1 + μ * A (j + 1))
    have hc₀_pos : 0 < c₀ := Real.sqrt_pos.2 (by positivity)
    have hc₁_pos : 0 < c₁ := Real.sqrt_pos.2 (by positivity)
    have hc₀_sq : c₀ ^ 2 = 1 + μ * A j := Real.sq_sqrt (by positivity)
    have hc₁_sq : c₁ ^ 2 = 1 + μ * A (j + 1) := Real.sq_sqrt (by positivity)
    have hdiff_c : c₁ ^ 2 - c₀ ^ 2 = μ * (A (j + 1) - A j) := by linarith
    have hc_le : c₀ ≤ c₁ := Real.sqrt_le_sqrt (by
      nlinarith [(sr2WeightSeq_strictMono hμL hμ.le (Nat.lt_succ_self j)).le])
    rw [div_le_iff₀ hc₁_pos]
    have hsq_c : 0 ≤ (c₁ - c₀) ^ 2 := sq_nonneg _
    have hmul_c : (A (j + 1) - A j) * μ ≤ (2 / μ) * (c₁ - c₀) * c₁ * μ := by
      have h1 : (2 / μ) * (c₁ - c₀) * c₁ * μ = 2 * (c₁ - c₀) * c₁ := by
        field_simp [hμ.ne']
      rw [h1]; nlinarith
    exact le_of_mul_le_mul_right hmul_c hμ
  have htel_sum : ‖A k • (x k - xStar)‖ ≤
      (2 / μ) * (Real.sqrt (1 + μ * A k) - 1) * ‖x₀ - xStar‖ := by
    have hA0 : A 0 = 0 := sr2WeightSeq_zero L_g μ_g μ_h
    have htel : A k • (x k - xStar) =
        ∑ j ∈ Finset.range k, (A (j + 1) • (x (j + 1) - xStar) - A j • (x j - xStar)) := by
      rw [Finset.sum_range_sub (fun j ↦ A j • (x j - xStar)) k, hA0, zero_smul, sub_zero]
    have hctel : ∑ j ∈ Finset.range k,
        (2 / μ) * (Real.sqrt (1 + μ * A (j + 1)) - Real.sqrt (1 + μ * A j)) *
          ‖x₀ - xStar‖ =
        (2 / μ) * (Real.sqrt (1 + μ * A k) - 1) * ‖x₀ - xStar‖ := by
      have h1 : ∑ j ∈ Finset.range k,
          (2 / μ) * (Real.sqrt (1 + μ * A (j + 1)) - Real.sqrt (1 + μ * A j)) *
            ‖x₀ - xStar‖ =
          (2 / μ) * (∑ j ∈ Finset.range k,
            (Real.sqrt (1 + μ * A (j + 1)) - Real.sqrt (1 + μ * A j))) * ‖x₀ - xStar‖ := by
        rw [Finset.mul_sum, Finset.sum_mul]
      rw [h1, Finset.sum_range_sub (fun j ↦ Real.sqrt (1 + μ * A j)) k, hA0,
        mul_zero, add_zero, Real.sqrt_one]
    rw [htel]
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun j _ ↦ ?_).trans_eq hctel)
    calc ‖A (j + 1) • (x (j + 1) - xStar) - A j • (x j - xStar)‖
        ≤ (A (j + 1) - A j) * (‖x₀ - xStar‖ / Real.sqrt (1 + μ * A (j + 1))) := hstep_norm j
      _ = ((A (j + 1) - A j) / Real.sqrt (1 + μ * A (j + 1))) * ‖x₀ - xStar‖ := by ring
      _ ≤ (2 / μ) * (Real.sqrt (1 + μ * A (j + 1)) - Real.sqrt (1 + μ * A j)) *
            ‖x₀ - xStar‖ := mul_le_mul_of_nonneg_right (hstep_cosh j) (norm_nonneg _)
  rw [norm_smul, Real.norm_of_nonneg hAk_pos.le] at htel_sum
  have hxk_le : ‖x k - xStar‖ ≤
      (2 / μ) * (Real.sqrt (1 + μ * A k) - 1) / A k * ‖x₀ - xStar‖ := by
    rw [div_mul_eq_mul_div, le_div_iff₀' hAk_pos]; exact htel_sum
  have hsq : ‖x k - xStar‖ ^ 2 ≤
      ((2 / μ) * (Real.sqrt (1 + μ * A k) - 1) / A k * ‖x₀ - xStar‖) ^ 2 := by
    nlinarith [norm_nonneg (x k - xStar),
      show 0 ≤ (2 / μ) * (Real.sqrt (1 + μ * A k) - 1) / A k * ‖x₀ - xStar‖ by
        have h1 : 1 ≤ Real.sqrt (1 + μ * A k) :=
          Real.one_le_sqrt.2 (by linarith [mul_pos hμ hAk_pos])
        positivity]
  have hnum_le : (Real.sqrt (1 + μ * A k) - 1) ^ 2 ≤ μ * A k := by
    have h1 : 1 ≤ Real.sqrt (1 + μ * A k) :=
      Real.one_le_sqrt.2 (by linarith [mul_pos hμ hAk_pos])
    have hsq_c : Real.sqrt (1 + μ * A k) ^ 2 = 1 + μ * A k := Real.sq_sqrt (by positivity)
    nlinarith
  have hquad_x : μ / 2 * ‖x k - xStar‖ ^ 2 ≤ (2 / A k) * ‖x₀ - xStar‖ ^ 2 := by
    calc μ / 2 * ‖x k - xStar‖ ^ 2
        ≤ μ / 2 * (((2 / μ) * (Real.sqrt (1 + μ * A k) - 1) / A k *
            ‖x₀ - xStar‖) ^ 2) := mul_le_mul_of_nonneg_left hsq (by positivity)
      _ = (2 * (Real.sqrt (1 + μ * A k) - 1) ^ 2 / (μ * A k ^ 2)) * ‖x₀ - xStar‖ ^ 2 := by
          field_simp [hμ.ne', hAk_pos.ne']
      _ ≤ (2 * (μ * A k) / (μ * A k ^ 2)) * ‖x₀ - xStar‖ ^ 2 :=
          mul_le_mul_of_nonneg_right
            (div_le_div_of_nonneg_right (by linarith) (by positivity)) (sq_nonneg _)
      _ = (2 / A k) * ‖x₀ - xStar‖ ^ 2 := by
          congr 1; field_simp [hμ.ne', hAk_pos.ne']
  dsimp [x, μ, A] at hbreg hquad_x ⊢
  calc TauCeti.compositeObj g h (sr2FistaX g h L_g μ_g μ_h x₀ k) -
          TauCeti.compositeObj g h xStar
      = (TauCeti.compositeObj g h (sr2FistaX g h L_g μ_g μ_h x₀ k) -
          TauCeti.compositeObj g h xStar -
          (μ_g + μ_h) / 2 * ‖sr2FistaX g h L_g μ_g μ_h x₀ k - xStar‖ ^ 2) +
        (μ_g + μ_h) / 2 * ‖sr2FistaX g h L_g μ_g μ_h x₀ k - xStar‖ ^ 2 := by ring
    _ ≤ ‖x₀ - xStar‖ ^ 2 / sr2WeightSeq L_g μ_g μ_h k +
          (2 / sr2WeightSeq L_g μ_g μ_h k) * ‖x₀ - xStar‖ ^ 2 := add_le_add hbreg hquad_x
    _ = (3 / sr2WeightSeq L_g μ_g μ_h k) * ‖x₀ - xStar‖ ^ 2 := by ring

/-- Sharp convergence rate of SR2 Strongly Convex FISTA across all `μ_g < L_g` with
`0 ≤ μ_g + μ_h` (including `μ_g < 0`):
- when `0 < μ_g + μ_h`:
  `min ((L_g - μ_g) / 2 * r ^ (-(k - 1)), 6 * (L_g - μ_g) / k ^ 2) * ‖x₀ - xStar‖ ^ 2`;
- when `μ_g + μ_h = 0`: `2 * (L_g - μ_g) / k ^ 2 * ‖x₀ - xStar‖ ^ 2`. -/
theorem compositeObj_sr2FistaX_sub_le_general
    {g : H → ℝ} {h : H → EReal} {L_g μ_g μ_h : ℝ} {xStar : H}
    (hg_diff : Differentiable ℝ g) (hg_conv : StrongConvexOn Set.univ μ_g g)
    (hL : 0 < L_g) (hμL : μ_g < L_g) (hg_lip : ∀ x y : H, ‖∇ g x - ∇ g y‖ ≤ L_g * ‖x - y‖)
    (hh : TauCeti.IsProper h) (hlsc : LowerSemicontinuous h)
    (hgc : TauCeti.GeodesicallyConvex μ_h h) (hμ : 0 ≤ μ_g + μ_h)
    (hmin : IsMinOn (TauCeti.erealCompositeObj g h) Set.univ xStar)
    (x₀ : H) {k : ℕ} (hk : 1 ≤ k) :
    TauCeti.compositeObj g h (sr2FistaX g h L_g μ_g μ_h x₀ k) -
        TauCeti.compositeObj g h xStar ≤
      (if 0 < μ_g + μ_h then
        min (((L_g - μ_g) / 2) * (sr2GrowthFactor L_g μ_g μ_h ^ (k - 1))⁻¹)
          (6 * (L_g - μ_g) / (k : ℝ) ^ 2) * ‖x₀ - xStar‖ ^ 2
      else
        2 * (L_g - μ_g) / (k : ℝ) ^ 2 * ‖x₀ - xStar‖ ^ 2) := by
  set A := sr2WeightSeq L_g μ_g μ_h
  set μ := μ_g + μ_h
  split_ifs with hμ_pos
  · rw [min_mul_of_nonneg _ _ (sq_nonneg _)]
    refine le_min
      (compositeObj_sr2FistaX_sub_le_exp_rate hg_diff hg_conv hL hμL hg_lip hh hlsc hgc hμ_pos
        hmin x₀ hk) ?_
    exact (compositeObj_sr2FistaX_sub_le_three_div hg_diff hg_conv hL hμL hg_lip hh hlsc hgc
      hμ_pos hmin x₀ hk).trans
      (mul_le_mul_of_nonneg_right (three_div_sr2WeightSeq_le_sub hμL hμ hk) (sq_nonneg _))
  · have hμ0 : μ = 0 := le_antisymm (not_lt.1 hμ_pos) hμ
    have hbreg := bregman_excess_sr2FistaX_le hg_diff hg_conv hL hμL hg_lip hh hlsc hgc hμ hmin
      x₀ hk
    rw [show μ_g + μ_h = μ from rfl, hμ0] at hbreg
    simp only [zero_div, zero_mul, sub_zero] at hbreg
    have h1 : ‖x₀ - xStar‖ ^ 2 / A k = (1 / A k) * ‖x₀ - xStar‖ ^ 2 := by ring
    rw [h1] at hbreg
    exact hbreg.trans
      (mul_le_mul_of_nonneg_right (one_div_sr2WeightSeq_le_sub hμL hμ hk) (sq_nonneg _))

/-- Convergence rate of SR2 Strongly Convex FISTA with `L_g` sublinear constants when
`0 ≤ μ_g < L_g` and `0 ≤ μ_g + μ_h`:
- when `0 < μ_g + μ_h`:
  `min ((L_g - μ_g) / 2 * r ^ (-(k - 1)), 6 * L_g / k ^ 2) * ‖x₀ - xStar‖ ^ 2`;
- when `μ_g + μ_h = 0`: `2 * L_g / k ^ 2 * ‖x₀ - xStar‖ ^ 2`. -/
theorem compositeObj_sr2FistaX_sub_le_of_nonneg
    {g : H → ℝ} {h : H → EReal} {L_g μ_g μ_h : ℝ} {xStar : H}
    (hg_diff : Differentiable ℝ g) (hg_conv : StrongConvexOn Set.univ μ_g g)
    (hL : 0 < L_g) (hμg : 0 ≤ μ_g) (hμL : μ_g < L_g)
    (hg_lip : ∀ x y : H, ‖∇ g x - ∇ g y‖ ≤ L_g * ‖x - y‖)
    (hh : TauCeti.IsProper h) (hlsc : LowerSemicontinuous h)
    (hgc : TauCeti.GeodesicallyConvex μ_h h) (hμ : 0 ≤ μ_g + μ_h)
    (hmin : IsMinOn (TauCeti.erealCompositeObj g h) Set.univ xStar)
    (x₀ : H) {k : ℕ} (hk : 1 ≤ k) :
    TauCeti.compositeObj g h (sr2FistaX g h L_g μ_g μ_h x₀ k) -
        TauCeti.compositeObj g h xStar ≤
      (if 0 < μ_g + μ_h then
        min (((L_g - μ_g) / 2) * (sr2GrowthFactor L_g μ_g μ_h ^ (k - 1))⁻¹)
          (6 * L_g / (k : ℝ) ^ 2) * ‖x₀ - xStar‖ ^ 2
      else
        2 * L_g / (k : ℝ) ^ 2 * ‖x₀ - xStar‖ ^ 2) := by
  have hgen := compositeObj_sr2FistaX_sub_le_general hg_diff hg_conv hL hμL hg_lip hh hlsc hgc hμ
    hmin x₀ hk
  have hk_pos : (0 : ℝ) < (k : ℝ) ^ 2 := sq_pos_of_pos (Nat.cast_pos.2 (by omega))
  split_ifs at hgen ⊢ with hμ_pos
  · refine hgen.trans (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))
    exact min_le_min le_rfl (div_le_div_of_nonneg_right (by linarith) hk_pos.le)
  · refine hgen.trans (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))
    exact div_le_div_of_nonneg_right (by linarith) hk_pos.le

/-- Standard composite strongly convex specialization (`0 < μ_g < L_g`, `μ_h = 0`) combining the
accelerated convergence rate with the strict `√2` geometric rate improvement
`1 + Real.sqrt (2 * (μ_g / L_g)) + μ_g / L_g < sr2GrowthFactor L_g μ_g 0`. -/
theorem compositeObj_sr2FistaX_sub_le_strongly_convex_case
    {g : H → ℝ} {h : H → EReal} {L_g μ_g : ℝ} {xStar : H}
    (hg_diff : Differentiable ℝ g) (hg_conv : StrongConvexOn Set.univ μ_g g)
    (hμg : 0 < μ_g) (hμL : μ_g < L_g)
    (hg_lip : ∀ x y : H, ‖∇ g x - ∇ g y‖ ≤ L_g * ‖x - y‖)
    (hh : TauCeti.IsProper h) (hlsc : LowerSemicontinuous h)
    (hgc : TauCeti.GeodesicallyConvex 0 h)
    (hmin : IsMinOn (TauCeti.erealCompositeObj g h) Set.univ xStar)
    (x₀ : H) {k : ℕ} (hk : 1 ≤ k) :
    1 + Real.sqrt (2 * (μ_g / L_g)) + μ_g / L_g < sr2GrowthFactor L_g μ_g 0 ∧
      TauCeti.compositeObj g h (sr2FistaX g h L_g μ_g 0 x₀ k) -
          TauCeti.compositeObj g h xStar ≤
        min (((L_g - μ_g) / 2) * (sr2GrowthFactor L_g μ_g 0 ^ (k - 1))⁻¹)
          (6 * L_g / (k : ℝ) ^ 2) * ‖x₀ - xStar‖ ^ 2 := by
  have hL : 0 < L_g := lt_trans hμg hμL
  have hμ : 0 < μ_g + 0 := by linarith
  have hrate := compositeObj_sr2FistaX_sub_le_of_nonneg hg_diff hg_conv hL hμg.le hμL hg_lip hh hlsc
    hgc hμ.le hmin x₀ hk
  simp only [hμ, ↓reduceIte] at hrate
  exact ⟨sr2GrowthFactor_gt_one_add_sqrt_two hμg hμL, hrate⟩

end ExplicitFistaRates

end TheoremSixRates

end Papers.arxiv_2509_09295

end
