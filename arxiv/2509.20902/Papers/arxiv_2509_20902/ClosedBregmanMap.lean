module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yurii Nesterov, "Universal Complexity
   Bounds for Universal Gradient Methods in Nonlinear Optimization", arXiv:2509.20902,
   https://arxiv.org/abs/2509.20902. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.BregmanProximal

import Mathlib.Analysis.Convex.Approximation
import TauCeti.Analysis.Convex.Strong

/-!
# Closed-Domain Bregman Proximal Mappings and Optimality Conditions

This module develops closed-convex-domain existence and uniqueness for strongly convex plus lower
semicontinuous composite objectives in finite-dimensional real normed spaces, together with the
closed-domain Bregman mapping $\mathcal{B}_M(x)$, Nesterov's derivative-free first-order
optimality condition, and the estimate-sequence quadratic and Bregman lower bounds.

## Main declarations

- **Closed-convex strongly convex + LSC minimization**:
  `Papers.«arxiv-2509.20902».eq_of_isMinOn_strictConvexOn`,
  `Papers.«arxiv-2509.20902».strictConvexOn_add_const`,
  `Papers.«arxiv-2509.20902».strongConvexOn_linear_add_mul_add_mul`,
  `Papers.«arxiv-2509.20902».existsUnique_isMinOn_closed_strongConvex_add_lsc`,
  `Papers.«arxiv-2509.20902».closedStrongConvexArgmin`,
  `Papers.«arxiv-2509.20902».closedStrongConvexArgmin_def`,
  `Papers.«arxiv-2509.20902».closedStrongConvexArgmin_mem_of_exists`,
  `Papers.«arxiv-2509.20902».isMinOn_closedStrongConvexArgmin_of_exists`,
  `Papers.«arxiv-2509.20902».closedStrongConvexArgmin_mem`,
  `Papers.«arxiv-2509.20902».isMinOn_closedStrongConvexArgmin`,
  `Papers.«arxiv-2509.20902».closedStrongConvexArgmin_eq_of_isMinOn`.
- **Closed-domain Bregman mapping and derivative-free optimality**:
  `Papers.«arxiv-2509.20902».bregmanMapObj`, `Papers.«arxiv-2509.20902».bregmanMapObj_def`,
  `Papers.«arxiv-2509.20902».bregmanMapObj_self`,
  `Papers.«arxiv-2509.20902».bregmanMap`, `Papers.«arxiv-2509.20902».bregmanMap_def`,
  `Papers.«arxiv-2509.20902».bregmanMapVal`, `Papers.«arxiv-2509.20902».bregmanMapVal_def`,
  `Papers.«arxiv-2509.20902».existsUnique_isMinOn_bregmanMapObj`,
  `Papers.«arxiv-2509.20902».bregmanMap_mem_of_exists`,
  `Papers.«arxiv-2509.20902».isMinOn_bregmanMap_of_exists`,
  `Papers.«arxiv-2509.20902».bregmanMap_mem`, `Papers.«arxiv-2509.20902».isMinOn_bregmanMap`,
  `Papers.«arxiv-2509.20902».bregmanMap_eq_of_isMinOn`,
  `Papers.«arxiv-2509.20902».forall_linear_add_sub_ge_of_isMinOn_strongConvex_add`,
  `Papers.«arxiv-2509.20902».bregmanMapObj_optimality_of_isMinOn`,
  `Papers.«arxiv-2509.20902».bregmanMap_optimality`,
  `Papers.«arxiv-2509.20902».add_mul_bregmanDivergence_le_of_isMinOn_add`,
  `Papers.«arxiv-2509.20902».add_bregmanDivergence_le_of_isMinOn_add`,
  `Papers.«arxiv-2509.20902».add_half_norm_sq_le_of_isMinOn_strongConvex_add`,
  `Papers.«arxiv-2509.20902».bregmanMapVal_add_mul_bregmanDivergence_le_of_isMinOn`,
  `Papers.«arxiv-2509.20902».bregmanMapVal_add_mul_bregmanDivergence_le`,
  `Papers.«arxiv-2509.20902».exists_bregmanMap_nondiff_witness`.

## Source correspondence

Read against `SelfGMArXiv.tex` (`arXiv:2509.20902v1`):
- Section 5 (`\label{sc-UMSimple}`, lines 1031–1042, 1246):
  - `\label{def-BMap}`: `bregmanMapObj`, `bregmanMap`, `bregmanMapVal`,
    `existsUnique_isMinOn_bregmanMapObj`, `bregmanMap_mem`, `isMinOn_bregmanMap`,
    `bregmanMap_eq_of_isMinOn`.
  - `\label{eq-FOP}`: `forall_linear_add_sub_ge_of_isMinOn_strongConvex_add`,
    `bregmanMapObj_optimality_of_isMinOn`, `bregmanMap_optimality`.
  - `\label{eq-RateDGM}` estimate-sequence lower bound (line 1246):
    `add_bregmanDivergence_le_of_isMinOn_add`,
    `add_half_norm_sq_le_of_isMinOn_strongConvex_add`.
- Section 6 (`\label{sc-UFast}`, line 1367):
  - `\label{eq-UFGM}` estimate-sequence lower bound (line 1367):
    `add_bregmanDivergence_le_of_isMinOn_add`,
    `add_half_norm_sq_le_of_isMinOn_strongConvex_add`.
-/

public section

open Filter Optimization Set
open scoped InnerProductSpace Topology

namespace Papers.arxiv_2509_20902

section ClosedStrongConvex

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Uniqueness of minimizers for a strictly convex function on a convex domain. -/
theorem eq_of_isMinOn_strictConvexOn {Q : Set E} {F : E → ℝ} {x₁ x₂ : E}
    (hF : StrictConvexOn ℝ Q F) (hx₁ : x₁ ∈ Q) (hx₂ : x₂ ∈ Q)
    (hmin₁ : IsMinOn F Q x₁) (hmin₂ : IsMinOn F Q x₂) : x₁ = x₂ := by
  by_contra hne
  have hhalf : (0 : ℝ) < 1 / 2 := by norm_num
  have hsum : (1 / 2 : ℝ) + 1 / 2 = 1 := by norm_num
  have hmid : (1 / 2 : ℝ) • x₁ + (1 / 2 : ℝ) • x₂ ∈ Q :=
    hF.1 hx₁ hx₂ hhalf.le hhalf.le hsum
  have hlt := hF.2 hx₁ hx₂ hne hhalf hhalf hsum
  simp only [smul_eq_mul] at hlt
  have hle₁ : F x₁ ≤ F ((1 / 2 : ℝ) • x₁ + (1 / 2 : ℝ) • x₂) := hmin₁ hmid
  have hle₂ : F x₁ ≤ F x₂ := hmin₁ hx₂
  have hle₃ : F x₂ ≤ F x₁ := hmin₂ hx₁
  linarith

/-- Adding a constant preserves strict convexity on `Q`. -/
theorem strictConvexOn_add_const {Q : Set E} {F G : E → ℝ} {c : ℝ}
    (hF : StrictConvexOn ℝ Q F) (hFG : ∀ y, G y = F y + c) :
    StrictConvexOn ℝ Q G := by
  refine ⟨hF.1, fun a ha b hb hab s t hs ht hst ↦ ?_⟩
  have hlt := hF.2 ha hb hab hs ht hst
  have hconst : s * c + t * c = c := by rw [← add_mul, hst, one_mul]
  rw [hFG, hFG, hFG]
  simp only [smul_eq_mul] at hlt ⊢
  linarith

/-- If `d` is `m`-strongly convex on `Q`, `Ψ` is convex on `Q`, `0 ≤ w`, and `0 ≤ M`, then
`y ↦ ℓ y + M * d y + w * Ψ y` is `(M * m)`-strongly convex on `Q`. -/
theorem strongConvexOn_linear_add_mul_add_mul {Q : Set E} {d Ψ : E → ℝ} {m : ℝ}
    (hd_sc : StrongConvexOn Q m d) (hΨ_conv : ConvexOn ℝ Q Ψ) (ℓ : StrongDual ℝ E)
    {w M : ℝ} (hw : 0 ≤ w) (hM : 0 ≤ M) :
    StrongConvexOn Q (M * m) (fun y ↦ ℓ y + M * d y + w * Ψ y) := by
  refine ⟨hd_sc.1, fun x₁ hx₁ x₂ hx₂ a b ha hb hab ↦ ?_⟩
  have hd_ineq := hd_sc.2 hx₁ hx₂ ha hb hab
  have hΨ_ineq := hΨ_conv.2 hx₁ hx₂ ha hb hab
  simp only [smul_eq_mul] at hd_ineq hΨ_ineq ⊢
  have hd_mul : M * d (a • x₁ + b • x₂) ≤
      M * (a * d x₁ + b * d x₂ - a * b * (m / 2 * ‖x₁ - x₂‖ ^ 2)) :=
    mul_le_mul_of_nonneg_left hd_ineq hM
  have hΨ_mul : w * Ψ (a • x₁ + b • x₂) ≤ w * (a * Ψ x₁ + b * Ψ x₂) :=
    mul_le_mul_of_nonneg_left hΨ_ineq hw
  have hℓ : ℓ (a • x₁ + b • x₂) = a * ℓ x₁ + b * ℓ x₂ := by
    simp only [map_add, map_smul, smul_eq_mul]
  linarith

/-- Minimizer selector for the composite objective `y ↦ ℓ y + M * d y + w * Ψ y` over `Q`,
returning a minimizer in `Q` when one exists and defaulting to `0` otherwise. -/
noncomputable def closedStrongConvexArgmin (Q : Set E) (d Ψ : E → ℝ) (ℓ : StrongDual ℝ E)
    (w M : ℝ) : E :=
  @dite E (∃ y ∈ Q, IsMinOn (fun z ↦ ℓ z + M * d z + w * Ψ z) Q y) (Classical.propDecidable _)
    Classical.choose (fun _ ↦ 0)

/-- Definitional unfolding of `Papers.«arxiv-2509.20902».closedStrongConvexArgmin`. -/
theorem closedStrongConvexArgmin_def (Q : Set E) (d Ψ : E → ℝ) (ℓ : StrongDual ℝ E)
    (w M : ℝ) :
    closedStrongConvexArgmin Q d Ψ ℓ w M =
      @dite E (∃ y ∈ Q, IsMinOn (fun z ↦ ℓ z + M * d z + w * Ψ z) Q y)
        (Classical.propDecidable _) Classical.choose (fun _ ↦ 0) := by
  rfl

/-- If `y ↦ ℓ y + M * d y + w * Ψ y` attains a minimizer on `Q`, then
`closedStrongConvexArgmin Q d Ψ ℓ w M ∈ Q`. -/
theorem closedStrongConvexArgmin_mem_of_exists {Q : Set E} {d Ψ : E → ℝ} {ℓ : StrongDual ℝ E}
    {w M : ℝ} (h : ∃ y ∈ Q, IsMinOn (fun z ↦ ℓ z + M * d z + w * Ψ z) Q y) :
    closedStrongConvexArgmin Q d Ψ ℓ w M ∈ Q := by
  rw [closedStrongConvexArgmin_def, dite_eq_left h]
  exact (Classical.choose_spec h).1

/-- If `y ↦ ℓ y + M * d y + w * Ψ y` attains a minimizer on `Q`, then
`closedStrongConvexArgmin Q d Ψ ℓ w M` minimizes it on `Q`. -/
theorem isMinOn_closedStrongConvexArgmin_of_exists {Q : Set E} {d Ψ : E → ℝ}
    {ℓ : StrongDual ℝ E} {w M : ℝ}
    (h : ∃ y ∈ Q, IsMinOn (fun z ↦ ℓ z + M * d z + w * Ψ z) Q y) :
    IsMinOn (fun z ↦ ℓ z + M * d z + w * Ψ z) Q (closedStrongConvexArgmin Q d Ψ ℓ w M) := by
  rw [closedStrongConvexArgmin_def, dite_eq_left h]
  exact (Classical.choose_spec h).2

/-- Uniqueness characterization of `closedStrongConvexArgmin`: for `m`-strongly convex `d`
(`0 < m`), convex `Ψ` on `Q`, `0 ≤ w`, and `0 < M`, any minimizer `xStar ∈ Q` equals
`closedStrongConvexArgmin Q d Ψ ℓ w M`. -/
theorem closedStrongConvexArgmin_eq_of_isMinOn {Q : Set E} {d Ψ : E → ℝ} {m : ℝ}
    {ℓ : StrongDual ℝ E} {w M : ℝ} {xStar : E}
    (hd_sc : StrongConvexOn Q m d) (hm : 0 < m) (hΨ_conv : ConvexOn ℝ Q Ψ)
    (hw : 0 ≤ w) (hM : 0 < M) (hxStar : xStar ∈ Q)
    (hmin : IsMinOn (fun y ↦ ℓ y + M * d y + w * Ψ y) Q xStar) :
    closedStrongConvexArgmin Q d Ψ ℓ w M = xStar := by
  have hex : ∃ y ∈ Q, IsMinOn (fun z ↦ ℓ z + M * d z + w * Ψ z) Q y := ⟨xStar, hxStar, hmin⟩
  have hstrict : StrictConvexOn ℝ Q (fun y ↦ ℓ y + M * d y + w * Ψ y) :=
    (strongConvexOn_linear_add_mul_add_mul hd_sc hΨ_conv ℓ hw hM.le).strictConvexOn
      (mul_pos hM hm)
  exact eq_of_isMinOn_strictConvexOn hstrict (closedStrongConvexArgmin_mem_of_exists hex)
    hxStar (isMinOn_closedStrongConvexArgmin_of_exists hex) hmin

section FiniteDim

variable [FiniteDimensional ℝ E]

/-- **Existence and uniqueness on closed convex sets in finite dimensions**: given a closed convex
nonempty set `Q`, an `m`-strongly convex potential `d` (`0 < m`) differentiable on `Q`, a convex
lower semicontinuous function `Ψ` on `Q`, `ℓ : StrongDual ℝ E`, `0 ≤ w`, and `0 < M`, the
objective `y ↦ ℓ y + M * d y + w * Ψ y` attains a unique minimizer on `Q`. -/
theorem existsUnique_isMinOn_closed_strongConvex_add_lsc {Q : Set E} {d Ψ : E → ℝ} {m : ℝ}
    (hQ_closed : IsClosed Q) (hQ_ne : Q.Nonempty) (hd_sc : StrongConvexOn Q m d) (hm : 0 < m)
    (hd_diff : ∀ x ∈ Q, DifferentiableAt ℝ d x) (hΨ_conv : ConvexOn ℝ Q Ψ)
    (hΨ_lsc : LowerSemicontinuousOn Ψ Q) (ℓ : StrongDual ℝ E) {w M : ℝ} (hw : 0 ≤ w)
    (hM : 0 < M) :
    ∃! xStar, xStar ∈ Q ∧ IsMinOn (fun y ↦ ℓ y + M * d y + w * Ψ y) Q xStar := by
  obtain ⟨x₀, hx₀⟩ := hQ_ne
  obtain ⟨ℓΨ, cΨ, hΨ_aff, -⟩ := hΨ_conv.exists_affine_le_of_lt (𝕜 := ℝ) hx₀
    (sub_one_lt (Ψ x₀)) hQ_closed hΨ_lsc
  have hΨ_lb : ∀ y ∈ Q, ℓΨ y + cΨ ≤ Ψ y := fun y hy ↦ by
    simpa [Pi.add_apply, Set.domRestrict_apply, Function.const_apply] using hΨ_aff ⟨y, hy⟩
  let φ : E → ℝ := fun y ↦ ℓ y + M * d y + w * Ψ y
  have hd_cont : ContinuousOn d Q := fun x hx ↦ (hd_diff x hx).continuousAt.continuousWithinAt
  have hφ_lsc : LowerSemicontinuousOn φ Q := by
    have h1 : LowerSemicontinuousOn (fun y ↦ ℓ y + M * d y) Q :=
      (ℓ.continuous.continuousOn.add (continuousOn_const.mul hd_cont)).lowerSemicontinuousOn
    have h2 : LowerSemicontinuousOn (fun y ↦ w * Ψ y) Q :=
      (continuous_const_mul w).comp_lowerSemicontinuousOn hΨ_lsc (monotone_mul_left_of_nonneg hw)
    exact h1.add h2
  let L : StrongDual ℝ E := ℓ + M • fderiv ℝ d x₀ + w • ℓΨ
  let C₀ : ℝ := ℓ x₀ + M * d x₀ + w * (ℓΨ x₀ + cΨ)
  have hφ_quad : ∀ y ∈ Q, C₀ - ‖L‖ * ‖y - x₀‖ + (M * m / 2) * ‖y - x₀‖ ^ 2 ≤ φ y := by
    intro y hy
    have hd_lb := hd_sc.add_add_le_of_hasFDerivWithinAt hx₀ hy
      (hd_diff x₀ hx₀).hasFDerivAt.hasFDerivWithinAt
    have hΨ_y := mul_le_mul_of_nonneg_left (hΨ_lb y hy) hw
    have hd_M := mul_le_mul_of_nonneg_left hd_lb hM.le
    have hL_eval : L (y - x₀) =
        (ℓ y - ℓ x₀) + M * fderiv ℝ d x₀ (y - x₀) + w * (ℓΨ y - ℓΨ x₀) := by
      simp only [L, add_apply, smul_apply, smul_eq_mul, map_sub]; ring
    have hL_bound : -(‖L‖ * ‖y - x₀‖) ≤ L (y - x₀) := by
      have h1 : |L (y - x₀)| ≤ ‖L‖ * ‖y - x₀‖ := by
        simpa [Real.norm_eq_abs] using L.le_opNorm (y - x₀)
      linarith [(abs_le.mp h1).1]
    dsimp only [φ, C₀]; linarith
  let a : ℝ := M * m / 2
  have ha_pos : 0 < a := by positivity
  let K_val : ℝ := φ x₀ - C₀
  let R : ℝ := max ((‖L‖ + 1) / a) K_val
  have hR_pos : 0 < R := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  let S : Set E := Q ∩ Metric.closedBall x₀ R
  have hS_ne : S.Nonempty := ⟨x₀, hx₀, Metric.mem_closedBall_self hR_pos.le⟩
  obtain ⟨xStar, hxStarS, hminS⟩ := (hφ_lsc.mono inter_subset_left).exists_isMinOn hS_ne
    ((isCompact_closedBall x₀ R).inter_left hQ_closed)
  have hminQ : IsMinOn φ Q xStar := fun y hy ↦ by
    by_cases hyS : y ∈ S
    · exact hminS hyS
    · have hgt : R < ‖y - x₀‖ := by
        simpa [S, hy, Metric.mem_closedBall, dist_eq_norm, not_le] using hyS
      have h1 : (‖L‖ + 1) / a < ‖y - x₀‖ := lt_of_le_of_lt (le_max_left _ _) hgt
      have h2 : K_val < ‖y - x₀‖ := lt_of_le_of_lt (le_max_right _ _) hgt
      have h3 : ‖L‖ + 1 < a * ‖y - x₀‖ := by rw [mul_comm]; exact (div_lt_iff₀ ha_pos).mp h1
      have hynorm : 0 < ‖y - x₀‖ := lt_trans (by positivity) h1
      have h4 : ‖y - x₀‖ < a * ‖y - x₀‖ ^ 2 - ‖L‖ * ‖y - x₀‖ := by
        nlinarith [mul_lt_mul_of_pos_right h3 hynorm]
      have hφ_gt : φ x₀ < φ y := by
        have hq := hφ_quad y hy; dsimp only [a, K_val] at h2 h4; linarith
      exact (hminS ⟨hx₀, Metric.mem_closedBall_self hR_pos.le⟩).trans hφ_gt.le
  refine ⟨xStar, ⟨hxStarS.1, hminQ⟩, fun y ⟨hy, hmin_y⟩ ↦ ?_⟩
  have hstrict : StrictConvexOn ℝ Q φ :=
    (strongConvexOn_linear_add_mul_add_mul hd_sc hΨ_conv ℓ hw hM.le).strictConvexOn
      (mul_pos hM hm)
  exact eq_of_isMinOn_strictConvexOn hstrict hy hxStarS.1 hmin_y hminQ

/-- Under finite-dimensional closed-convex strong-convexity and lower semicontinuity hypotheses,
`closedStrongConvexArgmin Q d Ψ ℓ w M ∈ Q`. -/
theorem closedStrongConvexArgmin_mem {Q : Set E} {d Ψ : E → ℝ} {m : ℝ}
    (hQ_closed : IsClosed Q) (hQ_ne : Q.Nonempty) (hd_sc : StrongConvexOn Q m d) (hm : 0 < m)
    (hd_diff : ∀ x ∈ Q, DifferentiableAt ℝ d x) (hΨ_conv : ConvexOn ℝ Q Ψ)
    (hΨ_lsc : LowerSemicontinuousOn Ψ Q) (ℓ : StrongDual ℝ E) {w M : ℝ} (hw : 0 ≤ w)
    (hM : 0 < M) : closedStrongConvexArgmin Q d Ψ ℓ w M ∈ Q :=
  closedStrongConvexArgmin_mem_of_exists
    (existsUnique_isMinOn_closed_strongConvex_add_lsc hQ_closed hQ_ne hd_sc hm hd_diff hΨ_conv
      hΨ_lsc ℓ hw hM).exists

/-- Under finite-dimensional closed-convex strong-convexity and lower semicontinuity hypotheses,
`closedStrongConvexArgmin Q d Ψ ℓ w M` minimizes `y ↦ ℓ y + M * d y + w * Ψ y` on `Q`. -/
theorem isMinOn_closedStrongConvexArgmin {Q : Set E} {d Ψ : E → ℝ} {m : ℝ}
    (hQ_closed : IsClosed Q) (hQ_ne : Q.Nonempty) (hd_sc : StrongConvexOn Q m d) (hm : 0 < m)
    (hd_diff : ∀ x ∈ Q, DifferentiableAt ℝ d x) (hΨ_conv : ConvexOn ℝ Q Ψ)
    (hΨ_lsc : LowerSemicontinuousOn Ψ Q) (ℓ : StrongDual ℝ E) {w M : ℝ} (hw : 0 ≤ w)
    (hM : 0 < M) :
    IsMinOn (fun y ↦ ℓ y + M * d y + w * Ψ y) Q (closedStrongConvexArgmin Q d Ψ ℓ w M) :=
  isMinOn_closedStrongConvexArgmin_of_exists
    (existsUnique_isMinOn_closed_strongConvex_add_lsc hQ_closed hQ_ne hd_sc hm hd_diff hΨ_conv
      hΨ_lsc ℓ hw hM).exists

end FiniteDim

end ClosedStrongConvex

section BregmanMap

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The Bregman mapping subproblem objective
$\psi_M(x, y) = f(x) + \langle Df(x), y - x \rangle + M D_d(y, x) + \Psi(y)$. -/
noncomputable def bregmanMapObj (f d Ψ : E → ℝ) (M : ℝ) (x y : E) : ℝ :=
  f x + fderiv ℝ f x (y - x) + M * bregmanDivergence d y x + Ψ y

/-- Definitional unfolding of `Papers.«arxiv-2509.20902».bregmanMapObj`. -/
theorem bregmanMapObj_def (f d Ψ : E → ℝ) (M : ℝ) (x y : E) :
    bregmanMapObj f d Ψ M x y =
      f x + fderiv ℝ f x (y - x) + M * bregmanDivergence d y x + Ψ y := by
  rfl

@[simp, grind =]
theorem bregmanMapObj_self (f d Ψ : E → ℝ) (M : ℝ) (x : E) :
    bregmanMapObj f d Ψ M x x = f x + Ψ x := by
  simp [bregmanMapObj_def]

private lemma bregmanMapObj_eq_linear_add_const (f d Ψ : E → ℝ) (M : ℝ) (x y : E) :
    bregmanMapObj f d Ψ M x y =
      ((fderiv ℝ f x - M • fderiv ℝ d x) y + M * d y + 1 * Ψ y) +
        (f x - fderiv ℝ f x x - M * d x + M * fderiv ℝ d x x) := by
  rw [bregmanMapObj_def, bregmanDivergence_def]
  simp only [sub_apply, smul_apply, smul_eq_mul, map_sub, one_mul]
  ring

private lemma isMinOn_bregmanMapObj_iff {Q : Set E} {f d Ψ : E → ℝ} {M : ℝ} {x y : E} :
    IsMinOn (bregmanMapObj f d Ψ M x) Q y ↔
      IsMinOn (fun z ↦ (fderiv ℝ f x - M • fderiv ℝ d x) z + M * d z + 1 * Ψ z) Q y := by
  simp only [isMinOn_iff]
  refine forall₂_congr fun z _ ↦ ?_
  rw [bregmanMapObj_eq_linear_add_const f d Ψ M x y,
    bregmanMapObj_eq_linear_add_const f d Ψ M x z]
  exact add_le_add_iff_right _

/-- The closed-domain **Bregman mapping** $\mathcal{B}_M(x)$, returning a minimizer of
`bregmanMapObj f d Ψ M x` over `Q` whenever one exists and defaulting to `x` otherwise. -/
noncomputable def bregmanMap (Q : Set E) (f d Ψ : E → ℝ) (M : ℝ) (x : E) : E :=
  @dite E (∃ y ∈ Q, IsMinOn (bregmanMapObj f d Ψ M x) Q y) (Classical.propDecidable _)
    Classical.choose (fun _ ↦ x)

/-- Definitional unfolding of `Papers.«arxiv-2509.20902».bregmanMap`. -/
theorem bregmanMap_def (Q : Set E) (f d Ψ : E → ℝ) (M : ℝ) (x : E) :
    bregmanMap Q f d Ψ M x =
      @dite E (∃ y ∈ Q, IsMinOn (bregmanMapObj f d Ψ M x) Q y) (Classical.propDecidable _)
        Classical.choose (fun _ ↦ x) := by
  rfl

/-- Optimal value $\psi^*_M(x) = \psi_M(x, \mathcal{B}_M(x))$ of the Bregman mapping
subproblem. -/
noncomputable def bregmanMapVal (Q : Set E) (f d Ψ : E → ℝ) (M : ℝ) (x : E) : ℝ :=
  bregmanMapObj f d Ψ M x (bregmanMap Q f d Ψ M x)

/-- Definitional unfolding of `Papers.«arxiv-2509.20902».bregmanMapVal`. -/
theorem bregmanMapVal_def (Q : Set E) (f d Ψ : E → ℝ) (M : ℝ) (x : E) :
    bregmanMapVal Q f d Ψ M x = bregmanMapObj f d Ψ M x (bregmanMap Q f d Ψ M x) := by
  rfl

/-- If `bregmanMapObj f d Ψ M x` attains a minimizer on `Q`, then
`bregmanMap Q f d Ψ M x ∈ Q`. -/
theorem bregmanMap_mem_of_exists {Q : Set E} {f d Ψ : E → ℝ} {M : ℝ} {x : E}
    (h : ∃ y ∈ Q, IsMinOn (bregmanMapObj f d Ψ M x) Q y) :
    bregmanMap Q f d Ψ M x ∈ Q := by
  rw [bregmanMap_def, dite_eq_left h]
  exact (Classical.choose_spec h).1

/-- If `bregmanMapObj f d Ψ M x` attains a minimizer on `Q`, then `bregmanMap Q f d Ψ M x`
minimizes `bregmanMapObj f d Ψ M x` on `Q`. -/
theorem isMinOn_bregmanMap_of_exists {Q : Set E} {f d Ψ : E → ℝ} {M : ℝ} {x : E}
    (h : ∃ y ∈ Q, IsMinOn (bregmanMapObj f d Ψ M x) Q y) :
    IsMinOn (bregmanMapObj f d Ψ M x) Q (bregmanMap Q f d Ψ M x) := by
  rw [bregmanMap_def, dite_eq_left h]
  exact (Classical.choose_spec h).2

/-- Uniqueness characterization of `bregmanMap`: if `d` is `m`-strongly convex on `Q` (`0 < m`),
`Ψ` is convex on `Q`, `0 < M`, and `xStar ∈ Q` minimizes `bregmanMapObj f d Ψ M x` on `Q`, then
`bregmanMap Q f d Ψ M x = xStar`. -/
theorem bregmanMap_eq_of_isMinOn {Q : Set E} {f d Ψ : E → ℝ} {m M : ℝ} {x xStar : E}
    (hd_sc : StrongConvexOn Q m d) (hm : 0 < m) (hΨ_conv : ConvexOn ℝ Q Ψ) (hM : 0 < M)
    (hxStar : xStar ∈ Q) (hmin : IsMinOn (bregmanMapObj f d Ψ M x) Q xStar) :
    bregmanMap Q f d Ψ M x = xStar := by
  have hex : ∃ y ∈ Q, IsMinOn (bregmanMapObj f d Ψ M x) Q y := ⟨xStar, hxStar, hmin⟩
  have hsc : StrongConvexOn Q (M * m)
      (fun z ↦ (fderiv ℝ f x - M • fderiv ℝ d x) z + M * d z + 1 * Ψ z) :=
    strongConvexOn_linear_add_mul_add_mul hd_sc hΨ_conv _ zero_le_one hM.le
  have hstrict : StrictConvexOn ℝ Q (bregmanMapObj f d Ψ M x) :=
    strictConvexOn_add_const (hsc.strictConvexOn (mul_pos hM hm))
      (bregmanMapObj_eq_linear_add_const f d Ψ M x)
  exact eq_of_isMinOn_strictConvexOn hstrict (bregmanMap_mem_of_exists hex) hxStar
    (isMinOn_bregmanMap_of_exists hex) hmin

/-- **Derivative-free first-order optimality condition**: if `T ∈ Q` minimizes
`y ↦ v y + M * d y + w * Ψ y` on a convex set `Q`, where `0 ≤ w`, `d` is Fréchet differentiable
at `T`, and `Ψ` is convex on `Q` (without assuming subdifferentiability of `Ψ`), then
`w * Ψ T ≤ (v + M • fderiv ℝ d T) (y - T) + w * Ψ y` for all `y ∈ Q`. -/
theorem forall_linear_add_sub_ge_of_isMinOn_strongConvex_add {Q : Set E} {d Ψ : E → ℝ}
    {v : StrongDual ℝ E} {M w : ℝ} {T : E}
    (hw : 0 ≤ w) (hΨ_conv : ConvexOn ℝ Q Ψ) (hd_diff : DifferentiableAt ℝ d T) (hT : T ∈ Q)
    (hmin : IsMinOn (fun y ↦ v y + M * d y + w * Ψ y) Q T) :
    ∀ y ∈ Q, w * Ψ T ≤ (v + M • fderiv ℝ d T) (y - T) + w * Ψ y := by
  intro y hy
  let g : ℝ → ℝ := fun t ↦ d (T + t • (y - T))
  have hline : HasDerivAt g (fderiv ℝ d T (y - T)) 0 :=
    hd_diff.hasFDerivAt.hasLineDerivAt (y - T)
  have hslope : Tendsto (slope g 0) (𝓝[>] 0) (𝓝 (fderiv ℝ d T (y - T))) :=
    (hasDerivWithinAt_iff_tendsto_slope' self_notMem_Ioi).1 hline.hasDerivWithinAt
  have hlim : Tendsto (fun t : ℝ ↦ v (y - T) + M * slope g 0 t + w * (Ψ y - Ψ T))
      (𝓝[>] 0) (𝓝 (v (y - T) + M * fderiv ℝ d T (y - T) + w * (Ψ y - Ψ T))) :=
    (tendsto_const_nhds.add (tendsto_const_nhds.mul hslope)).add tendsto_const_nhds
  have hnonneg : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ),
      0 ≤ v (y - T) + M * slope g 0 t + w * (Ψ y - Ψ T) := by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
    have ht0 : 0 < t := ht.1
    have hmem : T + t • (y - T) ∈ Q :=
      hΨ_conv.1.add_smul_sub_mem hT hy (Ioo_subset_Icc_self ht)
    have hmin_t : v T + M * d T + w * Ψ T ≤
        v (T + t • (y - T)) + M * d (T + t • (y - T)) + w * Ψ (T + t • (y - T)) :=
      hmin hmem
    have hcomb : (1 - t) • T + t • y = T + t • (y - T) := by module
    have hΨ_t : Ψ (T + t • (y - T)) ≤ (1 - t) * Ψ T + t * Ψ y := by
      simpa [hcomb, smul_eq_mul] using
        hΨ_conv.2 hT hy (sub_nonneg.mpr ht.2.le) ht0.le (sub_add_cancel 1 t)
    have hv_t : v (T + t • (y - T)) = v T + t * v (y - T) := by
      simp only [map_add, map_smul, smul_eq_mul]
    have hwΨ : w * Ψ (T + t • (y - T)) ≤ w * ((1 - t) * Ψ T + t * Ψ y) :=
      mul_le_mul_of_nonneg_left hΨ_t hw
    have hsl : t * slope g 0 t = d (T + t • (y - T)) - d T := by
      simp only [slope_def_field, g, sub_zero, zero_smul, add_zero]
      field_simp [ht0.ne']
    have hmul : 0 ≤ t * (v (y - T) + M * slope g 0 t + w * (Ψ y - Ψ T)) := by
      calc
        0 ≤ t * v (y - T) + M * (d (T + t • (y - T)) - d T) + t * (w * (Ψ y - Ψ T)) := by
          linarith
        _ = t * (v (y - T) + M * slope g 0 t + w * (Ψ y - Ψ T)) := by
          rw [← hsl]; ring
    exact nonneg_of_mul_nonneg_right hmul ht0
  have hge := ge_of_tendsto hlim hnonneg
  simp only [add_apply, smul_apply, smul_eq_mul]
  linarith

/-- **Derivative-free first-order optimality for `bregmanMapObj` minimizers**: if `T ∈ Q`
minimizes `bregmanMapObj f d Ψ M x` on convex `Q` and `d` is differentiable at `T`, then
`Ψ T ≤ (fderiv ℝ f x + M • (fderiv ℝ d T - fderiv ℝ d x)) (y - T) + Ψ y` for all `y ∈ Q`. -/
theorem bregmanMapObj_optimality_of_isMinOn {Q : Set E} {f d Ψ : E → ℝ} {M : ℝ} {x T : E}
    (hΨ_conv : ConvexOn ℝ Q Ψ) (hd_diff : DifferentiableAt ℝ d T) (hT : T ∈ Q)
    (hmin : IsMinOn (bregmanMapObj f d Ψ M x) Q T) :
    ∀ y ∈ Q, Ψ T ≤ (fderiv ℝ f x + M • (fderiv ℝ d T - fderiv ℝ d x)) (y - T) + Ψ y := by
  have hopt := forall_linear_add_sub_ge_of_isMinOn_strongConvex_add zero_le_one hΨ_conv hd_diff hT
    (isMinOn_bregmanMapObj_iff.mp hmin)
  intro y hy
  have hy_opt := hopt y hy
  have hclm : (fderiv ℝ f x - M • fderiv ℝ d x) + M • fderiv ℝ d T =
      fderiv ℝ f x + M • (fderiv ℝ d T - fderiv ℝ d x) := by
    ext z
    simp only [add_apply, sub_apply, smul_apply, smul_eq_mul]
    ring
  rw [hclm, one_mul, one_mul] at hy_opt
  exact hy_opt

/-- **General weighted estimate-sequence Bregman lower bound**: if `xStar ∈ Q` minimizes
`y ↦ ℓ y + M * d y + w * Ψ y` on convex `Q`, with `0 ≤ w`, `Ψ` convex on `Q`, and `d`
differentiable at `xStar`, then for all `y ∈ Q`,
`(ℓ xStar + M * d xStar + w * Ψ xStar) + M * D_d(y, xStar) ≤ ℓ y + M * d y + w * Ψ y`. -/
theorem add_mul_bregmanDivergence_le_of_isMinOn_add {Q : Set E} {d Ψ : E → ℝ}
    {ℓ : StrongDual ℝ E} {M w : ℝ} {xStar : E}
    (hw : 0 ≤ w) (hΨ_conv : ConvexOn ℝ Q Ψ) (hd_diff : DifferentiableAt ℝ d xStar)
    (hxStar : xStar ∈ Q) (hmin : IsMinOn (fun y ↦ ℓ y + M * d y + w * Ψ y) Q xStar) :
    ∀ y ∈ Q,
      (ℓ xStar + M * d xStar + w * Ψ xStar) + M * bregmanDivergence d y xStar ≤
        ℓ y + M * d y + w * Ψ y := by
  intro y hy
  have hopt := forall_linear_add_sub_ge_of_isMinOn_strongConvex_add hw hΨ_conv hd_diff hxStar hmin
    y hy
  rw [bregmanDivergence_def]
  simp only [add_apply, smul_apply, smul_eq_mul, map_sub] at hopt ⊢
  linarith

/-- **General estimate-sequence Bregman lower bound**: if `xStar ∈ Q` minimizes
`y ↦ ℓ y + d y + w * Ψ y` on convex `Q`, with `0 ≤ w`, `Ψ` convex on `Q`, and `d` differentiable
at `xStar`, then for all `y ∈ Q`,
`(ℓ xStar + d xStar + w * Ψ xStar) + D_d(y, xStar) ≤ ℓ y + d y + w * Ψ y`. -/
theorem add_bregmanDivergence_le_of_isMinOn_add {Q : Set E} {d Ψ : E → ℝ} {ℓ : StrongDual ℝ E}
    {w : ℝ} {xStar : E} (hw : 0 ≤ w) (hΨ_conv : ConvexOn ℝ Q Ψ)
    (hd_diff : DifferentiableAt ℝ d xStar) (hxStar : xStar ∈ Q)
    (hmin : IsMinOn (fun y ↦ ℓ y + d y + w * Ψ y) Q xStar) :
    ∀ y ∈ Q,
      (ℓ xStar + d xStar + w * Ψ xStar) + bregmanDivergence d y xStar ≤ ℓ y + d y + w * Ψ y := by
  intro y hy
  have hmin1 : IsMinOn (fun z ↦ ℓ z + 1 * d z + w * Ψ z) Q xStar := by
    simpa only [one_mul] using hmin
  have h := add_mul_bregmanDivergence_le_of_isMinOn_add hw hΨ_conv hd_diff hxStar hmin1 y hy
  simpa only [one_mul] using h

/-- **General estimate-sequence quadratic lower bound**: if `xStar ∈ Q` minimizes
`y ↦ ℓ y + d y + w * Ψ y` on convex `Q`, with `0 ≤ w`, `StrongConvexOn Q 1 d`, `Ψ` convex on `Q`,
and `d` differentiable at `xStar`, then for all `y ∈ Q`,
`(ℓ xStar + d xStar + w * Ψ xStar) + (1 / 2) * ‖y - xStar‖ ^ 2 ≤ ℓ y + d y + w * Ψ y`. -/
theorem add_half_norm_sq_le_of_isMinOn_strongConvex_add {Q : Set E} {d Ψ : E → ℝ}
    {ℓ : StrongDual ℝ E} {w : ℝ} {xStar : E} (hw : 0 ≤ w) (hd_sc : StrongConvexOn Q 1 d)
    (hΨ_conv : ConvexOn ℝ Q Ψ) (hd_diff : DifferentiableAt ℝ d xStar) (hxStar : xStar ∈ Q)
    (hmin : IsMinOn (fun y ↦ ℓ y + d y + w * Ψ y) Q xStar) :
    ∀ y ∈ Q,
      (ℓ xStar + d xStar + w * Ψ xStar) + (1 / 2 : ℝ) * ‖y - xStar‖ ^ 2 ≤
        ℓ y + d y + w * Ψ y := by
  intro y hy
  have hbreg := add_bregmanDivergence_le_of_isMinOn_add hw hΨ_conv hd_diff hxStar hmin y hy
  have hquad := bregmanDivergence_ge_half_mul_norm_sq hd_sc hy hxStar hd_diff
  norm_num at hquad
  linarith

/-- **Bregman lower bound for `bregmanMapObj` minimizers**: if `T ∈ Q` minimizes
`bregmanMapObj f d Ψ M x` on convex `Q` and `d` is differentiable at `T`, then for all `y ∈ Q`,
`bregmanMapObj f d Ψ M x T + M * D_d(y, T) ≤ bregmanMapObj f d Ψ M x y`. -/
theorem bregmanMapVal_add_mul_bregmanDivergence_le_of_isMinOn {Q : Set E} {f d Ψ : E → ℝ}
    {M : ℝ} {x T : E} (hΨ_conv : ConvexOn ℝ Q Ψ) (hd_diff : DifferentiableAt ℝ d T)
    (hT : T ∈ Q) (hmin : IsMinOn (bregmanMapObj f d Ψ M x) Q T) :
    ∀ y ∈ Q, bregmanMapObj f d Ψ M x T + M * bregmanDivergence d y T ≤
      bregmanMapObj f d Ψ M x y := by
  intro y hy
  have h := add_mul_bregmanDivergence_le_of_isMinOn_add zero_le_one hΨ_conv hd_diff hT
    (isMinOn_bregmanMapObj_iff.mp hmin) y hy
  rw [bregmanMapObj_eq_linear_add_const f d Ψ M x T,
    bregmanMapObj_eq_linear_add_const f d Ψ M x y]
  linarith

section FiniteDim

variable [FiniteDimensional ℝ E]

/-- **Existence and uniqueness of the closed-domain Bregman mapping** $\mathcal{B}_M(x)$:
on a closed convex nonempty set `Q` in a finite-dimensional real normed space, if `d` is
`m`-strongly convex on `Q` (`0 < m`) and differentiable on `Q`, `Ψ` is convex and lower
semicontinuous on `Q`, and `0 < M`, then `bregmanMapObj f d Ψ M x` attains a unique minimizer on
`Q`. -/
theorem existsUnique_isMinOn_bregmanMapObj {Q : Set E} {f d Ψ : E → ℝ} {m M : ℝ}
    (hQ_closed : IsClosed Q) (hQ_ne : Q.Nonempty) (hd_sc : StrongConvexOn Q m d) (hm : 0 < m)
    (hd_diff : ∀ y ∈ Q, DifferentiableAt ℝ d y) (hΨ_conv : ConvexOn ℝ Q Ψ)
    (hΨ_lsc : LowerSemicontinuousOn Ψ Q) (hM : 0 < M) (x : E) :
    ∃! xStar, xStar ∈ Q ∧ IsMinOn (bregmanMapObj f d Ψ M x) Q xStar := by
  obtain ⟨xStar, ⟨hxStar, hmin⟩, huniq⟩ := existsUnique_isMinOn_closed_strongConvex_add_lsc
    hQ_closed hQ_ne hd_sc hm hd_diff hΨ_conv hΨ_lsc (fderiv ℝ f x - M • fderiv ℝ d x)
    zero_le_one hM
  refine ⟨xStar, ⟨hxStar, isMinOn_bregmanMapObj_iff.mpr hmin⟩, fun y ⟨hy, hmin_y⟩ ↦ ?_⟩
  exact huniq y ⟨hy, isMinOn_bregmanMapObj_iff.mp hmin_y⟩

/-- Feasibility of `bregmanMap Q f d Ψ M x` in `Q`. -/
theorem bregmanMap_mem {Q : Set E} {f d Ψ : E → ℝ} {m M : ℝ}
    (hQ_closed : IsClosed Q) (hQ_ne : Q.Nonempty) (hd_sc : StrongConvexOn Q m d) (hm : 0 < m)
    (hd_diff : ∀ y ∈ Q, DifferentiableAt ℝ d y) (hΨ_conv : ConvexOn ℝ Q Ψ)
    (hΨ_lsc : LowerSemicontinuousOn Ψ Q) (hM : 0 < M) (x : E) :
    bregmanMap Q f d Ψ M x ∈ Q :=
  bregmanMap_mem_of_exists
    (existsUnique_isMinOn_bregmanMapObj hQ_closed hQ_ne hd_sc hm hd_diff hΨ_conv hΨ_lsc hM
      x).exists

/-- Optimality of `bregmanMap Q f d Ψ M x` for `bregmanMapObj f d Ψ M x` on `Q`. -/
theorem isMinOn_bregmanMap {Q : Set E} {f d Ψ : E → ℝ} {m M : ℝ}
    (hQ_closed : IsClosed Q) (hQ_ne : Q.Nonempty) (hd_sc : StrongConvexOn Q m d) (hm : 0 < m)
    (hd_diff : ∀ y ∈ Q, DifferentiableAt ℝ d y) (hΨ_conv : ConvexOn ℝ Q Ψ)
    (hΨ_lsc : LowerSemicontinuousOn Ψ Q) (hM : 0 < M) (x : E) :
    IsMinOn (bregmanMapObj f d Ψ M x) Q (bregmanMap Q f d Ψ M x) :=
  isMinOn_bregmanMap_of_exists
    (existsUnique_isMinOn_bregmanMapObj hQ_closed hQ_ne hd_sc hm hd_diff hΨ_conv hΨ_lsc hM
      x).exists

/-- **Nesterov's derivative-free first-order optimality condition** for
`T = bregmanMap Q f d Ψ M x`:
`(fderiv ℝ f x + M • (fderiv ℝ d T - fderiv ℝ d x)) (y - T) + Ψ y ≥ Ψ T` for all `y ∈ Q`. -/
theorem bregmanMap_optimality {Q : Set E} {f d Ψ : E → ℝ} {m M : ℝ}
    (hQ_closed : IsClosed Q) (hQ_ne : Q.Nonempty) (hd_sc : StrongConvexOn Q m d) (hm : 0 < m)
    (hd_diff : ∀ y ∈ Q, DifferentiableAt ℝ d y) (hΨ_conv : ConvexOn ℝ Q Ψ)
    (hΨ_lsc : LowerSemicontinuousOn Ψ Q) (hM : 0 < M) (x : E) :
    ∀ y ∈ Q,
      Ψ (bregmanMap Q f d Ψ M x) ≤
        (fderiv ℝ f x + M • (fderiv ℝ d (bregmanMap Q f d Ψ M x) - fderiv ℝ d x))
            (y - bregmanMap Q f d Ψ M x) +
          Ψ y := by
  have hT := bregmanMap_mem hQ_closed hQ_ne hd_sc hm hd_diff hΨ_conv hΨ_lsc hM (f := f) x
  have hmin := isMinOn_bregmanMap hQ_closed hQ_ne hd_sc hm hd_diff hΨ_conv hΨ_lsc hM (f := f) x
  exact bregmanMapObj_optimality_of_isMinOn hΨ_conv (hd_diff _ hT) hT hmin

/-- **Bregman lower bound at `bregmanMapVal`**: for all `y ∈ Q`,
`bregmanMapVal Q f d Ψ M x + M * D_d(y, bregmanMap Q f d Ψ M x) ≤ bregmanMapObj f d Ψ M x y`. -/
theorem bregmanMapVal_add_mul_bregmanDivergence_le {Q : Set E} {f d Ψ : E → ℝ} {m M : ℝ}
    (hQ_closed : IsClosed Q) (hQ_ne : Q.Nonempty) (hd_sc : StrongConvexOn Q m d) (hm : 0 < m)
    (hd_diff : ∀ y ∈ Q, DifferentiableAt ℝ d y) (hΨ_conv : ConvexOn ℝ Q Ψ)
    (hΨ_lsc : LowerSemicontinuousOn Ψ Q) (hM : 0 < M) (x : E) :
    ∀ y ∈ Q,
      bregmanMapVal Q f d Ψ M x + M * bregmanDivergence d y (bregmanMap Q f d Ψ M x) ≤
        bregmanMapObj f d Ψ M x y := by
  have hT := bregmanMap_mem hQ_closed hQ_ne hd_sc hm hd_diff hΨ_conv hΨ_lsc hM (f := f) x
  have hmin := isMinOn_bregmanMap hQ_closed hQ_ne hd_sc hm hd_diff hΨ_conv hΨ_lsc hM (f := f) x
  simpa only [bregmanMapVal_def] using
    bregmanMapVal_add_mul_bregmanDivergence_le_of_isMinOn hΨ_conv (hd_diff _ hT) hT hmin

end FiniteDim

end BregmanMap

section Witness

/-- **Nontrivial witness for closed-domain Bregman mappings**: on `ℝ`,
`bregmanMap Set.univ (fun _ ↦ 0) (fun z ↦ (1 / 2) * ‖z‖ ^ 2) abs 1 (1 / 2) = 0`, where `abs` is
convex and lower semicontinuous but not differentiable at `0`. -/
theorem exists_bregmanMap_nondiff_witness :
    let d : ℝ → ℝ := fun z ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2
    bregmanMap Set.univ (fun _ ↦ (0 : ℝ)) d abs 1 (1 / 2) = 0 ∧
      ¬ DifferentiableAt ℝ (abs : ℝ → ℝ) 0 := by
  let d : ℝ → ℝ := fun z ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2
  have hd_sc : StrongConvexOn (Set.univ : Set ℝ) 1 d := strongConvexOn_half_norm_sq convex_univ
  have hΨ_conv : ConvexOn ℝ Set.univ (abs : ℝ → ℝ) :=
    ⟨convex_univ, fun x _ y _ a b ha hb _ ↦ by
      simpa only [smul_eq_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb] using
        abs_add_le (a * x) (b * y)⟩
  have hmin_b : IsMinOn (bregmanMapObj (fun _ ↦ (0 : ℝ)) d abs 1 (1 / 2)) Set.univ 0 := by
    intro y _
    change bregmanMapObj (fun _ ↦ (0 : ℝ)) d abs 1 (1 / 2) 0 ≤
      bregmanMapObj (fun _ ↦ (0 : ℝ)) d abs 1 (1 / 2) y
    have hf0 : fderiv ℝ (fun _ : ℝ ↦ (0 : ℝ)) (1 / 2) = 0 := fderiv_const_apply 0
    rw [bregmanMapObj_def, bregmanMapObj_def, hf0, bregmanDivergence_half_norm_sq,
      bregmanDivergence_half_norm_sq]
    simp only [zero_apply, add_zero, zero_add, abs_zero, zero_sub, Real.norm_eq_abs, sq_abs,
      one_mul]
    rcases le_total 0 y with hy | hy
    · rw [abs_of_nonneg hy]; nlinarith
    · rw [abs_of_nonpos hy]; nlinarith
  have hb_eq : bregmanMap Set.univ (fun _ ↦ (0 : ℝ)) d abs 1 (1 / 2) = 0 :=
    bregmanMap_eq_of_isMinOn hd_sc zero_lt_one hΨ_conv zero_lt_one (mem_univ 0) hmin_b
  have hnot_diff : ¬ DifferentiableAt ℝ (abs : ℝ → ℝ) 0 := by
    intro hdiff
    have hsl := hasDerivAt_iff_tendsto_slope.mp hdiff.hasDerivAt
    have hpos : Tendsto (slope (abs : ℝ → ℝ) 0) (𝓝[>] 0) (𝓝 1) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t ht
      simp [slope_def_field, abs_of_pos ht, div_self ht.ne']
    have hneg : Tendsto (slope (abs : ℝ → ℝ) 0) (𝓝[<] 0) (𝓝 (-1)) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t ht
      simp [slope_def_field, abs_of_neg ht, neg_div, div_self ht.ne]
    have h1 := tendsto_nhds_unique (hsl.mono_left (nhdsWithin_mono 0 (fun _ h ↦ ne_of_gt h))) hpos
    have h2 := tendsto_nhds_unique (hsl.mono_left (nhdsWithin_mono 0 (fun _ h ↦ ne_of_lt h))) hneg
    linarith
  exact ⟨hb_eq, hnot_diff⟩

end Witness

end Papers.arxiv_2509_20902
