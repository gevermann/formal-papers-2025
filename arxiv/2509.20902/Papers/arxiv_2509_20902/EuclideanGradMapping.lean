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

public import Papers.arxiv_2509_20902.ClosedBregmanMap
public import Mathlib.Analysis.InnerProductSpace.Dual

/-!
# Euclidean Gradient Mappings and First-Order Optimality

This module formalizes the Euclidean gradient mapping $\mathcal{T}_M(\bar x)$, its primal and
dual residual vectors $g_M(\bar x)$ and $B g_M(\bar x)$, closed-convex existence and uniqueness in
finite dimensions, the variational optimality characterization, the descent pairing bound, norm
contraction, and the unconstrained gradient specialization.

## Main declarations

- **Euclidean gradient mapping**:
  `Papers.«arxiv-2509.20902».gradMapObj`, `Papers.«arxiv-2509.20902».gradMapObj_def`,
  `Papers.«arxiv-2509.20902».gradMapObj_self`,
  `Papers.«arxiv-2509.20902».gradMapping`, `Papers.«arxiv-2509.20902».gradMapping_def`,
  `Papers.«arxiv-2509.20902».gradMapVec`, `Papers.«arxiv-2509.20902».gradMapVec_def`,
  `Papers.«arxiv-2509.20902».gradMapDual`, `Papers.«arxiv-2509.20902».gradMapDual_def`,
  `Papers.«arxiv-2509.20902».gradMapDual_apply`,
  `Papers.«arxiv-2509.20902».norm_gradMapDual_eq`,
  `Papers.«arxiv-2509.20902».norm_gradMapDual_of_nonneg`,
  `Papers.«arxiv-2509.20902».existsUnique_isMinOn_gradMapObj`,
  `Papers.«arxiv-2509.20902».gradMapping_mem_of_exists`,
  `Papers.«arxiv-2509.20902».isMinOn_gradMapping_of_exists`,
  `Papers.«arxiv-2509.20902».gradMapping_mem`,
  `Papers.«arxiv-2509.20902».isMinOn_gradMapping`,
  `Papers.«arxiv-2509.20902».gradMapping_eq_of_isMinOn`,
  `Papers.«arxiv-2509.20902».gradMapping_optimality_inner_of_isMinOn`,
  `Papers.«arxiv-2509.20902».gradMapping_optimality_of_isMinOn`,
  `Papers.«arxiv-2509.20902».gradMapping_optimality`,
  `Papers.«arxiv-2509.20902».gradMapping_optimality_inner`,
  `Papers.«arxiv-2509.20902».inv_mul_norm_gradMapDual_sq_le_of_isMinOn`,
  `Papers.«arxiv-2509.20902».inv_mul_norm_gradMapDual_sq_le`,
  `Papers.«arxiv-2509.20902».norm_gradMapDual_le_of_isMinOn`,
  `Papers.«arxiv-2509.20902».norm_gradMapDual_le`,
  `Papers.«arxiv-2509.20902».gradMapDual_univ`,
  `Papers.«arxiv-2509.20902».norm_gradMapDual_univ`,
  `Papers.«arxiv-2509.20902».exists_gradMapping_witness`.

## Source correspondence

Read against `SelfGMArXiv.tex` (`arXiv:2509.20902v1`):
- Section 4 (`\label{sc-NonConv}`, lines 760–780):
  - `\label{def-GM}`: `gradMapObj`, `gradMapping`, `gradMapDual`, `gradMapVec`,
    `norm_gradMapDual_eq`, `existsUnique_isMinOn_gradMapObj`, `gradMapping_mem`,
    `isMinOn_gradMapping`, `gradMapping_eq_of_isMinOn`.
  - `\label{eq-OptT}`: `gradMapping_optimality`, `gradMapping_optimality_inner`.
  - `\label{eq-GMBound}` and unconstrained specialization (lines 773–780):
    `inv_mul_norm_gradMapDual_sq_le`, `norm_gradMapDual_le`, `gradMapDual_univ`,
    `norm_gradMapDual_univ`.
-/

public section

open Filter Optimization Set
open scoped InnerProductSpace Topology

namespace Papers.arxiv_2509_20902

section EuclideanGradMapping

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Quadratic model objective for the Euclidean gradient mapping:
`y ↦ f xBar + g xBar (y - xBar) + (1 / 2) * M * ‖y - xBar‖ ^ 2`. -/
noncomputable def gradMapObj (f : E → ℝ) (g : E → StrongDual ℝ E) (M : ℝ) (xBar y : E) : ℝ :=
  f xBar + g xBar (y - xBar) + (1 / 2 : ℝ) * M * ‖y - xBar‖ ^ 2

/-- Definitional unfolding of `Papers.«arxiv-2509.20902».gradMapObj`. -/
theorem gradMapObj_def (f : E → ℝ) (g : E → StrongDual ℝ E) (M : ℝ) (xBar y : E) :
    gradMapObj f g M xBar y = f xBar + g xBar (y - xBar) + (1 / 2 : ℝ) * M * ‖y - xBar‖ ^ 2 := by
  rfl

@[simp, grind =]
theorem gradMapObj_self (f : E → ℝ) (g : E → StrongDual ℝ E) (M : ℝ) (xBar : E) :
    gradMapObj f g M xBar xBar = f xBar := by
  simp [gradMapObj_def]

private lemma gradMapObj_eq_linear_add_const (f : E → ℝ) (g : E → StrongDual ℝ E)
    (M : ℝ) (xBar y : E) :
    gradMapObj f g M xBar y =
      ((g xBar - M • innerSL ℝ xBar) y + M * ((1 / 2 : ℝ) * ‖y‖ ^ 2) + 0 * (0 : E → ℝ) y) +
        (f xBar - g xBar xBar + (1 / 2 : ℝ) * M * ‖xBar‖ ^ 2) := by
  rw [gradMapObj_def]
  simp only [sub_apply, smul_apply, smul_eq_mul, innerSL_apply_apply, map_sub, zero_mul, add_zero]
  rw [norm_sub_sq_real, real_inner_comm y xBar]
  ring

private lemma isMinOn_gradMapObj_iff {Q : Set E} {f : E → ℝ} {g : E → StrongDual ℝ E}
    {M : ℝ} {xBar y : E} :
    IsMinOn (gradMapObj f g M xBar) Q y ↔
      IsMinOn (fun z ↦ (g xBar - M • innerSL ℝ xBar) z +
        M * ((1 / 2 : ℝ) * ‖z‖ ^ 2) + 0 * (0 : E → ℝ) z) Q y := by
  simp only [isMinOn_iff]
  refine forall₂_congr fun z _ ↦ ?_
  rw [gradMapObj_eq_linear_add_const f g M xBar y, gradMapObj_eq_linear_add_const f g M xBar z]
  exact add_le_add_iff_right _

/-- The Euclidean **gradient mapping** $\mathcal{T}_M(\bar x)$ over `Q`, returning a minimizer
of `gradMapObj f g M xBar` on `Q` whenever one exists and defaulting to `xBar` otherwise. -/
noncomputable def gradMapping (Q : Set E) (f : E → ℝ) (g : E → StrongDual ℝ E)
    (M : ℝ) (xBar : E) : E :=
  @dite E (∃ y ∈ Q, IsMinOn (gradMapObj f g M xBar) Q y) (Classical.propDecidable _)
    Classical.choose (fun _ ↦ xBar)

/-- Definitional unfolding of `Papers.«arxiv-2509.20902».gradMapping`. -/
theorem gradMapping_def (Q : Set E) (f : E → ℝ) (g : E → StrongDual ℝ E) (M : ℝ) (xBar : E) :
    gradMapping Q f g M xBar =
      @dite E (∃ y ∈ Q, IsMinOn (gradMapObj f g M xBar) Q y) (Classical.propDecidable _)
        Classical.choose (fun _ ↦ xBar) := by
  rfl

/-- Primal gradient mapping vector $g_M(\bar x) = M(\bar x - \mathcal{T}_M(\bar x))$. -/
noncomputable def gradMapVec (Q : Set E) (f : E → ℝ) (g : E → StrongDual ℝ E)
    (M : ℝ) (xBar : E) : E :=
  M • (xBar - gradMapping Q f g M xBar)

/-- Definitional unfolding of `Papers.«arxiv-2509.20902».gradMapVec`. -/
theorem gradMapVec_def (Q : Set E) (f : E → ℝ) (g : E → StrongDual ℝ E) (M : ℝ) (xBar : E) :
    gradMapVec Q f g M xBar = M • (xBar - gradMapping Q f g M xBar) := by
  rfl

/-- If `gradMapObj f g M xBar` attains a minimizer on `Q`, then
`gradMapping Q f g M xBar ∈ Q`. -/
theorem gradMapping_mem_of_exists {Q : Set E} {f : E → ℝ} {g : E → StrongDual ℝ E}
    {M : ℝ} {xBar : E} (h : ∃ y ∈ Q, IsMinOn (gradMapObj f g M xBar) Q y) :
    gradMapping Q f g M xBar ∈ Q := by
  rw [gradMapping_def, dite_eq_left h]
  exact (Classical.choose_spec h).1

/-- If `gradMapObj f g M xBar` attains a minimizer on `Q`, then `gradMapping Q f g M xBar`
minimizes `gradMapObj f g M xBar` on `Q`. -/
theorem isMinOn_gradMapping_of_exists {Q : Set E} {f : E → ℝ} {g : E → StrongDual ℝ E}
    {M : ℝ} {xBar : E} (h : ∃ y ∈ Q, IsMinOn (gradMapObj f g M xBar) Q y) :
    IsMinOn (gradMapObj f g M xBar) Q (gradMapping Q f g M xBar) := by
  rw [gradMapping_def, dite_eq_left h]
  exact (Classical.choose_spec h).2

/-- Uniqueness characterization of `gradMapping`: on a convex set `Q` with `0 < M`, any minimizer
`xStar ∈ Q` of `gradMapObj f g M xBar` on `Q` equals `gradMapping Q f g M xBar`. -/
theorem gradMapping_eq_of_isMinOn {Q : Set E} {f : E → ℝ} {g : E → StrongDual ℝ E}
    {M : ℝ} {xBar xStar : E} (hQ_conv : Convex ℝ Q) (hM : 0 < M) (hxStar : xStar ∈ Q)
    (hmin : IsMinOn (gradMapObj f g M xBar) Q xStar) :
    gradMapping Q f g M xBar = xStar := by
  have hex : ∃ y ∈ Q, IsMinOn (gradMapObj f g M xBar) Q y := ⟨xStar, hxStar, hmin⟩
  have hsc : StrongConvexOn Q (M * 1)
      (fun z ↦ (g xBar - M • innerSL ℝ xBar) z + M * ((1 / 2 : ℝ) * ‖z‖ ^ 2) + 0 * (0 : E → ℝ) z) :=
    strongConvexOn_linear_add_mul_add_mul (strongConvexOn_half_norm_sq hQ_conv)
      (convexOn_const 0 hQ_conv) _ le_rfl hM.le
  have hstrict : StrictConvexOn ℝ Q (gradMapObj f g M xBar) :=
    strictConvexOn_add_const (hsc.strictConvexOn (by linarith))
      (gradMapObj_eq_linear_add_const f g M xBar)
  exact eq_of_isMinOn_strictConvexOn hstrict (gradMapping_mem_of_exists hex) hxStar
    (isMinOn_gradMapping_of_exists hex) hmin

/-- Inner-product first-order optimality condition for any minimizer `T ∈ Q` of
`gradMapObj f g M xBar` on a convex set `Q`:
`0 ≤ g xBar (x - T) + M * ⟪T - xBar, x - T⟫_ℝ` for all `x ∈ Q`. -/
theorem gradMapping_optimality_inner_of_isMinOn {Q : Set E} {f : E → ℝ}
    {g : E → StrongDual ℝ E} {M : ℝ} {xBar T : E} (hQ_conv : Convex ℝ Q) (hT : T ∈ Q)
    (hmin : IsMinOn (gradMapObj f g M xBar) Q T) :
    ∀ x ∈ Q, 0 ≤ g xBar (x - T) + M * ⟪T - xBar, x - T⟫_ℝ := by
  intro x hx
  have hd_diff : DifferentiableAt ℝ (fun z : E ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2) T :=
    (hasFDerivAt_half_norm_sq T).differentiableAt
  have hopt := forall_linear_add_sub_ge_of_isMinOn_strongConvex_add le_rfl
    (convexOn_const 0 hQ_conv) hd_diff hT (isMinOn_gradMapObj_iff.mp hmin) x hx
  rw [(hasFDerivAt_half_norm_sq T).fderiv] at hopt
  simp only [zero_mul, add_zero, add_apply, sub_apply, smul_apply, smul_eq_mul,
    innerSL_apply_apply] at hopt
  rw [inner_sub_left]
  linarith

section CompleteInnerProduct

variable [CompleteSpace E]

/-- Dual gradient mapping functional
$B g_M(\bar x) = M \cdot \mathrm{toDual}(\bar x - \mathcal{T}_M(\bar x))$. -/
noncomputable def gradMapDual (Q : Set E) (f : E → ℝ) (g : E → StrongDual ℝ E)
    (M : ℝ) (xBar : E) : StrongDual ℝ E :=
  M • InnerProductSpace.toDual ℝ E (xBar - gradMapping Q f g M xBar)

/-- Definitional unfolding of `Papers.«arxiv-2509.20902».gradMapDual`. -/
theorem gradMapDual_def (Q : Set E) (f : E → ℝ) (g : E → StrongDual ℝ E) (M : ℝ) (xBar : E) :
    gradMapDual Q f g M xBar =
      M • InnerProductSpace.toDual ℝ E (xBar - gradMapping Q f g M xBar) := by
  rfl

@[simp, grind =]
theorem gradMapDual_apply (Q : Set E) (f : E → ℝ) (g : E → StrongDual ℝ E) (M : ℝ)
    (xBar y : E) :
    gradMapDual Q f g M xBar y = M * ⟪xBar - gradMapping Q f g M xBar, y⟫_ℝ := by
  rw [gradMapDual_def, smul_apply, smul_eq_mul, InnerProductSpace.toDual_apply_apply]

/-- Dual-norm isometry identity `‖gradMapDual Q f g M xBar‖ = ‖gradMapVec Q f g M xBar‖`. -/
theorem norm_gradMapDual_eq (Q : Set E) (f : E → ℝ) (g : E → StrongDual ℝ E) (M : ℝ)
    (xBar : E) :
    ‖gradMapDual Q f g M xBar‖ = ‖gradMapVec Q f g M xBar‖ := by
  rw [gradMapDual_def, gradMapVec_def, norm_smul, norm_smul,
    (InnerProductSpace.toDual ℝ E).norm_map]

/-- Formula for `‖gradMapDual Q f g M xBar‖` when `0 ≤ M`. -/
theorem norm_gradMapDual_of_nonneg {Q : Set E} {f : E → ℝ} {g : E → StrongDual ℝ E}
    {M : ℝ} (hM : 0 ≤ M) (xBar : E) :
    ‖gradMapDual Q f g M xBar‖ = M * ‖xBar - gradMapping Q f g M xBar‖ := by
  rw [gradMapDual_def, norm_smul, Real.norm_of_nonneg hM, (InnerProductSpace.toDual ℝ E).norm_map]

/-- First-order optimality condition (`eq-OptT`) at any minimizer `T ∈ Q` of
`gradMapObj f g M xBar` on a convex set `Q`:
`0 ≤ (g xBar + M • InnerProductSpace.toDual ℝ E (T - xBar)) (x - T)` for all `x ∈ Q`. -/
theorem gradMapping_optimality_of_isMinOn {Q : Set E} {f : E → ℝ} {g : E → StrongDual ℝ E}
    {M : ℝ} {xBar T : E} (hQ_conv : Convex ℝ Q) (hT : T ∈ Q)
    (hmin : IsMinOn (gradMapObj f g M xBar) Q T) :
    ∀ x ∈ Q, 0 ≤ (g xBar + M • InnerProductSpace.toDual ℝ E (T - xBar)) (x - T) := by
  intro x hx
  have hinner := gradMapping_optimality_inner_of_isMinOn hQ_conv hT hmin x hx
  simpa only [add_apply, smul_apply, smul_eq_mul, InnerProductSpace.toDual_apply_apply] using hinner

/-- Descent pairing bound (`eq-GMBound`) at a minimizer `T ∈ Q` of `gradMapObj f g M xBar`
when `xBar ∈ Q` and `0 < M`:
`(1 / M) * ‖M • toDual (xBar - T)‖ ^ 2 ≤ g xBar (xBar - T)`. -/
theorem inv_mul_norm_gradMapDual_sq_le_of_isMinOn {Q : Set E} {f : E → ℝ}
    {g : E → StrongDual ℝ E} {M : ℝ} {xBar : E} (hQ_conv : Convex ℝ Q) (hxBar : xBar ∈ Q)
    (hM : 0 < M) (hT : gradMapping Q f g M xBar ∈ Q)
    (hmin : IsMinOn (gradMapObj f g M xBar) Q (gradMapping Q f g M xBar)) :
    (1 / M) * ‖gradMapDual Q f g M xBar‖ ^ 2 ≤ g xBar (xBar - gradMapping Q f g M xBar) := by
  have hopt := gradMapping_optimality_of_isMinOn hQ_conv hT hmin xBar hxBar
  simp only [add_apply, smul_apply, smul_eq_mul, InnerProductSpace.toDual_apply_apply] at hopt
  have hsub : gradMapping Q f g M xBar - xBar = -(xBar - gradMapping Q f g M xBar) := by abel
  rw [hsub, inner_neg_left, real_inner_self_eq_norm_sq] at hopt
  rw [norm_gradMapDual_of_nonneg hM.le]
  have hM0 : M ≠ 0 := hM.ne'
  have hlhs : (1 / M) * (M * ‖xBar - gradMapping Q f g M xBar‖) ^ 2 =
      M * ‖xBar - gradMapping Q f g M xBar‖ ^ 2 := by
    field_simp [hM0]
  linarith

/-- Norm contraction `‖gradMapDual Q f g M xBar‖ ≤ ‖g xBar‖` at a minimizer of
`gradMapObj f g M xBar` when `xBar ∈ Q` and `0 < M`. -/
theorem norm_gradMapDual_le_of_isMinOn {Q : Set E} {f : E → ℝ} {g : E → StrongDual ℝ E}
    {M : ℝ} {xBar : E} (hQ_conv : Convex ℝ Q) (hxBar : xBar ∈ Q) (hM : 0 < M)
    (hT : gradMapping Q f g M xBar ∈ Q)
    (hmin : IsMinOn (gradMapObj f g M xBar) Q (gradMapping Q f g M xBar)) :
    ‖gradMapDual Q f g M xBar‖ ≤ ‖g xBar‖ := by
  have hsq := inv_mul_norm_gradMapDual_sq_le_of_isMinOn hQ_conv hxBar hM hT hmin
  have hnorm := norm_gradMapDual_of_nonneg (Q := Q) (f := f) (g := g) hM.le xBar
  have hcs : g xBar (xBar - gradMapping Q f g M xBar) ≤
      ‖g xBar‖ * ‖xBar - gradMapping Q f g M xBar‖ :=
    (le_abs_self _).trans <| by
      simpa [Real.norm_eq_abs] using (g xBar).le_opNorm (xBar - gradMapping Q f g M xBar)
  by_cases h0 : ‖xBar - gradMapping Q f g M xBar‖ = 0
  · rw [hnorm, h0, mul_zero]
    exact norm_nonneg _
  · have hpos : 0 < ‖xBar - gradMapping Q f g M xBar‖ :=
      lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
    have heq : (1 / M) * ‖gradMapDual Q f g M xBar‖ ^ 2 =
        M * ‖xBar - gradMapping Q f g M xBar‖ ^ 2 := by
      rw [hnorm]; field_simp [hM.ne']
    rw [hnorm]
    exact le_of_mul_le_mul_right (by nlinarith :
      (M * ‖xBar - gradMapping Q f g M xBar‖) * ‖xBar - gradMapping Q f g M xBar‖ ≤
        ‖g xBar‖ * ‖xBar - gradMapping Q f g M xBar‖) hpos

/-- Unconstrained specialization (`Q = Set.univ`): for `0 < M`,
`gradMapDual Set.univ f g M xBar = g xBar`. -/
theorem gradMapDual_univ (f : E → ℝ) (g : E → StrongDual ℝ E) {M : ℝ} (hM : 0 < M)
    (xBar : E) : gradMapDual Set.univ f g M xBar = g xBar := by
  let u : E := (InnerProductSpace.toDual ℝ E).symm (g xBar)
  let xStar : E := xBar - M⁻¹ • u
  have hcomp : ∀ y : E,
      gradMapObj f g M xBar y =
        f xBar + (1 / 2 : ℝ) * M * ‖y - xStar‖ ^ 2 - (1 / 2 : ℝ) * M⁻¹ * ‖u‖ ^ 2 := by
    intro y
    have hgy : g xBar (y - xBar) = ⟪y - xBar, u⟫_ℝ := by
      rw [real_inner_comm]
      exact (InnerProductSpace.toDual_symm_apply (𝕜 := ℝ) (x := y - xBar) (y := g xBar)).symm
    have hdiff : y - xStar = (y - xBar) + M⁻¹ • u := by simp [xStar]; abel
    rw [gradMapObj_def, hgy, hdiff, norm_add_sq_real, inner_smul_right, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr hM.le), mul_pow]
    field_simp [hM.ne']; ring
  have hmin : IsMinOn (gradMapObj f g M xBar) Set.univ xStar := fun y _ ↦ by
    change gradMapObj f g M xBar xStar ≤ gradMapObj f g M xBar y
    rw [hcomp xStar, hcomp y, sub_self, norm_zero, zero_pow two_ne_zero, mul_zero, add_zero]
    have hnn : 0 ≤ (1 / 2 : ℝ) * M * ‖y - xStar‖ ^ 2 := by positivity
    linarith
  have heq : gradMapping Set.univ f g M xBar = xStar :=
    gradMapping_eq_of_isMinOn convex_univ hM (mem_univ xStar) hmin
  rw [gradMapDual_def, heq, show xBar - xStar = M⁻¹ • u by simp [xStar], map_smul, smul_smul,
    mul_inv_cancel₀ hM.ne', one_smul]
  exact (InnerProductSpace.toDual ℝ E).apply_symm_apply (g xBar)

/-- Unconstrained dual-norm specialization: for `0 < M`,
`‖gradMapDual Set.univ f g M xBar‖ = ‖g xBar‖`. -/
theorem norm_gradMapDual_univ (f : E → ℝ) (g : E → StrongDual ℝ E) {M : ℝ} (hM : 0 < M)
    (xBar : E) :
    ‖gradMapDual Set.univ f g M xBar‖ = ‖g xBar‖ := by
  rw [gradMapDual_univ f g hM xBar]

end CompleteInnerProduct

section FiniteDimGradMapping

variable [FiniteDimensional ℝ E]

/-- **Existence and uniqueness of the Euclidean gradient mapping** $\mathcal{T}_M(\bar x)$:
for a closed convex nonempty set `Q` in a finite-dimensional real inner product space and `0 < M`,
`gradMapObj f g M xBar` attains a unique minimizer on `Q`. -/
theorem existsUnique_isMinOn_gradMapObj {Q : Set E} {f : E → ℝ} {g : E → StrongDual ℝ E}
    {M : ℝ} (hQ_closed : IsClosed Q) (hQ_conv : Convex ℝ Q) (hQ_ne : Q.Nonempty) (hM : 0 < M)
    (xBar : E) :
    ∃! T, T ∈ Q ∧ IsMinOn (gradMapObj f g M xBar) Q T := by
  have hd_sc : StrongConvexOn Q 1 (fun z : E ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2) :=
    strongConvexOn_half_norm_sq hQ_conv
  have hd_diff : ∀ z ∈ Q, DifferentiableAt ℝ (fun y : E ↦ (1 / 2 : ℝ) * ‖y‖ ^ 2) z :=
    fun z _ ↦ (hasFDerivAt_half_norm_sq z).differentiableAt
  obtain ⟨T, ⟨hT, hmin⟩, huniq⟩ := existsUnique_isMinOn_closed_strongConvex_add_lsc
    hQ_closed hQ_ne hd_sc zero_lt_one hd_diff (convexOn_const 0 hQ_conv)
    continuousOn_const.lowerSemicontinuousOn (g xBar - M • innerSL ℝ xBar) le_rfl hM
  refine ⟨T, ⟨hT, isMinOn_gradMapObj_iff.mpr hmin⟩, fun y ⟨hy, hmin_y⟩ ↦ ?_⟩
  exact huniq y ⟨hy, isMinOn_gradMapObj_iff.mp hmin_y⟩

/-- Feasibility of `gradMapping Q f g M xBar` in `Q`. -/
theorem gradMapping_mem {Q : Set E} {f : E → ℝ} {g : E → StrongDual ℝ E} {M : ℝ}
    (hQ_closed : IsClosed Q) (hQ_conv : Convex ℝ Q) (hQ_ne : Q.Nonempty) (hM : 0 < M)
    (xBar : E) :
    gradMapping Q f g M xBar ∈ Q :=
  gradMapping_mem_of_exists
    (existsUnique_isMinOn_gradMapObj hQ_closed hQ_conv hQ_ne hM (f := f) (g := g) xBar).exists

/-- Optimality of `gradMapping Q f g M xBar` for `gradMapObj f g M xBar` on `Q`. -/
theorem isMinOn_gradMapping {Q : Set E} {f : E → ℝ} {g : E → StrongDual ℝ E} {M : ℝ}
    (hQ_closed : IsClosed Q) (hQ_conv : Convex ℝ Q) (hQ_ne : Q.Nonempty) (hM : 0 < M)
    (xBar : E) :
    IsMinOn (gradMapObj f g M xBar) Q (gradMapping Q f g M xBar) :=
  isMinOn_gradMapping_of_exists
    (existsUnique_isMinOn_gradMapObj hQ_closed hQ_conv hQ_ne hM (f := f) (g := g) xBar).exists

/-- **First-order optimality condition (`eq-OptT`)** for `T = gradMapping Q f g M xBar`:
`0 ≤ (g xBar + M • InnerProductSpace.toDual ℝ E (T - xBar)) (x - T)` for all `x ∈ Q`. -/
theorem gradMapping_optimality {Q : Set E} {f : E → ℝ} {g : E → StrongDual ℝ E} {M : ℝ}
    (hQ_closed : IsClosed Q) (hQ_conv : Convex ℝ Q) (hQ_ne : Q.Nonempty) (hM : 0 < M)
    (xBar : E) :
    ∀ x ∈ Q,
      0 ≤ (g xBar + M • InnerProductSpace.toDual ℝ E (gradMapping Q f g M xBar - xBar))
        (x - gradMapping Q f g M xBar) :=
  gradMapping_optimality_of_isMinOn hQ_conv
    (gradMapping_mem hQ_closed hQ_conv hQ_ne hM xBar)
    (isMinOn_gradMapping hQ_closed hQ_conv hQ_ne hM xBar)

/-- **Inner-product first-order optimality condition (`eq-OptT`)** for
`T = gradMapping Q f g M xBar`:
`0 ≤ g xBar (x - T) + M * ⟪T - xBar, x - T⟫_ℝ` for all `x ∈ Q`. -/
theorem gradMapping_optimality_inner {Q : Set E} {f : E → ℝ} {g : E → StrongDual ℝ E} {M : ℝ}
    (hQ_closed : IsClosed Q) (hQ_conv : Convex ℝ Q) (hQ_ne : Q.Nonempty) (hM : 0 < M)
    (xBar : E) :
    ∀ x ∈ Q,
      0 ≤ g xBar (x - gradMapping Q f g M xBar) +
        M * ⟪gradMapping Q f g M xBar - xBar, x - gradMapping Q f g M xBar⟫_ℝ :=
  gradMapping_optimality_inner_of_isMinOn hQ_conv
    (gradMapping_mem hQ_closed hQ_conv hQ_ne hM xBar)
    (isMinOn_gradMapping hQ_closed hQ_conv hQ_ne hM xBar)

/-- **Gradient-mapping descent pairing bound (`eq-GMBound`)**: for `xBar ∈ Q` and `0 < M`,
`(1 / M) * ‖gradMapDual Q f g M xBar‖ ^ 2 ≤ g xBar (xBar - gradMapping Q f g M xBar)`. -/
theorem inv_mul_norm_gradMapDual_sq_le {Q : Set E} {f : E → ℝ} {g : E → StrongDual ℝ E}
    {M : ℝ} (hQ_closed : IsClosed Q) (hQ_conv : Convex ℝ Q) {xBar : E} (hxBar : xBar ∈ Q)
    (hM : 0 < M) :
    (1 / M) * ‖gradMapDual Q f g M xBar‖ ^ 2 ≤ g xBar (xBar - gradMapping Q f g M xBar) :=
  inv_mul_norm_gradMapDual_sq_le_of_isMinOn hQ_conv hxBar hM
    (gradMapping_mem hQ_closed hQ_conv ⟨xBar, hxBar⟩ hM xBar)
    (isMinOn_gradMapping hQ_closed hQ_conv ⟨xBar, hxBar⟩ hM xBar)

/-- **Dual-norm bound on the gradient mapping**: for `xBar ∈ Q` and `0 < M`,
`‖gradMapDual Q f g M xBar‖ ≤ ‖g xBar‖`. -/
theorem norm_gradMapDual_le {Q : Set E} {f : E → ℝ} {g : E → StrongDual ℝ E} {M : ℝ}
    (hQ_closed : IsClosed Q) (hQ_conv : Convex ℝ Q) {xBar : E} (hxBar : xBar ∈ Q) (hM : 0 < M) :
    ‖gradMapDual Q f g M xBar‖ ≤ ‖g xBar‖ :=
  norm_gradMapDual_le_of_isMinOn hQ_conv hxBar hM
    (gradMapping_mem hQ_closed hQ_conv ⟨xBar, hxBar⟩ hM xBar)
    (isMinOn_gradMapping hQ_closed hQ_conv ⟨xBar, hxBar⟩ hM xBar)

end FiniteDimGradMapping

end EuclideanGradMapping

section Witness

/-- **Nontrivial witness for the Euclidean gradient mapping**: on `Q = Set.Ici (0 : ℝ)`,
`gradMapping Q id (fun _ ↦ ContinuousLinearMap.id ℝ ℝ) 1 (1 / 2) = 0` attains a boundary
minimizer with strict dual-norm contraction `‖gradMapDual Q id g 1 (1 / 2)‖ < ‖g (1 / 2)‖`. -/
theorem exists_gradMapping_witness :
    let g : ℝ → StrongDual ℝ ℝ := fun _ ↦ ContinuousLinearMap.id ℝ ℝ
    gradMapping (Set.Ici (0 : ℝ)) id g 1 (1 / 2) = 0 ∧
      ‖gradMapDual (Set.Ici (0 : ℝ)) id g 1 (1 / 2)‖ < ‖g (1 / 2)‖ := by
  let g : ℝ → StrongDual ℝ ℝ := fun _ ↦ ContinuousLinearMap.id ℝ ℝ
  have hmin_g : IsMinOn (gradMapObj id g 1 (1 / 2)) (Set.Ici (0 : ℝ)) 0 := by
    intro y hy
    change gradMapObj id g 1 (1 / 2) 0 ≤ gradMapObj id g 1 (1 / 2) y
    rw [gradMapObj_def, gradMapObj_def]
    simp only [g, id_eq, ContinuousLinearMap.coe_id', Real.norm_eq_abs, sq_abs]
    have hy0 : (0 : ℝ) ≤ y := hy
    nlinarith
  have hg_eq : gradMapping (Set.Ici (0 : ℝ)) id g 1 (1 / 2) = 0 :=
    gradMapping_eq_of_isMinOn (convex_Ici 0) zero_lt_one (mem_Ici.mpr le_rfl) hmin_g
  have hnorm_lt : ‖gradMapDual (Set.Ici (0 : ℝ)) id g 1 (1 / 2)‖ < ‖g (1 / 2)‖ := by
    rw [norm_gradMapDual_of_nonneg zero_le_one, hg_eq, sub_zero, one_mul, Real.norm_eq_abs,
      abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    have hid : ‖ContinuousLinearMap.id ℝ ℝ‖ = 1 := ContinuousLinearMap.norm_id
    dsimp only [g]
    rw [hid]
    norm_num
  exact ⟨hg_eq, hnorm_lt⟩

end Witness

end Papers.arxiv_2509_20902
