module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alan Bonomi, Francesco Banelli, Antonio
   Terpin, "Particle Image Velocimetry Refinement via Consensus ADMM for Active Fluid Control",
   arXiv:2512.11695 (v3), https://arxiv.org/abs/2512.11695. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.Adam
public import Papers.arxiv_2512_11695.RegularizationOps

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Consensus Global Update and Adam Solver for PIV Refinement

Consensus ADMM global-update objective `globalUpdateObj`, its exact Fréchet gradient,
`L`-smoothness, `(N * ρ)`-strong convexity, gradient monotonicity and coercivity bounds,
closed-form positive-definite linear-system inversion (`globalUpdateEquiv`), unique global
minimizer characterization, the inner `K₂`-step Adam global-update solver (`globalUpdateAdam`,
`globalUpdateAdam_paper`), and a concrete `3 × 3` grid benchmark witness from *Particle Image
Velocimetry Refinement via Consensus ADMM for Active Fluid Control* (`arXiv:2512.11695v3`).
Spatial finite-difference, convolution, divergence, and regularization operators are imported and
re-exported from `Papers.arxiv_2512_11695.RegularizationOps`.

## Main declarations

- **Global-update objective and parallel-axis identity**:
  `Papers.arxiv_2512_11695.globalUpdateObj`, `Papers.arxiv_2512_11695.globalUpdateObj_nonneg`,
  `Papers.arxiv_2512_11695.globalUpdateObj_sum_eq`.
- **Gradients, smoothness, strong convexity, and closed-form linear solve**:
  `Papers.arxiv_2512_11695.globalUpdateGrad`, `Papers.arxiv_2512_11695.globalUpdateLip`,
  `Papers.arxiv_2512_11695.strongConvexOn_globalUpdateObj`,
  `Papers.arxiv_2512_11695.hasLipschitzGrad_globalUpdateObj`,
  `Papers.arxiv_2512_11695.continuous_globalUpdateObj`,
  `Papers.arxiv_2512_11695.strongConvexOn_le_globalUpdateLip`,
  `Papers.arxiv_2512_11695.mul_norm_sq_le_inner_globalUpdateGrad_sub`,
  `Papers.arxiv_2512_11695.mul_norm_le_norm_globalUpdateGrad_sub`,
  `Papers.arxiv_2512_11695.isMinOn_globalUpdateObj_iff_grad_eq_zero`,
  `Papers.arxiv_2512_11695.quadratic_growth_globalUpdateObj`,
  `Papers.arxiv_2512_11695.existsUnique_isMinOn_globalUpdateObj`,
  `Papers.arxiv_2512_11695.existsUnique_globalUpdateGrad_eq_zero`,
  `Papers.arxiv_2512_11695.globalUpdateLinOp`,
  `Papers.arxiv_2512_11695.mul_norm_sq_le_inner_globalUpdateLinOp`,
  `Papers.arxiv_2512_11695.globalUpdateEquiv`,
  `Papers.arxiv_2512_11695.isMinOn_globalUpdateObj_iff_eq_linear_solve`.
- **Adam global update**: `Papers.arxiv_2512_11695.globalUpdateAdamParams`,
  `Papers.arxiv_2512_11695.globalUpdateAdamParams_isAdmissible`,
  `Papers.arxiv_2512_11695.globalUpdateAdamParams_default`,
  `Papers.arxiv_2512_11695.globalUpdateAdamParams_paper`,
  `Papers.arxiv_2512_11695.globalUpdateAdam`,
  `Papers.arxiv_2512_11695.globalUpdateAdam_paper`,
  `Papers.arxiv_2512_11695.globalUpdateAdam_fixed_of_isMinOn`,
  `Papers.arxiv_2512_11695.abs_globalUpdateAdam_first_step_lt`,
  `Papers.arxiv_2512_11695.abs_globalUpdateAdam_step_le_of_bounded`.
- **Benchmark witness**: `Papers.arxiv_2512_11695.pivReg_and_globalUpdate_grid3x3_witness`.

## Source correspondence

Anchored to `sections/method.tex` (`arXiv:2512.11695v3`):

- `sections/method.tex` (`eq:global-update`, L62--65): `globalUpdateObj`, `globalUpdateObj_sum_eq`.
- `sections/method.tex` (`\label{algo:global_update}`, L178--192): `globalUpdateLinOp`,
  `globalUpdateEquiv`, `isMinOn_globalUpdateObj_iff_eq_linear_solve`, `globalUpdateGrad`,
  `globalUpdateAdamParams`, `globalUpdateAdamParams_paper`, `globalUpdateAdam`,
  `globalUpdateAdam_paper`, `globalUpdateAdam_fixed_of_isMinOn`,
  `abs_globalUpdateAdam_first_step_lt`, `abs_globalUpdateAdam_step_le_of_bounded`.
-/

public section

open scoped InnerProductSpace

namespace Papers.arxiv_2512_11695

/-! ### Consensus global-update objective -/

section GlobalUpdateObjective

/-- Consensus ADMM global-update objective `g(z) + (N * ρ / 2) * ‖z - target‖₂²`. -/
noncomputable def globalUpdateObj {H W : ℕ} (N : ℕ) (ρ lamS lamAcc lamDiv : ℝ)
    (K : Fin 3 × Fin 3 → ℝ) (target z : FlowField (Grid H W)) : ℝ :=
  pivReg lamS lamAcc lamDiv K z + ((N : ℝ) * ρ / 2) * ‖z - target‖ ^ 2

/-- Definitional unfolding of `globalUpdateObj`. -/
theorem globalUpdateObj_def {H W : ℕ} (N : ℕ) (ρ lamS lamAcc lamDiv : ℝ)
    (K : Fin 3 × Fin 3 → ℝ) (target z : FlowField (Grid H W)) :
    globalUpdateObj N ρ lamS lamAcc lamDiv K target z =
      pivReg lamS lamAcc lamDiv K z + ((N : ℝ) * ρ / 2) * ‖z - target‖ ^ 2 := by rfl

/-- Nonnegativity of `globalUpdateObj` when `ρ, λ_s, λ_curv, λ_div ≥ 0`. -/
theorem globalUpdateObj_nonneg {H W : ℕ} (N : ℕ) {ρ lamS lamAcc lamDiv : ℝ} (hρ : 0 ≤ ρ)
    (hS : 0 ≤ lamS) (hAcc : 0 ≤ lamAcc) (hDiv : 0 ≤ lamDiv) (K : Fin 3 × Fin 3 → ℝ)
    (target z : FlowField (Grid H W)) :
    0 ≤ globalUpdateObj N ρ lamS lamAcc lamDiv K target z := by
  rw [globalUpdateObj_def]
  exact add_nonneg (pivReg_nonneg hS hAcc hDiv K z) (by positivity)

/-- Exact parallel-axis decomposition relating the multi-agent sum formulation of the ADMM global
subproblem to `globalUpdateObj` at the empirical average target `target = N⁻¹ • ∑ j, (x j + y j)`
for `0 < N`. -/
theorem globalUpdateObj_sum_eq {H W : ℕ} {N : ℕ} (hN : 0 < N) (ρ lamS lamAcc lamDiv : ℝ)
    (K : Fin 3 × Fin 3 → ℝ) (x y : Fin N → FlowField (Grid H W)) (z : FlowField (Grid H W)) :
    let target : FlowField (Grid H W) := (N : ℝ)⁻¹ • ∑ j : Fin N, (x j + y j)
    pivReg lamS lamAcc lamDiv K z + (ρ / 2) * ∑ j : Fin N, ‖z - x j - y j‖ ^ 2 =
      globalUpdateObj N ρ lamS lamAcc lamDiv K target z +
        (ρ / 2) * ∑ j : Fin N, ‖(x j + y j) - target‖ ^ 2 := by
  intro target
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hsum_zero : ∑ j : Fin N, ((x j + y j) - target) = 0 := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      ← Nat.cast_smul_eq_nsmul ℝ N target]
    simp [target, smul_smul, mul_inv_cancel₀ hN0]
  have hdecomp : ∑ j : Fin N, ‖z - x j - y j‖ ^ 2 =
      (N : ℝ) * ‖z - target‖ ^ 2 + ∑ j : Fin N, ‖(x j + y j) - target‖ ^ 2 := by
    calc
      ∑ j : Fin N, ‖z - x j - y j‖ ^ 2
        = ∑ j : Fin N, ‖(z - target) - ((x j + y j) - target)‖ ^ 2 := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          congr 1; abel_nf
      _ = ∑ j : Fin N,
            (‖z - target‖ ^ 2 - 2 * ⟪z - target, (x j + y j) - target⟫_ℝ +
              ‖(x j + y j) - target‖ ^ 2) := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          exact norm_sub_sq_real (z - target) ((x j + y j) - target)
      _ = (∑ _j : Fin N, ‖z - target‖ ^ 2) -
            2 * ⟪z - target, ∑ j : Fin N, ((x j + y j) - target)⟫_ℝ +
            ∑ j : Fin N, ‖(x j + y j) - target‖ ^ 2 := by
          simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
            ← inner_sum]
      _ = (N : ℝ) * ‖z - target‖ ^ 2 + ∑ j : Fin N, ‖(x j + y j) - target‖ ^ 2 := by
          rw [hsum_zero, inner_zero_right, mul_zero, sub_zero, Finset.sum_const,
            Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [globalUpdateObj_def, hdecomp]
  ring

end GlobalUpdateObjective

/-! ### Strong convexity, `L`-smoothness, unique minimizer, and closed-form linear solve -/

section SmoothnessAndWellPosedness

private lemma hasLipschitzGrad_add {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {L₁ L₂ : ℝ} {f₁ f₂ : E → ℝ} {g₁ g₂ : E → E}
    (h₁ : TauCeti.HasLipschitzGrad L₁ f₁ g₁) (h₂ : TauCeti.HasLipschitzGrad L₂ f₂ g₂) :
    TauCeti.HasLipschitzGrad (L₁ + L₂) (fun x ↦ f₁ x + f₂ x) (fun x ↦ g₁ x + g₂ x) := by
  refine ⟨add_nonneg h₁.nonneg h₂.nonneg, fun x ↦ ?_, fun x y ↦ ?_⟩
  · have hd := (h₁.hasFDerivAt x).add (h₂.hasFDerivAt x)
    refine hd.congr_fderiv ?_
    ext v
    simp
  · have hsub : (g₁ x + g₂ x) - (g₁ y + g₂ y) = (g₁ x - g₁ y) + (g₂ x - g₂ y) := by abel
    rw [hsub]
    calc
      ‖(g₁ x - g₁ y) + (g₂ x - g₂ y)‖ ≤ ‖g₁ x - g₁ y‖ + ‖g₂ x - g₂ y‖ := norm_add_le _ _
      _ ≤ L₁ * ‖x - y‖ + L₂ * ‖x - y‖ := add_le_add (h₁.lipschitz x y) (h₂.lipschitz x y)
      _ = (L₁ + L₂) * ‖x - y‖ := by ring

/-- Exact gradient of `globalUpdateObj`. -/
noncomputable def globalUpdateGrad {H W : ℕ} (N : ℕ) (ρ lamS lamAcc lamDiv : ℝ)
    (K : Fin 3 × Fin 3 → ℝ) (target z : FlowField (Grid H W)) : FlowField (Grid H W) :=
  pivRegGrad lamS lamAcc lamDiv K z + ((N : ℝ) * ρ) • (z - target)

/-- Definitional unfolding of `globalUpdateGrad`. -/
theorem globalUpdateGrad_def {H W : ℕ} (N : ℕ) (ρ lamS lamAcc lamDiv : ℝ)
    (K : Fin 3 × Fin 3 → ℝ) (target z : FlowField (Grid H W)) :
    globalUpdateGrad N ρ lamS lamAcc lamDiv K target z =
      pivRegGrad lamS lamAcc lamDiv K z + ((N : ℝ) * ρ) • (z - target) := by rfl

/-- Gradient Lipschitz constant of `globalUpdateObj`. -/
noncomputable def globalUpdateLip (H W N : ℕ) (ρ lamS lamAcc lamDiv : ℝ)
    (K : Fin 3 × Fin 3 → ℝ) : ℝ :=
  pivRegLip H W lamS lamAcc lamDiv K + (N : ℝ) * ρ

/-- Definitional unfolding of `globalUpdateLip`. -/
theorem globalUpdateLip_def (H W N : ℕ) (ρ lamS lamAcc lamDiv : ℝ)
    (K : Fin 3 × Fin 3 → ℝ) :
    globalUpdateLip H W N ρ lamS lamAcc lamDiv K =
      pivRegLip H W lamS lamAcc lamDiv K + (N : ℝ) * ρ := by rfl

private lemma strongConvexOn_prox_term {H W : ℕ} (N : ℕ) (ρ : ℝ)
    (target : FlowField (Grid H W)) :
    StrongConvexOn Set.univ ((N : ℝ) * ρ)
      (fun z : FlowField (Grid H W) ↦ ((N : ℝ) * ρ / 2) * ‖z - target‖ ^ 2) := by
  rw [strongConvexOn_iff_convex]
  have hshift : (fun z : FlowField (Grid H W) ↦
      ((N : ℝ) * ρ / 2) * ‖z - target‖ ^ 2 - ((N : ℝ) * ρ) / 2 * ‖z‖ ^ 2) =
      fun z ↦ ((N : ℝ) * ρ / 2) * ‖target‖ ^ 2 - ((N : ℝ) * ρ) * ⟪z, target⟫_ℝ := by
    ext z
    rw [norm_sub_sq_real]
    ring
  rw [hshift]
  refine ⟨convex_univ, fun x _ y _ a b _ _ hab ↦ ?_⟩
  simp only [smul_eq_mul, inner_add_left, real_inner_smul_left]
  calc
    (N : ℝ) * ρ / 2 * ‖target‖ ^ 2 -
        (N : ℝ) * ρ * (a * ⟪x, target⟫_ℝ + b * ⟪y, target⟫_ℝ)
      = a * ((N : ℝ) * ρ / 2 * ‖target‖ ^ 2 - (N : ℝ) * ρ * ⟪x, target⟫_ℝ) +
          b * ((N : ℝ) * ρ / 2 * ‖target‖ ^ 2 - (N : ℝ) * ρ * ⟪y, target⟫_ℝ) := by
        linear_combination (-(N : ℝ) * ρ / 2 * ‖target‖ ^ 2) * hab
    _ ≤ _ := le_rfl

/-- `(N * ρ)`-strong convexity of `globalUpdateObj` on `Set.univ` when `λ_s, λ_curv, λ_div ≥ 0`. -/
theorem strongConvexOn_globalUpdateObj {H W : ℕ} (N : ℕ) (ρ : ℝ) {lamS lamAcc lamDiv : ℝ}
    (hS : 0 ≤ lamS) (hAcc : 0 ≤ lamAcc) (hDiv : 0 ≤ lamDiv) (K : Fin 3 × Fin 3 → ℝ)
    (target : FlowField (Grid H W)) :
    StrongConvexOn Set.univ ((N : ℝ) * ρ)
      (globalUpdateObj N ρ lamS lamAcc lamDiv K target) := by
  rw [strongConvexOn_iff_convex]
  have hprox := strongConvexOn_iff_convex.1 (strongConvexOn_prox_term N ρ target)
  have hsplit : (fun z : FlowField (Grid H W) ↦
      globalUpdateObj N ρ lamS lamAcc lamDiv K target z - ((N : ℝ) * ρ) / 2 * ‖z‖ ^ 2) =
      fun z ↦ pivReg lamS lamAcc lamDiv K z +
        (((N : ℝ) * ρ / 2) * ‖z - target‖ ^ 2 - ((N : ℝ) * ρ) / 2 * ‖z‖ ^ 2) := by
    ext z
    simp [globalUpdateObj_def]
    ring
  rw [hsplit]
  exact (convexOn_pivReg H W hS hAcc hDiv K).add hprox

private lemma hasLipschitzGrad_prox_term {H W : ℕ} (N : ℕ) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (target : FlowField (Grid H W)) :
    TauCeti.HasLipschitzGrad ((N : ℝ) * ρ)
      (fun z : FlowField (Grid H W) ↦ ((N : ℝ) * ρ / 2) * ‖z - target‖ ^ 2)
      (fun z : FlowField (Grid H W) ↦ ((N : ℝ) * ρ) • (z - target)) := by
  have hτ : 0 ≤ (N : ℝ) * ρ := mul_nonneg (Nat.cast_nonneg N) hρ
  refine ⟨hτ, fun z ↦ ?_, fun x y ↦ ?_⟩
  · have hsub : HasFDerivAt (fun w : FlowField (Grid H W) ↦ w - target)
        (ContinuousLinearMap.id ℝ (FlowField (Grid H W))) z :=
      ((hasFDerivAt_id (𝕜 := ℝ) z).sub (hasFDerivAt_const target z)).congr_fderiv (by simp)
    have hnorm := hsub.norm_sq.const_smul ((N : ℝ) * ρ / 2)
    refine hnorm.congr_fderiv ?_
    ext v
    simp only [smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
      innerSL_apply_apply, nsmul_eq_mul, Nat.cast_ofNat, smul_eq_mul, real_inner_smul_left]
    ring
  · have heq : ((N : ℝ) * ρ) • (x - target) - ((N : ℝ) * ρ) • (y - target) =
        ((N : ℝ) * ρ) • (x - y) := by
      rw [← smul_sub]
      congr 1
      abel
    rw [heq, norm_smul, Real.norm_of_nonneg hτ]

/-- `L`-smoothness of `globalUpdateObj` with gradient `globalUpdateGrad` when
`ρ, λ_s, λ_curv, λ_div ≥ 0`. -/
theorem hasLipschitzGrad_globalUpdateObj {H W : ℕ} (N : ℕ) {ρ lamS lamAcc lamDiv : ℝ}
    (hρ : 0 ≤ ρ) (hS : 0 ≤ lamS) (hAcc : 0 ≤ lamAcc) (hDiv : 0 ≤ lamDiv)
    (K : Fin 3 × Fin 3 → ℝ) (target : FlowField (Grid H W)) :
    TauCeti.HasLipschitzGrad (globalUpdateLip H W N ρ lamS lamAcc lamDiv K)
      (globalUpdateObj N ρ lamS lamAcc lamDiv K target)
      (globalUpdateGrad N ρ lamS lamAcc lamDiv K target) :=
  hasLipschitzGrad_add (hasLipschitzGrad_pivReg H W hS hAcc hDiv K)
    (hasLipschitzGrad_prox_term N hρ target)

/-- Continuity of `globalUpdateObj` for all parameters. -/
theorem continuous_globalUpdateObj {H W : ℕ} (N : ℕ) (ρ lamS lamAcc lamDiv : ℝ)
    (K : Fin 3 × Fin 3 → ℝ) (target : FlowField (Grid H W)) :
    Continuous (globalUpdateObj N ρ lamS lamAcc lamDiv K target) := by
  have hpiv := continuous_pivReg H W lamS lamAcc lamDiv K
  unfold globalUpdateObj
  fun_prop

/-- On any nonempty pixel grid (`1 ≤ H`, `1 ≤ W`), the strong convexity constant `N * ρ` of
`globalUpdateObj` does not exceed its gradient Lipschitz constant `globalUpdateLip`. -/
theorem strongConvexOn_le_globalUpdateLip {H W : ℕ} (hH : 1 ≤ H) (hW : 1 ≤ W) (N : ℕ)
    {ρ lamS lamAcc lamDiv : ℝ} (hρ : 0 ≤ ρ) (hS : 0 ≤ lamS) (hAcc : 0 ≤ lamAcc)
    (hDiv : 0 ≤ lamDiv) (K : Fin 3 × Fin 3 → ℝ) :
    (N : ℝ) * ρ ≤ globalUpdateLip H W N ρ lamS lamAcc lamDiv K := by
  have hnt : Nontrivial (FlowField (Grid H W)) := by
    let p : Fin 2 × Grid H W := (0, (⟨0, hW⟩, ⟨0, hH⟩))
    refine ⟨⟨0, WithLp.toLp 2 (fun _ : Fin 2 × Grid H W ↦ 1), fun h0 ↦ ?_⟩⟩
    have h1 := congr_arg (fun v : FlowField (Grid H W) ↦ v p) h0
    simp at h1
  exact (strongConvexOn_globalUpdateObj N ρ hS hAcc hDiv K 0).le_of_hasLipschitzGrad
    (hasLipschitzGrad_globalUpdateObj N hρ hS hAcc hDiv K 0)

/-- Strong gradient monotonicity for `globalUpdateObj`:
`(N * ρ) * ‖z - w‖₂² ≤ ⟪∇L(z) - ∇L(w), z - w⟫`. -/
theorem mul_norm_sq_le_inner_globalUpdateGrad_sub {H W : ℕ} (N : ℕ)
    {ρ lamS lamAcc lamDiv : ℝ} (hρ : 0 ≤ ρ) (hS : 0 ≤ lamS) (hAcc : 0 ≤ lamAcc)
    (hDiv : 0 ≤ lamDiv) (K : Fin 3 × Fin 3 → ℝ) (target z w : FlowField (Grid H W)) :
    (N : ℝ) * ρ * ‖z - w‖ ^ 2 ≤
      ⟪globalUpdateGrad N ρ lamS lamAcc lamDiv K target z -
        globalUpdateGrad N ρ lamS lamAcc lamDiv K target w, z - w⟫_ℝ := by
  have hsc := strongConvexOn_globalUpdateObj N ρ hS hAcc hDiv K target
  have hfd := (hasLipschitzGrad_globalUpdateObj N hρ hS hAcc hDiv K target).hasFDerivAt
  have h1 := hsc.add_inner_add_half_le_of_hasFDerivAt (hfd z) w
  have h2 := hsc.add_inner_add_half_le_of_hasFDerivAt (hfd w) z
  have hsym1 : ⟪globalUpdateGrad N ρ lamS lamAcc lamDiv K target z, w - z⟫_ℝ =
      -⟪globalUpdateGrad N ρ lamS lamAcc lamDiv K target z, z - w⟫_ℝ := by
    rw [← inner_neg_right, neg_sub]
  rw [hsym1, norm_sub_rev w z] at h1
  rw [inner_sub_left]
  linarith

/-- Strong gradient norm lower bound for `globalUpdateObj`:
`(N * ρ) * ‖z - w‖₂ ≤ ‖∇L(z) - ∇L(w)‖₂`. -/
theorem mul_norm_le_norm_globalUpdateGrad_sub {H W : ℕ} (N : ℕ)
    {ρ lamS lamAcc lamDiv : ℝ} (hρ : 0 ≤ ρ) (hS : 0 ≤ lamS) (hAcc : 0 ≤ lamAcc)
    (hDiv : 0 ≤ lamDiv) (K : Fin 3 × Fin 3 → ℝ) (target z w : FlowField (Grid H W)) :
    (N : ℝ) * ρ * ‖z - w‖ ≤
      ‖globalUpdateGrad N ρ lamS lamAcc lamDiv K target z -
        globalUpdateGrad N ρ lamS lamAcc lamDiv K target w‖ := by
  by_cases hzw : z = w
  · simp [hzw]
  · have hpos : 0 < ‖z - w‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hzw)
    have hmono := mul_norm_sq_le_inner_globalUpdateGrad_sub N hρ hS hAcc hDiv K target z w
    have hcs := real_inner_le_norm
      (globalUpdateGrad N ρ lamS lamAcc lamDiv K target z -
        globalUpdateGrad N ρ lamS lamAcc lamDiv K target w) (z - w)
    have hmul : (N : ℝ) * ρ * ‖z - w‖ * ‖z - w‖ ≤
        ‖globalUpdateGrad N ρ lamS lamAcc lamDiv K target z -
          globalUpdateGrad N ρ lamS lamAcc lamDiv K target w‖ * ‖z - w‖ := by
      nlinarith [sq ‖z - w‖]
    exact le_of_mul_le_mul_right hmul hpos

/-- First-order necessary and sufficient global optimality characterization for
`globalUpdateObj` when `ρ, λ_s, λ_curv, λ_div ≥ 0`: `z` is a global minimizer on `Set.univ`
if and only if `globalUpdateGrad ... target z = 0`. -/
theorem isMinOn_globalUpdateObj_iff_grad_eq_zero {H W : ℕ} (N : ℕ)
    {ρ lamS lamAcc lamDiv : ℝ} (hρ : 0 ≤ ρ) (hS : 0 ≤ lamS) (hAcc : 0 ≤ lamAcc)
    (hDiv : 0 ≤ lamDiv) (K : Fin 3 × Fin 3 → ℝ) (target z : FlowField (Grid H W)) :
    IsMinOn (globalUpdateObj N ρ lamS lamAcc lamDiv K target) Set.univ z ↔
      globalUpdateGrad N ρ lamS lamAcc lamDiv K target z = 0 := by
  have hsmooth := hasLipschitzGrad_globalUpdateObj N hρ hS hAcc hDiv K target
  constructor
  · intro hmin
    exact hsmooth.grad_eq_zero_of_isMin hmin
  · intro hgrad w _
    have hτ : 0 ≤ (N : ℝ) * ρ := mul_nonneg (Nat.cast_nonneg N) hρ
    have hconv : ConvexOn ℝ Set.univ (globalUpdateObj N ρ lamS lamAcc lamDiv K target) :=
      (convexOn_pivReg H W hS hAcc hDiv K).add
        ((strongConvexOn_prox_term N ρ target).convexOn fun _ ↦ by positivity)
    have htan := hconv.add_inner_le_of_hasFDerivAt (hsmooth.hasFDerivAt z) w
    rw [hgrad, inner_zero_left, add_zero] at htan
    exact htan

/-- Quadratic growth of `globalUpdateObj` around a global minimizer `zStar`. -/
theorem quadratic_growth_globalUpdateObj {H W : ℕ} (N : ℕ) (ρ : ℝ)
    {lamS lamAcc lamDiv : ℝ} (hS : 0 ≤ lamS) (hAcc : 0 ≤ lamAcc) (hDiv : 0 ≤ lamDiv)
    (K : Fin 3 × Fin 3 → ℝ) {target zStar : FlowField (Grid H W)}
    (hmin : IsMinOn (globalUpdateObj N ρ lamS lamAcc lamDiv K target) Set.univ zStar)
    (z : FlowField (Grid H W)) :
    ((N : ℝ) * ρ / 2) * ‖z - zStar‖ ^ 2 ≤
      globalUpdateObj N ρ lamS lamAcc lamDiv K target z -
        globalUpdateObj N ρ lamS lamAcc lamDiv K target zStar :=
  (strongConvexOn_globalUpdateObj N ρ hS hAcc hDiv K target).half_mul_norm_sub_sq_le_of_isMin
    hmin z

/-- Existence and uniqueness of the global minimizer of `globalUpdateObj` for `0 < N`, `0 < ρ`,
and `λ_s, λ_curv, λ_div ≥ 0`. -/
theorem existsUnique_isMinOn_globalUpdateObj {H W : ℕ} {N : ℕ} (hN : 0 < N)
    {ρ lamS lamAcc lamDiv : ℝ} (hρ : 0 < ρ) (hS : 0 ≤ lamS) (hAcc : 0 ≤ lamAcc)
    (hDiv : 0 ≤ lamDiv) (K : Fin 3 × Fin 3 → ℝ) (target : FlowField (Grid H W)) :
    ∃! z : FlowField (Grid H W),
      IsMinOn (globalUpdateObj N ρ lamS lamAcc lamDiv K target) Set.univ z := by
  let F : FlowField (Grid H W) → ℝ := globalUpdateObj N ρ lamS lamAcc lamDiv K target
  have hτ : 0 < (N : ℝ) * ρ := mul_pos (Nat.cast_pos.mpr hN) hρ
  have hF0 : 0 ≤ F target := globalUpdateObj_nonneg N hρ.le hS hAcc hDiv K target target
  let R : ℝ := Real.sqrt (2 * F target / ((N : ℝ) * ρ))
  have hR_nonneg : 0 ≤ R := Real.sqrt_nonneg _
  have hR_sq : R ^ 2 = 2 * F target / ((N : ℝ) * ρ) :=
    Real.sq_sqrt (div_nonneg (mul_nonneg (by norm_num) hF0) hτ.le)
  have hball_ne : (Metric.closedBall target R).Nonempty :=
    ⟨target, Metric.mem_closedBall_self hR_nonneg⟩
  have hball_cpct : IsCompact (Metric.closedBall target R) := isCompact_closedBall target R
  obtain ⟨zStar, _, hzStar_min⟩ :=
    hball_cpct.exists_isMinOn hball_ne (continuous_globalUpdateObj N ρ lamS lamAcc lamDiv K
      target).continuousOn
  have hzStar_univ : IsMinOn F Set.univ zStar := by
    intro z _
    by_cases hz : z ∈ Metric.closedBall target R
    · exact hzStar_min hz
    · have hlt : R < ‖z - target‖ := by
        simpa [Metric.mem_closedBall, dist_eq_norm] using hz
      have hsq_lt : R ^ 2 < ‖z - target‖ ^ 2 := by
        nlinarith [norm_nonneg (z - target)]
      have hF_target_eq : F target = ((N : ℝ) * ρ / 2) * R ^ 2 := by
        rw [hR_sq]
        field_simp [hτ.ne']
      have hF_lb : ((N : ℝ) * ρ / 2) * ‖z - target‖ ^ 2 ≤ F z := by
        have hpiv := pivReg_nonneg hS hAcc hDiv K z
        dsimp only [F]
        rw [globalUpdateObj_def]
        linarith
      have hstar_le_target : F zStar ≤ F target :=
        hzStar_min (Metric.mem_closedBall_self hR_nonneg)
      have htarget_lt_z : F target < F z := by
        have hmul : ((N : ℝ) * ρ / 2) * R ^ 2 < ((N : ℝ) * ρ / 2) * ‖z - target‖ ^ 2 :=
          mul_lt_mul_of_pos_left hsq_lt (by positivity)
        linarith
      exact hstar_le_target.trans htarget_lt_z.le
  refine ⟨zStar, hzStar_univ, fun z₁ hz₁ ↦ ?_⟩
  have hq := quadratic_growth_globalUpdateObj N ρ hS hAcc hDiv K hzStar_univ z₁
  have hle : F z₁ ≤ F zStar := hz₁ (Set.mem_univ zStar)
  have hsq : ‖z₁ - zStar‖ ^ 2 ≤ 0 := by nlinarith [div_pos hτ two_pos]
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hsq (sq_nonneg _))))

/-- Existence and uniqueness of the stationarity point `globalUpdateGrad ... z = 0` for `0 < N`,
`0 < ρ`, and `λ_s, λ_curv, λ_div ≥ 0`. -/
theorem existsUnique_globalUpdateGrad_eq_zero {H W : ℕ} {N : ℕ} (hN : 0 < N)
    {ρ lamS lamAcc lamDiv : ℝ} (hρ : 0 < ρ) (hS : 0 ≤ lamS) (hAcc : 0 ≤ lamAcc)
    (hDiv : 0 ≤ lamDiv) (K : Fin 3 × Fin 3 → ℝ) (target : FlowField (Grid H W)) :
    ∃! z : FlowField (Grid H W),
      globalUpdateGrad N ρ lamS lamAcc lamDiv K target z = 0 := by
  obtain ⟨zStar, hzStar_min, hzStar_uniq⟩ :=
    existsUnique_isMinOn_globalUpdateObj hN hρ hS hAcc hDiv K target
  refine ⟨zStar, (isMinOn_globalUpdateObj_iff_grad_eq_zero N hρ.le hS hAcc hDiv K target
    zStar).mp hzStar_min, fun z hz ↦ hzStar_uniq z ?_⟩
  exact (isMinOn_globalUpdateObj_iff_grad_eq_zero N hρ.le hS hAcc hDiv K target z).mpr hz

/-- Symmetric positive-definite system operator `A = A_reg + N ρ I` for the closed-form linear
system `A z = N ρ target` solving the consensus global-update subproblem. -/
noncomputable def globalUpdateLinOp {H W : ℕ} (N : ℕ) (ρ lamS lamAcc lamDiv : ℝ)
    (K : Fin 3 × Fin 3 → ℝ) :
    FlowField (Grid H W) →L[ℝ] FlowField (Grid H W) :=
  pivRegLinOp lamS lamAcc lamDiv K + ((N : ℝ) * ρ) • ContinuousLinearMap.id ℝ _

@[grind =]
theorem globalUpdateLinOp_apply {H W : ℕ} (N : ℕ) (ρ lamS lamAcc lamDiv : ℝ)
    (K : Fin 3 × Fin 3 → ℝ) (z : FlowField (Grid H W)) :
    globalUpdateLinOp N ρ lamS lamAcc lamDiv K z =
      pivRegLinOp lamS lamAcc lamDiv K z + ((N : ℝ) * ρ) • z := by rfl

/-- Affine decomposition
`globalUpdateGrad ... target z = globalUpdateLinOp ... z - (N * ρ) • target`. -/
theorem globalUpdateGrad_eq_globalUpdateLinOp_sub {H W : ℕ} (N : ℕ) (ρ lamS lamAcc lamDiv : ℝ)
    (K : Fin 3 × Fin 3 → ℝ) (target z : FlowField (Grid H W)) :
    globalUpdateGrad N ρ lamS lamAcc lamDiv K target z =
      globalUpdateLinOp N ρ lamS lamAcc lamDiv K z - ((N : ℝ) * ρ) • target := by
  rw [globalUpdateGrad_def, ← pivRegLinOp_apply, globalUpdateLinOp_apply, smul_sub]
  abel

/-- Coercivity lower bound `(N * ρ) * ‖z‖₂² ≤ ⟪globalUpdateLinOp ... z, z⟫` for
`λ_s, λ_curv, λ_div ≥ 0`. -/
theorem mul_norm_sq_le_inner_globalUpdateLinOp {H W : ℕ} (N : ℕ) (ρ : ℝ)
    {lamS lamAcc lamDiv : ℝ} (hS : 0 ≤ lamS) (hAcc : 0 ≤ lamAcc) (hDiv : 0 ≤ lamDiv)
    (K : Fin 3 × Fin 3 → ℝ) (z : FlowField (Grid H W)) :
    ((N : ℝ) * ρ) * ‖z‖ ^ 2 ≤ ⟪globalUpdateLinOp N ρ lamS lamAcc lamDiv K z, z⟫_ℝ := by
  rw [globalUpdateLinOp_apply, inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
  have hnonneg := inner_pivRegLinOp_self_nonneg hS hAcc hDiv K z
  linarith

/-- Continuous linear automorphism `A : FlowField (Grid H W) ≃L[ℝ] FlowField (Grid H W)`
inverting the strictly positive-definite global-update normal operator `globalUpdateLinOp` for
`0 < N`, `0 < ρ`, and `λ_s, λ_curv, λ_div ≥ 0`. -/
noncomputable def globalUpdateEquiv {H W N : ℕ} (hN : 0 < N) {ρ lamS lamAcc lamDiv : ℝ}
    (hρ : 0 < ρ) (hS : 0 ≤ lamS) (hAcc : 0 ≤ lamAcc) (hDiv : 0 ≤ lamDiv)
    (K : Fin 3 × Fin 3 → ℝ) :
    FlowField (Grid H W) ≃L[ℝ] FlowField (Grid H W) :=
  (LinearEquiv.ofInjectiveEndo (globalUpdateLinOp N ρ lamS lamAcc lamDiv K).toLinearMap
    ((injective_iff_map_eq_zero _).mpr fun z hz ↦ by
      have hτ : 0 < (N : ℝ) * ρ := mul_pos (Nat.cast_pos.mpr hN) hρ
      have hcoerc := mul_norm_sq_le_inner_globalUpdateLinOp N ρ hS hAcc hDiv K z
      have hz' : globalUpdateLinOp N ρ lamS lamAcc lamDiv K z = 0 := hz
      rw [hz', inner_zero_left] at hcoerc
      have hsq : ‖z‖ ^ 2 ≤ 0 := by nlinarith [sq_nonneg ‖z‖]
      exact norm_eq_zero.mp
        (sq_eq_zero_iff.mp (le_antisymm hsq (sq_nonneg _))))).toContinuousLinearEquiv

@[grind =]
theorem globalUpdateEquiv_apply {H W N : ℕ} (hN : 0 < N) {ρ lamS lamAcc lamDiv : ℝ}
    (hρ : 0 < ρ) (hS : 0 ≤ lamS) (hAcc : 0 ≤ lamAcc) (hDiv : 0 ≤ lamDiv)
    (K : Fin 3 × Fin 3 → ℝ) (z : FlowField (Grid H W)) :
    globalUpdateEquiv hN hρ hS hAcc hDiv K z =
      globalUpdateLinOp N ρ lamS lamAcc lamDiv K z := by rfl

/-- Closed-form linear-system characterization of the consensus global-update minimizer:
for `0 < N`, `0 < ρ`, and `λ_s, λ_curv, λ_div ≥ 0`, `z` minimizes `globalUpdateObj` on `Set.univ`
if and only if `z = (globalUpdateEquiv ...).symm ((N * ρ) • target)`. -/
theorem isMinOn_globalUpdateObj_iff_eq_linear_solve {H W N : ℕ} (hN : 0 < N)
    {ρ lamS lamAcc lamDiv : ℝ} (hρ : 0 < ρ) (hS : 0 ≤ lamS) (hAcc : 0 ≤ lamAcc)
    (hDiv : 0 ≤ lamDiv) (K : Fin 3 × Fin 3 → ℝ) (target z : FlowField (Grid H W)) :
    IsMinOn (globalUpdateObj N ρ lamS lamAcc lamDiv K target) Set.univ z ↔
      z = (globalUpdateEquiv hN hρ hS hAcc hDiv K).symm (((N : ℝ) * ρ) • target) := by
  rw [isMinOn_globalUpdateObj_iff_grad_eq_zero N hρ.le hS hAcc hDiv K target z,
    globalUpdateGrad_eq_globalUpdateLinOp_sub, sub_eq_zero,
    ← globalUpdateEquiv_apply hN hρ hS hAcc hDiv K]
  exact (ContinuousLinearEquiv.eq_symm_apply _).symm

end SmoothnessAndWellPosedness

/-! ### Adam global update solver -/

section AdamGlobalUpdate

/-- Adam hyperparameter configuration for the global update using default exponential decay rates
`(β₁, β₂, ε) = (0.9, 0.999, 10⁻⁸)` and descent gain `η`. -/
noncomputable def globalUpdateAdamParams (η : ℝ) : Optimization.AdamParams where
  lr := η
  beta1 := 9 / 10
  beta2 := 999 / 1000
  eps := 1 / 100000000

/-- Definitional unfolding of `globalUpdateAdamParams`. -/
theorem globalUpdateAdamParams_def (η : ℝ) :
    globalUpdateAdamParams η =
      { lr := η, beta1 := 9 / 10, beta2 := 999 / 1000, eps := 1 / 100000000 } := by rfl

@[simp, grind =]
theorem globalUpdateAdamParams_lr (η : ℝ) : (globalUpdateAdamParams η).lr = η := by rfl

@[simp, grind =]
theorem globalUpdateAdamParams_beta1 (η : ℝ) :
    (globalUpdateAdamParams η).beta1 = 9 / 10 := by rfl

@[simp, grind =]
theorem globalUpdateAdamParams_beta2 (η : ℝ) :
    (globalUpdateAdamParams η).beta2 = 999 / 1000 := by rfl

@[simp, grind =]
theorem globalUpdateAdamParams_eps (η : ℝ) :
    (globalUpdateAdamParams η).eps = 1 / 100000000 := by rfl

/-- For any positive descent gain `η > 0`, `globalUpdateAdamParams η` is admissible. -/
theorem globalUpdateAdamParams_isAdmissible {η : ℝ} (hη : 0 < η) :
    (globalUpdateAdamParams η).IsAdmissible := by
  rw [Optimization.AdamParams.isAdmissible_iff]
  simp only [globalUpdateAdamParams_lr, globalUpdateAdamParams_beta1,
    globalUpdateAdamParams_beta2, globalUpdateAdamParams_eps]
  refine ⟨hη, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

/-- At `η = 10⁻³`, `globalUpdateAdamParams` recovers `Optimization.adamDefaultParams`. -/
theorem globalUpdateAdamParams_default :
    globalUpdateAdamParams (1 / 1000) = Optimization.adamDefaultParams := by
  ext <;> rfl

/-- Default paper Adam hyperparameter configuration for the global update with descent gain
`η = 0.01` and decay rates `(β₁, β₂, ε) = (0.9, 0.999, 10⁻⁸)`. -/
noncomputable def globalUpdateAdamParams_paper : Optimization.AdamParams :=
  globalUpdateAdamParams (1 / 100)

/-- Definitional unfolding of `globalUpdateAdamParams_paper`. -/
theorem globalUpdateAdamParams_paper_def :
    globalUpdateAdamParams_paper = globalUpdateAdamParams (1 / 100) := by rfl

/-- `globalUpdateAdamParams_paper` is admissible. -/
theorem globalUpdateAdamParams_paper_isAdmissible :
    globalUpdateAdamParams_paper.IsAdmissible :=
  globalUpdateAdamParams_isAdmissible (by norm_num)

/-- Full Adam optimizer state after `K₂` steps on the consensus global-update objective with
target `uBar + dBar` initialized at `z₀`. -/
noncomputable def globalUpdateAdamState {H W : ℕ} (η : ℝ) (N : ℕ) (ρ lamS lamAcc lamDiv : ℝ)
    (K : Fin 3 × Fin 3 → ℝ) (uBar dBar z₀ : FlowField (Grid H W)) (K₂ : ℕ) :
    Optimization.AdamState (Fin 2 × Grid H W) :=
  Optimization.adamFeedback (globalUpdateAdamParams η)
    (fun z ↦ WithLp.ofLp
      (globalUpdateGrad N ρ lamS lamAcc lamDiv K (uBar + dBar) (WithLp.toLp 2 z)))
    K₂ (WithLp.ofLp z₀)

/-- Definitional unfolding of `globalUpdateAdamState`. -/
theorem globalUpdateAdamState_def {H W : ℕ} (η : ℝ) (N : ℕ) (ρ lamS lamAcc lamDiv : ℝ)
    (K : Fin 3 × Fin 3 → ℝ) (uBar dBar z₀ : FlowField (Grid H W)) (K₂ : ℕ) :
    globalUpdateAdamState η N ρ lamS lamAcc lamDiv K uBar dBar z₀ K₂ =
      Optimization.adamFeedback (globalUpdateAdamParams η)
        (fun z ↦ WithLp.ofLp
          (globalUpdateGrad N ρ lamS lamAcc lamDiv K (uBar + dBar) (WithLp.toLp 2 z)))
        K₂ (WithLp.ofLp z₀) := by rfl

/-- Output flow field of `K₂` Adam steps for the consensus global-update subproblem with target
`uBar + dBar`, initialized at `z₀`. -/
noncomputable def globalUpdateAdam {H W : ℕ} (η : ℝ) (N : ℕ) (ρ lamS lamAcc lamDiv : ℝ)
    (K : Fin 3 × Fin 3 → ℝ) (uBar dBar z₀ : FlowField (Grid H W)) (K₂ : ℕ) :
    FlowField (Grid H W) :=
  WithLp.toLp 2 (globalUpdateAdamState η N ρ lamS lamAcc lamDiv K uBar dBar z₀ K₂).params

/-- Definitional unfolding of `globalUpdateAdam`. -/
theorem globalUpdateAdam_def {H W : ℕ} (η : ℝ) (N : ℕ) (ρ lamS lamAcc lamDiv : ℝ)
    (K : Fin 3 × Fin 3 → ℝ) (uBar dBar z₀ : FlowField (Grid H W)) (K₂ : ℕ) :
    globalUpdateAdam η N ρ lamS lamAcc lamDiv K uBar dBar z₀ K₂ =
      WithLp.toLp 2
        (globalUpdateAdamState η N ρ lamS lamAcc lamDiv K uBar dBar z₀ K₂).params := by rfl

@[simp, grind =]
theorem globalUpdateAdam_zero {H W : ℕ} (η : ℝ) (N : ℕ) (ρ lamS lamAcc lamDiv : ℝ)
    (K : Fin 3 × Fin 3 → ℝ) (uBar dBar z₀ : FlowField (Grid H W)) :
    globalUpdateAdam η N ρ lamS lamAcc lamDiv K uBar dBar z₀ 0 = z₀ := by rfl

/-- Default paper Adam global-update solver running `K₂ = 30` iterations with descent gain
`η = 0.01`. -/
noncomputable def globalUpdateAdam_paper {H W : ℕ} (N : ℕ) (ρ lamS lamAcc lamDiv : ℝ)
    (K : Fin 3 × Fin 3 → ℝ) (uBar dBar z₀ : FlowField (Grid H W)) :
    FlowField (Grid H W) :=
  globalUpdateAdam (1 / 100) N ρ lamS lamAcc lamDiv K uBar dBar z₀ 30

/-- Definitional unfolding of `globalUpdateAdam_paper`. -/
theorem globalUpdateAdam_paper_def {H W : ℕ} (N : ℕ) (ρ lamS lamAcc lamDiv : ℝ)
    (K : Fin 3 × Fin 3 → ℝ) (uBar dBar z₀ : FlowField (Grid H W)) :
    globalUpdateAdam_paper N ρ lamS lamAcc lamDiv K uBar dBar z₀ =
      globalUpdateAdam (1 / 100) N ρ lamS lamAcc lamDiv K uBar dBar z₀ 30 := by rfl

/-- Any global minimizer `zStar` of `globalUpdateObj` is an exact fixed point of
`globalUpdateAdam` for every iteration budget `K₂`. -/
theorem globalUpdateAdam_fixed_of_isMinOn {H W : ℕ} (η : ℝ) (N : ℕ)
    {ρ lamS lamAcc lamDiv : ℝ} (hρ : 0 ≤ ρ) (hS : 0 ≤ lamS) (hAcc : 0 ≤ lamAcc)
    (hDiv : 0 ≤ lamDiv) (K : Fin 3 × Fin 3 → ℝ) (uBar dBar zStar : FlowField (Grid H W))
    (hmin : IsMinOn (globalUpdateObj N ρ lamS lamAcc lamDiv K (uBar + dBar)) Set.univ zStar)
    (K₂ : ℕ) :
    globalUpdateAdam η N ρ lamS lamAcc lamDiv K uBar dBar zStar K₂ = zStar := by
  have hgrad : globalUpdateGrad N ρ lamS lamAcc lamDiv K (uBar + dBar) zStar = 0 :=
    (isMinOn_globalUpdateObj_iff_grad_eq_zero N hρ hS hAcc hDiv K (uBar + dBar) zStar).mp hmin
  have hgrad_fun :
      (fun z ↦ WithLp.ofLp
        (globalUpdateGrad N ρ lamS lamAcc lamDiv K (uBar + dBar) (WithLp.toLp 2 z)))
        (WithLp.ofLp zStar) = 0 := by
    change WithLp.ofLp (globalUpdateGrad N ρ lamS lamAcc lamDiv K (uBar + dBar) zStar) = 0
    rw [hgrad]
    rfl
  rw [globalUpdateAdam_def, globalUpdateAdamState_def,
    Optimization.adamFeedback_of_grad_zero _ _ _ hgrad_fun K₂]

/-- Strict coordinatewise displacement bound `|z₁(i) - z₀(i)| < η` after the first Adam
global-update step whenever `η > 0`. -/
theorem abs_globalUpdateAdam_first_step_lt {H W : ℕ} {η : ℝ} (hη : 0 < η) (N : ℕ)
    (ρ lamS lamAcc lamDiv : ℝ) (K : Fin 3 × Fin 3 → ℝ)
    (uBar dBar z₀ : FlowField (Grid H W)) (i : Fin 2 × Grid H W) :
    |globalUpdateAdam η N ρ lamS lamAcc lamDiv K uBar dBar z₀ 1 i - z₀ i| < η := by
  have hlt := Optimization.abs_adamStep_init_params_sub_lt (globalUpdateAdamParams η)
    (WithLp.ofLp z₀)
    (WithLp.ofLp (globalUpdateGrad N ρ lamS lamAcc lamDiv K (uBar + dBar) z₀)) i
    (globalUpdateAdamParams_isAdmissible hη)
  simpa [globalUpdateAdam_def, globalUpdateAdamState_def, Optimization.adamFeedback_succ,
    Optimization.adamFeedback_zero] using hlt

/-- Per-step coordinatewise displacement bound `|z_{k+1}(i) - z_k(i)| ≤ η * G / ε` along the
Adam global-update rollout under a gradient magnitude bound `G` on steps `0 ≤ j ≤ k`. -/
theorem abs_globalUpdateAdam_step_le_of_bounded {H W : ℕ} {η : ℝ} (hη : 0 < η) (N : ℕ)
    (ρ lamS lamAcc lamDiv : ℝ) (K : Fin 3 × Fin 3 → ℝ)
    (uBar dBar z₀ : FlowField (Grid H W)) (k : ℕ) (i : Fin 2 × Grid H W) (G : ℝ)
    (hG : ∀ j ≤ k, |globalUpdateGrad N ρ lamS lamAcc lamDiv K (uBar + dBar)
      (globalUpdateAdam η N ρ lamS lamAcc lamDiv K uBar dBar z₀ j) i| ≤ G) :
    |globalUpdateAdam η N ρ lamS lamAcc lamDiv K uBar dBar z₀ (k + 1) i -
        globalUpdateAdam η N ρ lamS lamAcc lamDiv K uBar dBar z₀ k i| ≤
      η * G / (globalUpdateAdamParams η).eps := by
  let gradFn : (Fin 2 × Grid H W → ℝ) → (Fin 2 × Grid H W → ℝ) := fun z ↦
    WithLp.ofLp (globalUpdateGrad N ρ lamS lamAcc lamDiv K (uBar + dBar) (WithLp.toLp 2 z))
  have hG' : ∀ j ≤ k,
      |gradFn (Optimization.adamRollout (globalUpdateAdamParams η) (fun _ ↦ gradFn) j
        (Optimization.AdamState.init (WithLp.ofLp z₀))).params i| ≤ G :=
    fun j hj ↦ hG j hj
  have hle := Optimization.abs_adamRollout_init_step_le_of_bounded (globalUpdateAdamParams η)
    (fun _ ↦ gradFn) k (WithLp.ofLp z₀) i G (globalUpdateAdamParams_isAdmissible hη) hG'
  simpa [globalUpdateAdam_def, globalUpdateAdamState_def, Optimization.adamFeedback_def] using hle

end AdamGlobalUpdate

/-! ### Non-vacuity and benchmark witness on `Grid 3 3` -/

section Witnesses

/-- Concrete `3 × 3` grid witness exhibiting:
(1) strictly positive `smoothnessReg`, `accelReg discreteLoG3x3`, `divReg`, and `pivReg` on a
non-constant flow field `z₁`;
(2) exact vanishing of `smoothnessReg`, `accelReg discreteLoG3x3`, `divReg`, and `pivReg` on a
nonzero spatially constant flow field `zConst`;
(3) unique global minimizer `z = 0` at `target = 0`, fixed by `globalUpdateAdam`; and
(4) nontrivial Adam motion with coordinatewise displacement `< η` from `z₀ = 0` when
`uBar + dBar = z₁ ≠ 0`. -/
theorem pivReg_and_globalUpdate_grid3x3_witness :
    let z₁ : FlowField (Grid 3 3) :=
      flowFieldMk (fun p ↦ if p = (1, 1) then 1 else if p = (2, 1) then 2 else 0) (fun _ ↦ 0)
    let zConst : FlowField (Grid 3 3) := constFlowField (WithLp.toLp 2 ![2, -1])
    let zStep1 : FlowField (Grid 3 3) :=
      globalUpdateAdam (1 / 100) 2 1 1 1 1 discreteLoG3x3 z₁ 0 0 1
    0 < smoothnessReg z₁ ∧
      0 < accelReg discreteLoG3x3 z₁ ∧
      0 < divReg z₁ ∧
      0 < pivReg 1 1 1 discreteLoG3x3 z₁ ∧
      zConst ≠ 0 ∧
      smoothnessReg zConst = 0 ∧
      accelReg discreteLoG3x3 zConst = 0 ∧
      divReg zConst = 0 ∧
      pivReg 1 1 1 discreteLoG3x3 zConst = 0 ∧
      IsMinOn (globalUpdateObj 2 1 1 1 1 discreteLoG3x3 (0 : FlowField (Grid 3 3))) Set.univ 0 ∧
      (∀ z : FlowField (Grid 3 3),
        IsMinOn (globalUpdateObj 2 1 1 1 1 discreteLoG3x3 0) Set.univ z → z = 0) ∧
      (∀ K₂ : ℕ,
        globalUpdateAdam (1 / 100) 2 1 1 1 1 discreteLoG3x3
          (0 : FlowField (Grid 3 3)) 0 0 K₂ = 0) ∧
      zStep1 ≠ 0 ∧
      0 < zStep1 (0, (1, 1)) ∧
      (∀ i : Fin 2 × Grid 3 3, |zStep1 i| < 1 / 100) := by
  intro z₁ zConst zStep1
  have hsq_le : ∀ {ι : Type} [Fintype ι] (f : EuclideanSpace ℝ ι) (p : ι),
      (f p) ^ 2 ≤ ‖f‖ ^ 2 := fun f p ↦ by
    rw [PiLp.norm_sq_eq_of_L2]
    simpa [Real.norm_eq_abs, sq_abs] using
      Finset.single_le_sum (fun q _ ↦ sq_nonneg (f q)) (Finset.mem_univ p)
  have hdx00 : centralDiffX 3 3 (flowFieldXCLM (Grid 3 3) z₁) (0, 0) = 1 := by
    rw [centralDiffX_apply]
    simp only [flowFieldXCLM_apply, z₁, flowFieldMk_zero, Fin.val_zero, Fin.val_one, Fin.val_two,
      Prod.mk.injEq, Fin.ext_iff]
    norm_num
  have hdy00 : centralDiffY 3 3 (flowFieldYCLM (Grid 3 3) z₁) (0, 0) = 0 := by
    rw [centralDiffY_apply]
    simp only [flowFieldYCLM_apply, z₁, flowFieldMk_one, sub_self, zero_div]
  have hsmooth_pos : 0 < smoothnessReg z₁ := by
    have hterm : 0 < ‖centralDiffX 3 3 (flowFieldXCLM (Grid 3 3) z₁)‖ ^ 2 := by
      have hle := hsq_le (centralDiffX 3 3 (flowFieldXCLM (Grid 3 3) z₁)) (0, 0)
      rw [hdx00] at hle; linarith
    have h2 : 0 ≤ ‖centralDiffY 3 3 (flowFieldXCLM (Grid 3 3) z₁)‖ ^ 2 := sq_nonneg _
    have h3 : 0 ≤ ‖centralDiffX 3 3 (flowFieldYCLM (Grid 3 3) z₁)‖ ^ 2 := sq_nonneg _
    have h4 : 0 ≤ ‖centralDiffY 3 3 (flowFieldYCLM (Grid 3 3) z₁)‖ ^ 2 := sq_nonneg _
    rw [smoothnessReg_def]; linarith
  have hconv00 : conv2D3x3 3 3 discreteLoG3x3 (flowFieldXCLM (Grid 3 3) z₁) (0, 0) = -2 := by
    rw [conv2D3x3_apply, Fintype.sum_prod_type, Fin.sum_univ_three]
    simp only [Fin.sum_univ_three, Fin.val_zero, Fin.val_one, Fin.val_two, flowFieldXCLM_apply,
      z₁, flowFieldMk_zero, discreteLoG3x3_def, Prod.mk.injEq, Fin.ext_iff]
    norm_num
  have haccel_pos : 0 < accelReg discreteLoG3x3 z₁ := by
    have hterm : 0 < ‖conv2D3x3 3 3 discreteLoG3x3 (flowFieldXCLM (Grid 3 3) z₁)‖ ^ 2 := by
      have hle := hsq_le (conv2D3x3 3 3 discreteLoG3x3 (flowFieldXCLM (Grid 3 3) z₁)) (0, 0)
      rw [hconv00] at hle; linarith
    have h2 : 0 ≤ ‖conv2D3x3 3 3 discreteLoG3x3 (flowFieldYCLM (Grid 3 3) z₁)‖ ^ 2 := sq_nonneg _
    rw [accelReg_def]; linarith
  have hdiv_pos : 0 < divReg z₁ := by
    have hval : divOp 3 3 z₁ (0, 0) = 1 := by rw [divOp_apply, hdx00, hdy00, add_zero]
    have hle := hsq_le (divOp 3 3 z₁) (0, 0)
    rw [hval] at hle; rw [divReg_def]; linarith
  have hpiv_pos : 0 < pivReg 1 1 1 discreteLoG3x3 z₁ := by rw [pivReg_def]; linarith
  have hconst_ne : zConst ≠ 0 := by
    intro h0
    have h00 := congr_arg (fun v : FlowField (Grid 3 3) ↦ v (0, (0, 0))) h0
    simp [zConst] at h00
  have hconst_smooth : smoothnessReg zConst = 0 := smoothnessReg_constFlowField _
  have hconst_accel : accelReg discreteLoG3x3 zConst = 0 :=
    accelReg_discreteLoG3x3_constFlowField _
  have hconst_div : divReg zConst = 0 := divReg_constFlowField _
  have hconst_piv : pivReg 1 1 1 discreteLoG3x3 zConst = 0 :=
    pivReg_discreteLoG3x3_constFlowField 1 1 1 _
  have hmin0 :
      IsMinOn (globalUpdateObj 2 1 1 1 1 discreteLoG3x3 (0 : FlowField (Grid 3 3))) Set.univ 0 := by
    rw [isMinOn_globalUpdateObj_iff_grad_eq_zero 2 zero_le_one zero_le_one zero_le_one
      zero_le_one]
    simp [globalUpdateGrad_def]
  have huniq0 : ∀ z : FlowField (Grid 3 3),
      IsMinOn (globalUpdateObj 2 1 1 1 1 discreteLoG3x3 0) Set.univ z → z = 0 := by
    intro z hz
    obtain ⟨zStar, _, hzStar_uniq⟩ := existsUnique_isMinOn_globalUpdateObj (H := 3) (W := 3)
      two_pos one_pos zero_le_one zero_le_one zero_le_one discreteLoG3x3 0
    exact (hzStar_uniq z hz).trans (hzStar_uniq 0 hmin0).symm
  have hfixed : ∀ K₂ : ℕ,
      globalUpdateAdam (1 / 100) 2 1 1 1 1 discreteLoG3x3 0 0 0 K₂ = 0 := fun K₂ ↦
    globalUpdateAdam_fixed_of_isMinOn (1 / 100) 2 zero_le_one zero_le_one zero_le_one
      zero_le_one discreteLoG3x3 0 0 0 (by simpa using hmin0) K₂
  have hgrad0 :
      globalUpdateGrad 2 1 1 1 1 discreteLoG3x3 (z₁ + 0) (0 : FlowField (Grid 3 3)) (0, (1, 1)) =
        -2 := by
    simp [globalUpdateGrad_def, z₁]
  have hstep1_coord : 0 < zStep1 (0, (1, 1)) := by
    have hinit := Optimization.adamStep_init_params (globalUpdateAdamParams (1 / 100))
      (WithLp.ofLp (0 : FlowField (Grid 3 3)))
      (WithLp.ofLp (globalUpdateGrad 2 1 1 1 1 discreteLoG3x3 (z₁ + 0) 0))
      (0, (1, 1)) (by norm_num) (by norm_num)
    have heq : zStep1 (0, (1, 1)) =
        (Optimization.adamStep (globalUpdateAdamParams (1 / 100))
          (Optimization.AdamState.init (WithLp.ofLp (0 : FlowField (Grid 3 3))))
          (WithLp.ofLp (globalUpdateGrad 2 1 1 1 1 discreteLoG3x3 (z₁ + 0) 0))).params
          (0, (1, 1)) := rfl
    rw [heq, hinit, hgrad0]; norm_num
  have hstep1_ne : zStep1 ≠ 0 := by
    intro h0; rw [h0] at hstep1_coord; simp at hstep1_coord
  have hstep1_bd : ∀ i : Fin 2 × Grid 3 3, |zStep1 i| < 1 / 100 := fun i ↦ by
    simpa [zStep1] using abs_globalUpdateAdam_first_step_lt (by norm_num : (0 : ℝ) < 1 / 100)
      2 1 1 1 1 discreteLoG3x3 z₁ 0 0 i
  exact ⟨hsmooth_pos, haccel_pos, hdiv_pos, hpiv_pos, hconst_ne, hconst_smooth, hconst_accel,
    hconst_div, hconst_piv, hmin0, huniq0, hfixed, hstep1_ne, hstep1_coord, hstep1_bd⟩

end Witnesses

end Papers.arxiv_2512_11695
