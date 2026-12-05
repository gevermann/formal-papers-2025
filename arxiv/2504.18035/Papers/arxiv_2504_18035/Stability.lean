module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from: D
Bhanu Prakash and D K K Vamsi, "Dynamics and Control of Additional Food Provided Prey-Predator
Systems exhibiting Holling Type-III Functional Response and Intra-specific Competition among
Predators", arXiv:2504.18035 (v1), https://arxiv.org/abs/2504.18035. Original paper copyright (c)
2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2504_18035.Equilibria

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod

/-!
# Linearization and Local Stability of Boundary and Interior Equilibria

Formalization of Section 5 (`sec:3iscdstab`) of D Bhanu Prakash and D K K Vamsi, *Dynamics and
Control of Additional Food Provided Prey-Predator Systems exhibiting Holling Type-III Functional
Response and Intra-specific Competition among Predators* (`arXiv:2504.18035v1`):

- Explicit Jacobian matrix `rescaledJacobian` and Fréchet differentiability
  (`hasFDerivAt_rescaledField`);
- Jacobian evaluations, eigenvalues, and local stability/instability of the boundary equilibria
  `E₀ = (0, 0)` (Lemma 5.1: saddle for `δξ - m(1+αξ) < 0`, unstable node for `> 0`, and
  never Lyapunov stable for `γ > 0`), `E₁ = (γ, 0)` (Lemma 5.2: locally asymptotically stable
  for `δξ - m(1+αξ) < -(δ-m)γ²` and saddle for `> -(δ-m)γ²`, plus the `ξ = 0` special cases
  `isLocallyAsymptoticallyStable_eqOne_noAddFood` and `not_isLyapunovStable_eqOne_noAddFood`), and
  `E₂ = (0, (δξ - m(1+αξ)) / (ε(1+αξ)))` (Lemma 5.3: eigenvalues `charpoly_rescaledJacobian_eqTwo`,
  saddle whenever `δξ - m(1+αξ) > 0`, and never Lyapunov stable when `δξ - m(1+αξ) ≥ 0`);
- Exact simplified determinant `\eqref{3iscdintdet}` (`rescaledJacobian_det_eq_of_interior`) and
  trace `\eqref{3iscdinttr}` (`rescaledJacobian_trace_eq_of_interior`) at interior equilibria
  `E^* = (x^*, y^*)`;
- Theorem `\ref{inteqstab3iscd}`(a) (`isLocallyAsymptoticallyStable_interior`),
  the Hurwitz focus/node eigenvalue trichotomy
  (`charpoly_rescaledJacobian_interior_trichotomy`), positive-determinant `ε = 0` criterion
  (`rescaledJacobian_det_pos_of_eps_zero`), and the repaired instability criteria for
  Theorem `\ref{inteqstab3iscd}`(b) (`not_isLyapunovStable_interior_of_det_neg`,
  `not_isLyapunovStable_interior_of_trace_pos_det_pos`,
  `not_isLyapunovStable_interior_of_eps_zero`).

## Main declarations

- `Papers.arxiv_2504_18035.rescaledJacobian`,
  `Papers.arxiv_2504_18035.hasFDerivAt_rescaledField`,
  `Papers.arxiv_2504_18035.not_isLyapunovStable_of_contDiffAt_trace_pos_det_pos`:
  Jacobian matrix, Fréchet derivative, and trace/determinant instability via time reversal.
- `Papers.arxiv_2504_18035.not_isLyapunovStable_eqZero_of_lt`,
  `Papers.arxiv_2504_18035.not_isLyapunovStable_eqZero_unstableNode`,
  `Papers.arxiv_2504_18035.not_isLyapunovStable_eqZero`,
  `Papers.arxiv_2504_18035.rescaledJacobian_eqZero_eigenvalues_pos_of_pos`: Lemma 5.1 for `E₀`.
- `Papers.arxiv_2504_18035.isLocallyAsymptoticallyStable_eqOne`,
  `Papers.arxiv_2504_18035.not_isLyapunovStable_eqOne`,
  `Papers.arxiv_2504_18035.isLocallyAsymptoticallyStable_eqOne_noAddFood`,
  `Papers.arxiv_2504_18035.not_isLyapunovStable_eqOne_noAddFood`: Lemma 5.2 and `ξ = 0` cases
  for `E₁`.
- `Papers.arxiv_2504_18035.charpoly_rescaledJacobian_eqTwo`,
  `Papers.arxiv_2504_18035.not_isLyapunovStable_eqTwo_of_pos`,
  `Papers.arxiv_2504_18035.not_isLyapunovStable_eqTwo_of_nonneg`: Lemma 5.3 for `E₂`.
- `Papers.arxiv_2504_18035.rescaledJacobian_det_eq_of_interior`,
  `Papers.arxiv_2504_18035.rescaledJacobian_trace_eq_of_interior`: `\eqref{3iscdintdet}` and
  `\eqref{3iscdinttr}`.
- `Papers.arxiv_2504_18035.isLocallyAsymptoticallyStable_interior`,
  `Papers.arxiv_2504_18035.not_isLyapunovStable_interior_of_det_neg`,
  `Papers.arxiv_2504_18035.not_isLyapunovStable_interior_of_trace_pos_det_pos`,
  `Papers.arxiv_2504_18035.rescaledJacobian_det_pos_of_eps_zero`,
  `Papers.arxiv_2504_18035.charpoly_rescaledJacobian_interior_trichotomy`: Theorem
  `\ref{inteqstab3iscd}`(a), repaired instability criteria (b), and focus/node classification.

## Source correspondence (`arXiv:2504.18035v1`)

- Section 5 (`sec:3iscdstab`): Jacobian matrix (`rescaledJacobian`),
  Lemma 5.1 (`not_isLyapunovStable_eqZero_of_lt`, `not_isLyapunovStable_eqZero_unstableNode`,
  `rescaledJacobian_eqZero_eigenvalues_pos_of_pos`, `not_isLyapunovStable_eqZero`),
  Lemma 5.2 (`isLocallyAsymptoticallyStable_eqOne`, `not_isLyapunovStable_eqOne`,
  `isLocallyAsymptoticallyStable_eqOne_noAddFood`, `not_isLyapunovStable_eqOne_noAddFood`),
  Lemma 5.3 (`charpoly_rescaledJacobian_eqTwo`, `not_isLyapunovStable_eqTwo_of_pos`).
- Subsection 5.1 (`\eqref{3iscdintdet}`, `\eqref{3iscdinttr}`, Theorem `\ref{inteqstab3iscd}`):
  `rescaledJacobian_det_eq_of_interior`, `rescaledJacobian_trace_eq_of_interior`,
  `isLocallyAsymptoticallyStable_interior`, `not_isLyapunovStable_interior_of_det_neg`,
  `not_isLyapunovStable_interior_of_trace_pos_det_pos`,
  `rescaledJacobian_det_pos_of_eps_zero`, `not_isLyapunovStable_interior_of_eps_zero`.

## Formalization Notes

Theorem `\ref{inteqstab3iscd}`(b) in `arXiv:2504.18035v1` asserts that an interior equilibrium
is a saddle whenever the sufficient stability conditions of part (a) fail ("saddle otherwise").
This is false both when `x^*` violates the printed lower bound and when `x^* ≥ √(1 + αξ)`
(see `Errata.lean`); moreover, at small `ε` the equilibrium can undergo a Hopf bifurcation into an
unstable focus/node rather than a saddle. The exact saddle criterion proved here is
`Det J(E^*) < 0` (and in particular `1 + αξ - ξ < 0` when `ε = 0`), while unstable foci/nodes
(`Tr J(E^*) > 0` and `Det J(E^*) > 0`) are shown non-Lyapunov-stable via
`not_isLyapunovStable_interior_of_trace_pos_det_pos`.
-/

@[expose] public section

open Filter Matrix Polynomial Set
open scoped Topology

namespace Papers.arxiv_2504_18035

/-! ### 1. Jacobian Matrix and Fréchet Differentiability of `rescaledField` -/

section Jacobian

private lemma denom_pos' {α ξ : ℝ} (hα : 0 ≤ α) (hξ : 0 ≤ ξ) (x : ℝ) :
    0 < 1 + x ^ 2 + α * ξ := by
  nlinarith [sq_nonneg x, mul_nonneg hα hξ]

/-- Explicit `2 × 2` Jacobian matrix `J(x, y)` of `rescaledField γ δ m ε α ξ` at `(x, y)`. -/
noncomputable def rescaledJacobian (γ δ m ε α ξ x y : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    if i = 0 then
      if j = 0 then 1 - 2 * x / γ - 2 * x * y * (1 + α * ξ) / (1 + x ^ 2 + α * ξ) ^ 2
      else -(x ^ 2 / (1 + x ^ 2 + α * ξ))
    else
      if j = 0 then 2 * δ * x * y * (1 + (α - 1) * ξ) / (1 + x ^ 2 + α * ξ) ^ 2
      else δ * (x ^ 2 + ξ) / (1 + x ^ 2 + α * ξ) - m - 2 * ε * y

theorem rescaledJacobian_def (γ δ m ε α ξ x y : ℝ) :
    rescaledJacobian γ δ m ε α ξ x y =
      Matrix.of fun i j ↦
        if i = 0 then
          if j = 0 then 1 - 2 * x / γ - 2 * x * y * (1 + α * ξ) / (1 + x ^ 2 + α * ξ) ^ 2
          else -(x ^ 2 / (1 + x ^ 2 + α * ξ))
        else
          if j = 0 then 2 * δ * x * y * (1 + (α - 1) * ξ) / (1 + x ^ 2 + α * ξ) ^ 2
          else δ * (x ^ 2 + ξ) / (1 + x ^ 2 + α * ξ) - m - 2 * ε * y := rfl

@[simp, grind =]
theorem rescaledJacobian_apply_00 (γ δ m ε α ξ x y : ℝ) :
    rescaledJacobian γ δ m ε α ξ x y 0 0 =
      1 - 2 * x / γ - 2 * x * y * (1 + α * ξ) / (1 + x ^ 2 + α * ξ) ^ 2 := rfl

@[simp, grind =]
theorem rescaledJacobian_apply_01 (γ δ m ε α ξ x y : ℝ) :
    rescaledJacobian γ δ m ε α ξ x y 0 1 = -(x ^ 2 / (1 + x ^ 2 + α * ξ)) := rfl

@[simp, grind =]
theorem rescaledJacobian_apply_10 (γ δ m ε α ξ x y : ℝ) :
    rescaledJacobian γ δ m ε α ξ x y 1 0 =
      2 * δ * x * y * (1 + (α - 1) * ξ) / (1 + x ^ 2 + α * ξ) ^ 2 := rfl

@[simp, grind =]
theorem rescaledJacobian_apply_11 (γ δ m ε α ξ x y : ℝ) :
    rescaledJacobian γ δ m ε α ξ x y 1 1 =
      δ * (x ^ 2 + ξ) / (1 + x ^ 2 + α * ξ) - m - 2 * ε * y := rfl

/-- Fréchet differentiability of `rescaledField` with derivative `ODE.prodMatrixCLM` of
`rescaledJacobian` whenever `1 + p.1 ^ 2 + α * ξ ≠ 0` (in particular for all `0 ≤ α, 0 ≤ ξ`). -/
theorem hasFDerivAt_rescaledField {γ δ m ε α ξ : ℝ} {p : ℝ × ℝ}
    (hden : 1 + p.1 ^ 2 + α * ξ ≠ 0) :
    HasFDerivAt (rescaledField γ δ m ε α ξ)
      (ODE.prodMatrixCLM (rescaledJacobian γ δ m ε α ξ p.1 p.2)) p := by
  let fx : (ℝ × ℝ) →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ ℝ
  let fy : (ℝ × ℝ) →L[ℝ] ℝ := ContinuousLinearMap.snd ℝ ℝ ℝ
  have hx : HasFDerivAt (fun q : ℝ × ℝ ↦ q.1) fx p := fx.hasFDerivAt
  have hy : HasFDerivAt (fun q : ℝ × ℝ ↦ q.2) fy p := fy.hasFDerivAt
  have hx2 : HasFDerivAt (fun q : ℝ × ℝ ↦ q.1 ^ 2) ((2 * p.1) • fx) p := by
    have hm := (hasDerivAt_pow 2 p.1).comp_hasFDerivAt p hx
    refine hm.congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
    simp only [smul_apply, smul_eq_mul, fx]
    ring
  have hden_fd : HasFDerivAt (fun q : ℝ × ℝ ↦ 1 + q.1 ^ 2 + α * ξ) ((2 * p.1) • fx) p := by
    simpa using ((hasFDerivAt_const (1 : ℝ) p).fun_add hx2).fun_add (hasFDerivAt_const (α * ξ) p)
  have hden_inv : HasFDerivAt (fun q : ℝ × ℝ ↦ (1 + q.1 ^ 2 + α * ξ)⁻¹)
      ((-(2 * p.1) / (1 + p.1 ^ 2 + α * ξ) ^ 2) • fx) p := by
    have hm := (hasDerivAt_inv hden).comp_hasFDerivAt p hden_fd
    refine hm.congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
    simp only [smul_apply, smul_eq_mul, fx]
    field_simp [hden]
  have hy2 : HasFDerivAt (fun q : ℝ × ℝ ↦ q.2 ^ 2) ((2 * p.2) • fy) p := by
    have hm := (hasDerivAt_pow 2 p.2).comp_hasFDerivAt p hy
    refine hm.congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
    simp only [smul_apply, smul_eq_mul, fy]
    ring
  have h1_lin : HasFDerivAt (fun q : ℝ × ℝ ↦ q.1 * (1 - q.1 / γ))
      ((1 - 2 * p.1 / γ) • fx) p := by
    have hdiv : HasFDerivAt (fun q : ℝ × ℝ ↦ q.1 / γ) (γ⁻¹ • fx) p :=
      (hx.const_mul γ⁻¹).congr_of_eventuallyEq (Eventually.of_forall fun q ↦ div_eq_inv_mul q.1 γ)
    have hm := hx.fun_mul ((hasFDerivAt_const (1 : ℝ) p).fun_sub hdiv)
    refine hm.congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
    simp only [add_apply, sub_apply, smul_apply, zero_apply, smul_eq_mul, fx]
    ring
  have h1_rat : HasFDerivAt (fun q : ℝ × ℝ ↦ q.1 ^ 2 * q.2 / (1 + q.1 ^ 2 + α * ξ))
      ((2 * p.1 * p.2 * (1 + α * ξ) / (1 + p.1 ^ 2 + α * ξ) ^ 2) • fx +
        (p.1 ^ 2 / (1 + p.1 ^ 2 + α * ξ)) • fy) p := by
    have hnum := (hx2.fun_mul hy).fun_mul hden_inv
    refine (hnum.congr_of_eventuallyEq (Eventually.of_forall fun q ↦
      (div_eq_mul_inv _ _).symm)).congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
    simp only [add_apply, smul_apply, smul_eq_mul, fx, fy]
    field_simp [hden]
    ring
  have h1 : HasFDerivAt (fun q : ℝ × ℝ ↦ rescaledFst γ α ξ q.1 q.2)
      ((rescaledJacobian γ δ m ε α ξ p.1 p.2 0 0) • fx +
        (rescaledJacobian γ δ m ε α ξ p.1 p.2 0 1) • fy) p := by
    refine (h1_lin.fun_sub h1_rat).congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
    simp only [rescaledJacobian_apply_00, rescaledJacobian_apply_01,
      add_apply, sub_apply, smul_apply, smul_eq_mul, fx, fy]
    ring
  have h2_rat : HasFDerivAt
      (fun q : ℝ × ℝ ↦ δ * (q.1 ^ 2 + ξ) * q.2 / (1 + q.1 ^ 2 + α * ξ))
      ((2 * δ * p.1 * p.2 * (1 + (α - 1) * ξ) / (1 + p.1 ^ 2 + α * ξ) ^ 2) • fx +
        (δ * (p.1 ^ 2 + ξ) / (1 + p.1 ^ 2 + α * ξ)) • fy) p := by
    have hnum_x : HasFDerivAt (fun q : ℝ × ℝ ↦ δ * (q.1 ^ 2 + ξ))
        ((2 * δ * p.1) • fx) p := by
      have h0 : HasFDerivAt (fun q : ℝ × ℝ ↦ q.1 ^ 2 + ξ) ((2 * p.1) • fx) p := by
        simpa using hx2.fun_add (hasFDerivAt_const ξ p)
      refine (h0.const_mul δ).congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
      simp only [smul_apply, smul_eq_mul, fx]
      ring
    have hnum := (hnum_x.fun_mul hy).fun_mul hden_inv
    refine (hnum.congr_of_eventuallyEq (Eventually.of_forall fun q ↦
      (div_eq_mul_inv _ _).symm)).congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
    simp only [add_apply, smul_apply, smul_eq_mul, fx, fy]
    field_simp [hden]
    ring
  have h2 : HasFDerivAt (fun q : ℝ × ℝ ↦ rescaledSnd δ m ε α ξ q.1 q.2)
      ((rescaledJacobian γ δ m ε α ξ p.1 p.2 1 0) • fx +
        (rescaledJacobian γ δ m ε α ξ p.1 p.2 1 1) • fy) p := by
    have hlin := (hy.const_mul m).fun_add (hy2.const_mul ε)
    refine ((h2_rat.fun_sub hlin).congr_of_eventuallyEq (Eventually.of_forall fun q ↦ ?_))
      |>.congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
    · rw [rescaledSnd_def]; ring
    · simp only [rescaledJacobian_apply_10, rescaledJacobian_apply_11,
        add_apply, sub_apply, smul_apply, smul_eq_mul, fx, fy]
      ring
  exact h1.prodMk h2

/-- **Linearized planar instability (`tr > 0`, `det > 0`)**: if `f : ℝ × ℝ → ℝ × ℝ` has
equilibrium `f x₀ = 0`, is `C¹` near `x₀` with Fréchet derivative `ODE.prodMatrixCLM M`, and
satisfies `0 < M.trace` and `0 < M.det`, then `x₀` is not Lyapunov stable. Proved by applying the
Planar Indirect Lyapunov Theorem to the time-reversed vector field `-f` and reversing trajectories
starting near `x₀` back to `x₀`. -/
theorem not_isLyapunovStable_of_contDiffAt_trace_pos_det_pos {f : ℝ × ℝ → ℝ × ℝ}
    {M : Matrix (Fin 2) (Fin 2) ℝ} {x₀ : ℝ × ℝ}
    (hf0 : f x₀ = 0) (hf_c1 : ContDiffAt ℝ 1 f x₀)
    (hf' : HasFDerivAt f (ODE.prodMatrixCLM M) x₀)
    (htr : 0 < M.trace) (hdet : 0 < M.det) :
    ¬ ODE.IsLyapunovStable f x₀ := by
  have hneg0 : (-f) x₀ = 0 := by simp [hf0]
  have hclm : ODE.prodMatrixCLM (-M) = -(ODE.prodMatrixCLM M) :=
    ContinuousLinearMap.ext fun p ↦ by
      ext <;> simp only [ODE.prodMatrixCLM_apply, neg_apply,
        Matrix.neg_apply, Prod.fst_neg, Prod.snd_neg] <;> ring
  have hneg' : HasFDerivAt (-f) (ODE.prodMatrixCLM (-M)) x₀ := by
    rw [hclm]
    exact hf'.fun_neg
  have htr_neg : (-M).trace < 0 := by
    rw [Matrix.trace_fin_two]
    simp only [Matrix.neg_apply]
    linarith [show M.trace = M 0 0 + M 1 1 from Matrix.trace_fin_two M]
  have hdet_neg : 0 < (-M).det := by
    rw [Matrix.det_fin_two]
    simp only [Matrix.neg_apply]
    have heq : (-M 0 0) * (-M 1 1) - (-M 0 1) * (-M 1 0) = M 0 0 * M 1 1 - M 0 1 * M 1 0 := by
      ring
    rw [heq, ← Matrix.det_fin_two]
    exact hdet
  have h_las : ODE.IsLocallyAsymptoticallyStable (-f) x₀ :=
    ODE.isLocallyAsymptoticallyStable_of_hasFDerivAt_hurwitz hneg0 hneg' htr_neg hdet_neg
  have h_lyap : ODE.IsLyapunovStable (-f) x₀ := h_las.1
  obtain ⟨δ_att, hδ_att, hattr⟩ := h_las.2
  obtain ⟨K, U, hU, hK⟩ := hf_c1.exists_lipschitzOnWith
  obtain ⟨R, hR, hR_sub⟩ := Metric.mem_nhds_iff.mp hU
  let ρ : ℝ := min R δ_att
  have hρ : 0 < ρ := lt_min hR hδ_att
  have hneg_lip : LocallyLipschitzOn (Metric.ball x₀ R) (-f) := fun z hz ↦ by
    refine ⟨K, Metric.ball x₀ R, mem_nhdsWithin_of_mem_nhds (Metric.isOpen_ball.mem_nhds hz), ?_⟩
    intro a ha b hb
    simpa only [Pi.neg_apply, edist_neg_neg] using (hK.mono hR_sub) ha hb
  obtain ⟨δ₁, hδ₁, hδ₁_stab⟩ := h_lyap.2 (ρ / 2) (half_pos hρ)
  let r : ℝ := min (δ₁ / 2) (ρ / 4)
  have hr : 0 < r := lt_min (half_pos hδ₁) (by positivity)
  have hr_lt_δ₁ : r < δ₁ := (min_le_left _ _).trans_lt (half_lt_self hδ₁)
  have hr_le_half : r ≤ ρ / 2 := (min_le_right _ _).trans (by linarith)
  let y₀ : ℝ × ℝ := x₀ + (r, 0)
  have hy₀_norm : ‖y₀ - x₀‖ = r := by
    rw [show y₀ - x₀ = (r, (0 : ℝ)) by dsimp [y₀]; abel]
    change max |r| |(0 : ℝ)| = r
    rw [abs_of_pos hr, abs_zero, max_eq_left hr.le]
  have hy₀_mem : y₀ ∈ Metric.closedBall x₀ (ρ / 2) := by
    rw [Metric.mem_closedBall, dist_eq_norm, hy₀_norm]
    exact hr_le_half
  have htrap_sub : Metric.closedBall x₀ (ρ / 2) ⊆ Metric.ball x₀ R :=
    Metric.closedBall_subset_ball (by linarith [min_le_left R δ_att])
  obtain ⟨u, hu_sol, _⟩ := ODE.exists_globalForwardODESol_of_compact_trap Metric.isOpen_ball
    hneg_lip (isCompact_closedBall x₀ (ρ / 2)) htrap_sub hy₀_mem
    (fun T hT u hu t ht ↦ by
      have h0 : ‖u 0 - x₀‖ < δ₁ := by rwa [hu.apply_zero, hy₀_norm]
      have hlt := hδ₁_stab T hT u (hu.apply_zero.symm ▸ hu.mono_domain (subset_univ _)) h0 t ht
      rw [Metric.mem_closedBall, dist_eq_norm]
      exact hlt.le)
  have hu_univ : ODE.IsGlobalForwardODESol (-f) univ (u 0) u :=
    hu_sol.apply_zero.symm ▸ hu_sol.mono_domain (subset_univ _)
  have hu_init_att : ‖u 0 - x₀‖ < δ_att := by
    rw [hu_sol.apply_zero, hy₀_norm]
    have hρ_le : ρ ≤ δ_att := min_le_right _ _
    linarith [hr_le_half]
  have hu_lim : Tendsto u atTop (𝓝 x₀) := hattr u hu_univ hu_init_att
  intro hstab
  obtain ⟨δ, hδ, hstab_δ⟩ := hstab.2 (r / 2) (half_pos hr)
  obtain ⟨T₀, hT₀⟩ := Metric.tendsto_atTop.mp hu_lim δ hδ
  let T : ℝ := max T₀ 1
  have hT_nonneg : 0 ≤ T := zero_le_one.trans (le_max_right _ _)
  let x : ℝ → ℝ × ℝ := fun t ↦ u (T - t)
  have hx_sol : ODE.IsLocalForwardODESol f univ (x 0) T x := by
    refine ⟨hT_nonneg, rfl, fun _ _ ↦ mem_univ _, fun t ht ↦ ?_⟩
    have hmaps : MapsTo (fun s : ℝ ↦ T - s) (Icc 0 T) (Ici 0) :=
      fun _ hs ↦ sub_nonneg.mpr hs.2
    have hsub_d : HasDerivWithinAt (fun s : ℝ ↦ T - s) (-1) (Icc 0 T) t :=
      (((hasDerivAt_const t T).sub (hasDerivAt_id t)).congr_deriv (by ring)).hasDerivWithinAt
    have hd := (hu_univ.hasDerivWithinAt (sub_nonneg.mpr ht.2)).scomp t hsub_d hmaps
    refine hd.congr_deriv ?_
    rw [neg_one_smul, Pi.neg_apply, neg_neg]
  have hx_init : ‖x 0 - x₀‖ < δ := by
    change ‖u (T - 0) - x₀‖ < δ
    rw [sub_zero, ← dist_eq_norm]
    exact hT₀ T (le_max_left _ _)
  have hT_lt := hstab_δ T hT_nonneg x hx_sol hx_init T ⟨hT_nonneg, le_rfl⟩
  have hxT : x T = y₀ := by
    change u (T - T) = y₀
    rw [sub_self, hu_sol.apply_zero]
  rw [hxT, hy₀_norm] at hT_lt
  linarith

end Jacobian

/-! ### 2. Stability of Boundary Equilibria `E₀`, `E₁`, `E₂` (Lemmas 5.1–5.3) -/

section BoundaryStability

/-- Jacobian matrix at `E₀ = (0, 0)` (when `1 + α * ξ ≠ 0`) is diagonal with entries `1` and
`(δ * ξ - m * (1 + α * ξ)) / (1 + α * ξ)`. -/
theorem rescaledJacobian_eqZero {α ξ : ℝ} (hden : 1 + α * ξ ≠ 0) (γ δ m ε : ℝ) :
    rescaledJacobian γ δ m ε α ξ eqZero.1 eqZero.2 =
      Matrix.of fun i j ↦
        if i = j then (if i = 0 then 1 else (δ * ξ - m * (1 + α * ξ)) / (1 + α * ξ)) else 0 := by
  ext i j
  fin_cases i <;> fin_cases j
  · simp only [rescaledJacobian_apply_00, eqZero_fst, Fin.zero_eta, Fin.isValue, of_apply,
      ↓reduceIte]
    ring
  · simp only [rescaledJacobian_apply_01, eqZero_fst, Fin.zero_eta, Fin.isValue, Fin.mk_one,
      of_apply, ↓reduceIte, zero_ne_one]
    ring
  · simp only [rescaledJacobian_apply_10, eqZero_fst, eqZero_snd, Fin.mk_one, Fin.isValue,
      Fin.zero_eta, of_apply, ↓reduceIte, one_ne_zero]
    ring
  · simp only [rescaledJacobian_apply_11, eqZero_fst, eqZero_snd, Fin.mk_one, Fin.isValue,
      of_apply, ↓reduceIte, one_ne_zero, zero_pow two_ne_zero, zero_add, add_zero, mul_zero,
      sub_zero]
    rw [eq_div_iff hden]
    have hh : δ * ξ / (1 + α * ξ) * (1 + α * ξ) = δ * ξ := div_mul_cancel₀ _ hden
    linarith

theorem rescaledJacobian_eqZero_det {α ξ : ℝ} (hden : 1 + α * ξ ≠ 0) (γ δ m ε : ℝ) :
    (rescaledJacobian γ δ m ε α ξ eqZero.1 eqZero.2).det =
      (δ * ξ - m * (1 + α * ξ)) / (1 + α * ξ) := by
  rw [Matrix.det_fin_two, rescaledJacobian_eqZero hden]
  simp

theorem rescaledJacobian_eqZero_trace {α ξ : ℝ} (hden : 1 + α * ξ ≠ 0) (γ δ m ε : ℝ) :
    (rescaledJacobian γ δ m ε α ξ eqZero.1 eqZero.2).trace =
      1 + (δ * ξ - m * (1 + α * ξ)) / (1 + α * ξ) := by
  rw [Matrix.trace_fin_two, rescaledJacobian_eqZero hden]
  simp

/-- Characteristic roots of `J(E₀)` are `1` and `(δ * ξ - m * (1 + α * ξ)) / (1 + α * ξ)`
when `1 + α * ξ ≠ 0`. -/
theorem charpoly_rescaledJacobian_eqZero {α ξ : ℝ} (hden : 1 + α * ξ ≠ 0) (γ δ m ε : ℝ) (μ : ℂ) :
    ((rescaledJacobian γ δ m ε α ξ eqZero.1 eqZero.2).map Complex.ofReal).charpoly.eval μ = 0 ↔
      μ = 1 ∨ μ = (((δ * ξ - m * (1 + α * ξ)) / (1 + α * ξ) : ℝ) : ℂ) := by
  rw [ODE.isPlanarCharRoot_iff_charpoly, ODE.isPlanarCharRoot_iff, rescaledJacobian_eqZero hden]
  simp only [Matrix.of_apply, Fin.isValue, ↓reduceIte, zero_ne_one, one_ne_zero, mul_zero,
    sub_zero, one_mul, Complex.ofReal_add, Complex.ofReal_one]
  have hfac : μ ^ 2 - (1 + ((δ * ξ - m * (1 + α * ξ)) / (1 + α * ξ) : ℝ) : ℂ) * μ +
      (((δ * ξ - m * (1 + α * ξ)) / (1 + α * ξ) : ℝ) : ℂ) =
      (μ - 1) * (μ - (((δ * ξ - m * (1 + α * ξ)) / (1 + α * ξ) : ℝ) : ℂ)) := by
    push_cast; ring
  rw [hfac, mul_eq_zero, sub_eq_zero, sub_eq_zero]

/-- **Lemma 5.1 (unstable node eigenvalues)**: when `0 ≤ α, ξ` and
`0 < δ * ξ - m * (1 + α * ξ)`, both eigenvalues of `J(E₀)` are strictly positive. -/
theorem rescaledJacobian_eqZero_eigenvalues_pos_of_pos {δ m α ξ : ℝ}
    (hα : 0 ≤ α) (hξ : 0 ≤ ξ) (hpos : 0 < δ * ξ - m * (1 + α * ξ)) :
    0 < (1 : ℝ) ∧ 0 < (δ * ξ - m * (1 + α * ξ)) / (1 + α * ξ) :=
  ⟨one_pos, div_pos hpos (denom_pos' hα hξ 0 |>.trans_eq (by ring))⟩

/-- **Lemma 5.1 (unstable node instability)**: when `0 ≤ α, ξ` and
`0 < δ * ξ - m * (1 + α * ξ)`, `E₀ = (0, 0)` has `Tr J(E₀) > 0`, `Det J(E₀) > 0`, and is not
Lyapunov stable. -/
theorem not_isLyapunovStable_eqZero_unstableNode {γ δ m ε α ξ : ℝ}
    (hα : 0 ≤ α) (hξ : 0 ≤ ξ) (hpos : 0 < δ * ξ - m * (1 + α * ξ)) :
    0 < (rescaledJacobian γ δ m ε α ξ eqZero.1 eqZero.2).trace ∧
    0 < (rescaledJacobian γ δ m ε α ξ eqZero.1 eqZero.2).det ∧
    ¬ ODE.IsLyapunovStable (rescaledField γ δ m ε α ξ) eqZero := by
  have hc : 0 < 1 + α * ξ := by nlinarith [mul_nonneg hα hξ]
  have htr : 0 < (rescaledJacobian γ δ m ε α ξ eqZero.1 eqZero.2).trace := by
    rw [rescaledJacobian_eqZero_trace hc.ne']
    linarith [div_pos hpos hc]
  have hdet : 0 < (rescaledJacobian γ δ m ε α ξ eqZero.1 eqZero.2).det := by
    rw [rescaledJacobian_eqZero_det hc.ne']
    exact div_pos hpos hc
  have hc1 : ContDiffAt ℝ 1 (rescaledField γ δ m ε α ξ) eqZero :=
    (smooth_rescaledField hα hξ).contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top)
  exact ⟨htr, hdet, not_isLyapunovStable_of_contDiffAt_trace_pos_det_pos
    (rescaledField_eqZero γ δ m ε α ξ) hc1
    (hasFDerivAt_rescaledField (by simpa [eqZero_fst] using hc.ne')) htr hdet⟩

/-- **Lemma 5.1 (saddle part)**: when `0 ≤ α, ξ` and `δ * ξ - m * (1 + α * ξ) < 0`,
`E₀ = (0, 0)` has `Det J(E₀) < 0` and is a saddle (not Lyapunov stable). -/
theorem not_isLyapunovStable_eqZero_of_lt {γ δ m ε α ξ : ℝ}
    (hα : 0 ≤ α) (hξ : 0 ≤ ξ) (hlt : δ * ξ - m * (1 + α * ξ) < 0) :
    (rescaledJacobian γ δ m ε α ξ eqZero.1 eqZero.2).det < 0 ∧
    ¬ ODE.IsLyapunovStable (rescaledField γ δ m ε α ξ) eqZero := by
  have hc : 0 < 1 + α * ξ := by nlinarith [mul_nonneg hα hξ]
  have hdet : (rescaledJacobian γ δ m ε α ξ eqZero.1 eqZero.2).det < 0 := by
    rw [rescaledJacobian_eqZero_det hc.ne']
    exact div_neg_of_neg_of_pos hlt hc
  have hc1 : ContDiffAt ℝ 1 (rescaledField γ δ m ε α ξ) eqZero :=
    (smooth_rescaledField hα hξ).contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top)
  exact ⟨hdet, ODE.not_isLyapunovStable_of_contDiffAt_det_neg (rescaledField_eqZero γ δ m ε α ξ)
    hc1 (hasFDerivAt_rescaledField (by simpa [eqZero_fst] using hc.ne')) hdet⟩

/-- For all `0 < γ`, `E₀ = (0, 0)` is never Lyapunov stable (covering the saddle case `< 0`,
the degenerate case `= 0`, and the unstable node case `> 0`, because logistic solutions along the
invariant `x`-axis `y = 0` converge to `γ > 0`). -/
theorem not_isLyapunovStable_eqZero {γ δ m ε α ξ : ℝ} (hγ : 0 < γ) :
    ¬ ODE.IsLyapunovStable (rescaledField γ δ m ε α ξ) eqZero := by
  intro hstab
  obtain ⟨δ₀, hδ₀, hball⟩ := hstab.norm_lt_of_global (half_pos hγ)
  let x₀ : ℝ := min (γ / 2) (δ₀ / 2)
  have hx₀_pos : 0 < x₀ := lt_min (half_pos hγ) (half_pos hδ₀)
  have hx₀_lt : x₀ < δ₀ := (min_le_right _ _).trans_lt (half_lt_self hδ₀)
  let N : ℝ → ℝ := fun t ↦ γ * x₀ / (x₀ + (γ - x₀) * Real.exp (-t))
  have hD_pos : ∀ t ≥ 0, 0 < x₀ + (γ - x₀) * Real.exp (-t) := fun t ht ↦ by
    rw [show x₀ + (γ - x₀) * Real.exp (-t) =
      x₀ * (1 - Real.exp (-t)) + γ * Real.exp (-t) by ring]
    nlinarith [Real.exp_pos (-t), Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht)]
  have hN0 : N 0 = x₀ := by simp [N, mul_div_cancel_left₀ x₀ hγ.ne']
  have hN_sol : ∀ t ≥ 0, HasDerivWithinAt N (1 * N t * (1 - N t / γ)) (Ici 0) t := fun t ht ↦ by
    let E : ℝ := Real.exp (-t)
    let D : ℝ := x₀ + (γ - x₀) * E
    have hDne : D ≠ 0 := (hD_pos t ht).ne'
    have hD_d : HasDerivAt (fun s : ℝ ↦ x₀ + (γ - x₀) * Real.exp (-s)) ((γ - x₀) * (-E)) t :=
      (((hasDerivAt_id t).fun_neg.exp.congr_deriv (by simp [E])).const_mul (γ - x₀)).const_add x₀
    refine (((hasDerivAt_const t (γ * x₀)).div hD_d hDne).congr_deriv ?_).hasDerivWithinAt
    change (0 * D - γ * x₀ * ((γ - x₀) * -E)) / D ^ 2 = 1 * (γ * x₀ / D) * (1 - (γ * x₀ / D) / γ)
    field_simp [hDne, hγ.ne']
    dsimp [D]
    ring
  have hlog := ODE.eq_logistic_of_hasDerivWithinAt one_pos hγ (hN0 ▸ hx₀_pos)
    (fun t ht ↦ by simpa only [neg_one_mul] using hN_sol t ht)
  let z : ℝ → ℝ × ℝ := fun t ↦ (N t, 0)
  have hz_sol : ODE.IsGlobalForwardODESol (rescaledField γ δ m ε α ξ) univ (x₀, 0) z :=
    ⟨by simp [z, hN0], fun _ _ ↦ mem_univ _, fun t ht ↦ by
      have hd : HasDerivWithinAt z (1 * N t * (1 - N t / γ), 0) (Ici 0) t :=
        (hN_sol t ht).prodMk (hasDerivWithinAt_const t (Ici 0) (0 : ℝ))
      refine hd.congr_deriv ?_
      rw [rescaledField_apply, rescaledFst_def, rescaledSnd_def]
      simp only [mul_zero, zero_div, sub_zero, zero_pow two_ne_zero, one_mul]⟩
  have hinit : ‖z 0 - eqZero‖ < δ₀ := by
    change ‖(N 0, (0 : ℝ)) - (0, 0)‖ < δ₀
    rw [Prod.mk_sub_mk, sub_zero, sub_zero, hN0, Prod.norm_def, Real.norm_eq_abs,
      Real.norm_eq_abs, abs_zero, abs_of_pos hx₀_pos, max_eq_left hx₀_pos.le]
    exact hx₀_lt
  have hlt : ∀ t ≥ 0, N t < γ / 2 := fun t ht ↦ by
    have hb := hball z (by simpa [z, hN0] using hz_sol) hinit t ht
    have h1 : |N t| ≤ ‖z t - eqZero‖ := by
      rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
      simpa only [z, Prod.fst_sub, eqZero_fst, sub_zero] using
        le_max_left |(z t - eqZero).1| |(z t - eqZero).2|
    rw [abs_of_pos (hlog.2.1 t ht)] at h1
    exact h1.trans_lt hb
  have hlim : γ ≤ γ / 2 := le_of_tendsto hlog.2.2
    (by filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht; exact (hlt t ht).le)
  linarith

/-- Jacobian matrix at `E₁ = (γ, 0)` when `γ ≠ 0` and `1 + γ^2 + α * ξ ≠ 0`. -/
theorem rescaledJacobian_eqOne {γ α ξ : ℝ} (hγ : γ ≠ 0) (hden : 1 + γ ^ 2 + α * ξ ≠ 0)
    (δ m ε : ℝ) :
    rescaledJacobian γ δ m ε α ξ (eqOne γ).1 (eqOne γ).2 =
      Matrix.of fun i j ↦
        if i = 0 then
          if j = 0 then -1 else -(γ ^ 2 / (1 + γ ^ 2 + α * ξ))
        else
          if j = 0 then 0
          else ((δ - m) * γ ^ 2 + δ * ξ - m * (1 + α * ξ)) / (1 + γ ^ 2 + α * ξ) := by
  ext i j
  fin_cases i <;> fin_cases j
  · simp only [rescaledJacobian_apply_00, eqOne_fst, eqOne_snd, Fin.zero_eta, Fin.isValue,
      of_apply, ↓reduceIte]
    field_simp [hγ]
    ring
  · simp only [rescaledJacobian_apply_01, eqOne_fst, Fin.zero_eta, Fin.isValue, Fin.mk_one,
      of_apply, ↓reduceIte, one_ne_zero]
  · simp only [rescaledJacobian_apply_10, eqOne_fst, eqOne_snd, Fin.mk_one, Fin.isValue,
      Fin.zero_eta, of_apply, ↓reduceIte, one_ne_zero]
    ring
  · simp only [rescaledJacobian_apply_11, eqOne_fst, eqOne_snd, Fin.mk_one, Fin.isValue,
      of_apply, ↓reduceIte, one_ne_zero, mul_zero, sub_zero]
    rw [eq_div_iff hden]
    have h1 : δ * (γ ^ 2 + ξ) / (1 + γ ^ 2 + α * ξ) * (1 + γ ^ 2 + α * ξ) = δ * (γ ^ 2 + ξ) :=
      div_mul_cancel₀ _ hden
    linarith

theorem rescaledJacobian_eqOne_det {γ α ξ : ℝ} (hγ : γ ≠ 0) (hden : 1 + γ ^ 2 + α * ξ ≠ 0)
    (δ m ε : ℝ) :
    (rescaledJacobian γ δ m ε α ξ (eqOne γ).1 (eqOne γ).2).det =
      -(((δ - m) * γ ^ 2 + δ * ξ - m * (1 + α * ξ)) / (1 + γ ^ 2 + α * ξ)) := by
  rw [Matrix.det_fin_two, rescaledJacobian_eqOne hγ hden]
  simp

theorem rescaledJacobian_eqOne_trace {γ α ξ : ℝ} (hγ : γ ≠ 0) (hden : 1 + γ ^ 2 + α * ξ ≠ 0)
    (δ m ε : ℝ) :
    (rescaledJacobian γ δ m ε α ξ (eqOne γ).1 (eqOne γ).2).trace =
      -1 + ((δ - m) * γ ^ 2 + δ * ξ - m * (1 + α * ξ)) / (1 + γ ^ 2 + α * ξ) := by
  rw [Matrix.trace_fin_two, rescaledJacobian_eqOne hγ hden]
  simp

/-- Characteristic roots of `J(E₁)` are `-1` and
`((δ - m) * γ^2 + δ * ξ - m * (1 + α * ξ)) / (1 + γ^2 + α * ξ)`. -/
theorem charpoly_rescaledJacobian_eqOne {γ α ξ : ℝ} (hγ : γ ≠ 0) (hden : 1 + γ ^ 2 + α * ξ ≠ 0)
    (δ m ε : ℝ) (μ : ℂ) :
    ((rescaledJacobian γ δ m ε α ξ (eqOne γ).1 (eqOne γ).2).map Complex.ofReal).charpoly.eval μ =
        0 ↔
      μ = -1 ∨
        μ = ((((δ - m) * γ ^ 2 + δ * ξ - m * (1 + α * ξ)) / (1 + γ ^ 2 + α * ξ) : ℝ) : ℂ) := by
  rw [ODE.isPlanarCharRoot_iff_charpoly, ODE.isPlanarCharRoot_iff, rescaledJacobian_eqOne hγ hden]
  simp only [Matrix.of_apply, Fin.isValue, ↓reduceIte, one_ne_zero, mul_zero,
    sub_zero, Complex.ofReal_add, Complex.ofReal_neg, Complex.ofReal_one, Complex.ofReal_mul]
  have hfac : μ ^ 2 -
      ((-1 + (((δ - m) * γ ^ 2 + δ * ξ - m * (1 + α * ξ)) / (1 + γ ^ 2 + α * ξ) : ℝ) : ℂ)) * μ +
      ((-1 * ((((δ - m) * γ ^ 2 + δ * ξ - m * (1 + α * ξ)) / (1 + γ ^ 2 + α * ξ)) : ℝ) : ℂ)) =
      (μ + 1) * (μ - ((((δ - m) * γ ^ 2 + δ * ξ - m * (1 + α * ξ)) /
        (1 + γ ^ 2 + α * ξ) : ℝ) : ℂ)) := by
    push_cast; ring
  rw [hfac, mul_eq_zero, add_eq_zero_iff_eq_neg, sub_eq_zero]

/-- **Lemma 5.2 (stable node part)**: when `0 < γ`, `0 ≤ α, ξ`, and
`δ * ξ - m * (1 + α * ξ) < -(δ - m) * γ^2`, `E₁ = (γ, 0)` is locally asymptotically stable
(with both real eigenvalues strictly negative). -/
theorem isLocallyAsymptoticallyStable_eqOne {γ δ m ε α ξ : ℝ}
    (hγ : 0 < γ) (hα : 0 ≤ α) (hξ : 0 ≤ ξ)
    (hlt : δ * ξ - m * (1 + α * ξ) < -(δ - m) * γ ^ 2) :
    ODE.IsLocallyAsymptoticallyStable (rescaledField γ δ m ε α ξ) (eqOne γ) := by
  have hden : 0 < 1 + γ ^ 2 + α * ξ := denom_pos' hα hξ γ
  have hnum : (δ - m) * γ ^ 2 + δ * ξ - m * (1 + α * ξ) < 0 := by linarith
  have hlam : ((δ - m) * γ ^ 2 + δ * ξ - m * (1 + α * ξ)) / (1 + γ ^ 2 + α * ξ) < 0 :=
    div_neg_of_neg_of_pos hnum hden
  have htr : (rescaledJacobian γ δ m ε α ξ (eqOne γ).1 (eqOne γ).2).trace < 0 := by
    rw [rescaledJacobian_eqOne_trace hγ.ne' hden.ne']
    linarith
  have hdet : 0 < (rescaledJacobian γ δ m ε α ξ (eqOne γ).1 (eqOne γ).2).det := by
    rw [rescaledJacobian_eqOne_det hγ.ne' hden.ne']
    linarith
  exact ODE.isLocallyAsymptoticallyStable_of_hasFDerivAt_hurwitz
    (rescaledField_eqOne hγ.ne' δ m ε α ξ) (hasFDerivAt_rescaledField hden.ne') htr hdet

/-- **Lemma 5.2 (saddle part)**: when `0 < γ`, `0 ≤ α, ξ`, and
`-(δ - m) * γ^2 < δ * ξ - m * (1 + α * ξ)`, `E₁ = (γ, 0)` has `Det J(E₁) < 0` and is a saddle
(not Lyapunov stable). -/
theorem not_isLyapunovStable_eqOne {γ δ m ε α ξ : ℝ}
    (hγ : 0 < γ) (hα : 0 ≤ α) (hξ : 0 ≤ ξ)
    (hgt : -(δ - m) * γ ^ 2 < δ * ξ - m * (1 + α * ξ)) :
    (rescaledJacobian γ δ m ε α ξ (eqOne γ).1 (eqOne γ).2).det < 0 ∧
    ¬ ODE.IsLyapunovStable (rescaledField γ δ m ε α ξ) (eqOne γ) := by
  have hden : 0 < 1 + γ ^ 2 + α * ξ := denom_pos' hα hξ γ
  have hnum : 0 < (δ - m) * γ ^ 2 + δ * ξ - m * (1 + α * ξ) := by linarith
  have hdet : (rescaledJacobian γ δ m ε α ξ (eqOne γ).1 (eqOne γ).2).det < 0 := by
    rw [rescaledJacobian_eqOne_det hγ.ne' hden.ne']
    exact neg_lt_zero.mpr (div_pos hnum hden)
  have hc1 : ContDiffAt ℝ 1 (rescaledField γ δ m ε α ξ) (eqOne γ) :=
    (smooth_rescaledField hα hξ).contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top)
  exact ⟨hdet, ODE.not_isLyapunovStable_of_contDiffAt_det_neg
    (rescaledField_eqOne hγ.ne' δ m ε α ξ) hc1 (hasFDerivAt_rescaledField hden.ne') hdet⟩

/-- **Section 5 (`ξ = 0`, stable node at `E₁`)**: in the absence of additional food (`ξ = 0`),
`E₁ = (γ, 0)` is locally asymptotically stable whenever `(δ - m) * γ ^ 2 < m`. -/
theorem isLocallyAsymptoticallyStable_eqOne_noAddFood {γ δ m ε α : ℝ}
    (hγ : 0 < γ) (hlt : (δ - m) * γ ^ 2 < m) :
    ODE.IsLocallyAsymptoticallyStable (rescaledField γ δ m ε α 0) (eqOne γ) := by
  have heq : rescaledField γ δ m ε α 0 = rescaledField γ δ m ε 0 0 := by
    ext p <;> simp [rescaledField_def, rescaledFst_def, rescaledSnd_def]
  rw [heq]
  exact isLocallyAsymptoticallyStable_eqOne hγ le_rfl le_rfl (by linarith)

/-- **Section 5 (`ξ = 0`, saddle at `E₁`)**: in the absence of additional food (`ξ = 0`),
`E₁ = (γ, 0)` has `Det J(E₁) < 0` and is a saddle (not Lyapunov stable) whenever
`m < (δ - m) * γ ^ 2`. -/
theorem not_isLyapunovStable_eqOne_noAddFood {γ δ m ε α : ℝ}
    (hγ : 0 < γ) (hgt : m < (δ - m) * γ ^ 2) :
    (rescaledJacobian γ δ m ε α 0 (eqOne γ).1 (eqOne γ).2).det < 0 ∧
    ¬ ODE.IsLyapunovStable (rescaledField γ δ m ε α 0) (eqOne γ) := by
  have heqF : rescaledField γ δ m ε α 0 = rescaledField γ δ m ε 0 0 := by
    ext p <;> simp [rescaledField_def, rescaledFst_def, rescaledSnd_def]
  have heqJ : rescaledJacobian γ δ m ε α 0 (eqOne γ).1 (eqOne γ).2 =
      rescaledJacobian γ δ m ε 0 0 (eqOne γ).1 (eqOne γ).2 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [rescaledJacobian_apply_00, rescaledJacobian_apply_01, rescaledJacobian_apply_10,
        rescaledJacobian_apply_11]
  rw [heqF, heqJ]
  exact not_isLyapunovStable_eqOne hγ le_rfl le_rfl (by linarith)

/-- Jacobian matrix at `E₂ = (0, (δ * ξ - m * (1 + α * ξ)) / (ε * (1 + α * ξ)))` when `ε ≠ 0`
and `1 + α * ξ ≠ 0`. -/
theorem rescaledJacobian_eqTwo {δ m ε α ξ : ℝ} (hε : ε ≠ 0) (hden : 1 + α * ξ ≠ 0) (γ : ℝ) :
    rescaledJacobian γ δ m ε α ξ (eqTwo δ m ε α ξ).1 (eqTwo δ m ε α ξ).2 =
      Matrix.of fun i j ↦
        if i = j then (if i = 0 then 1 else -((δ * ξ - m * (1 + α * ξ)) / (1 + α * ξ))) else 0 := by
  ext i j
  fin_cases i <;> fin_cases j
  · simp only [rescaledJacobian_apply_00, eqTwo_fst, Fin.zero_eta, Fin.isValue, of_apply,
      ↓reduceIte]
    ring
  · simp only [rescaledJacobian_apply_01, eqTwo_fst, Fin.zero_eta, Fin.isValue, Fin.mk_one,
      of_apply, ↓reduceIte, zero_ne_one]
    ring
  · simp only [rescaledJacobian_apply_10, eqTwo_fst, eqTwo_snd, Fin.mk_one, Fin.isValue,
      Fin.zero_eta, of_apply, ↓reduceIte, one_ne_zero]
    ring
  · simp only [rescaledJacobian_apply_11, eqTwo_fst, eqTwo_snd, Fin.mk_one, Fin.isValue,
      of_apply, ↓reduceIte, one_ne_zero, zero_pow two_ne_zero, zero_add, add_zero]
    have h1 : 2 * ε * ((δ * ξ - m * (1 + α * ξ)) / (ε * (1 + α * ξ))) =
        2 * (δ * ξ - m * (1 + α * ξ)) / (1 + α * ξ) := by
      field_simp [hε, hden]
    rw [h1]
    apply mul_right_cancel₀ hden
    have hh : δ * ξ / (1 + α * ξ) * (1 + α * ξ) = δ * ξ := div_mul_cancel₀ _ hden
    have hh2 : 2 * (δ * ξ - m * (1 + α * ξ)) / (1 + α * ξ) * (1 + α * ξ) =
        2 * (δ * ξ - m * (1 + α * ξ)) := div_mul_cancel₀ _ hden
    have hh3 : -((δ * ξ - m * (1 + α * ξ)) / (1 + α * ξ)) * (1 + α * ξ) =
        -(δ * ξ - m * (1 + α * ξ)) := by
      rw [neg_mul, div_mul_cancel₀ _ hden]
    linarith

theorem rescaledJacobian_eqTwo_det {δ m ε α ξ : ℝ} (hε : ε ≠ 0) (hden : 1 + α * ξ ≠ 0) (γ : ℝ) :
    (rescaledJacobian γ δ m ε α ξ (eqTwo δ m ε α ξ).1 (eqTwo δ m ε α ξ).2).det =
      -((δ * ξ - m * (1 + α * ξ)) / (1 + α * ξ)) := by
  rw [Matrix.det_fin_two, rescaledJacobian_eqTwo hε hden]
  simp

/-- Characteristic roots of `J(E₂)` are `1` and `-((δ * ξ - m * (1 + α * ξ)) / (1 + α * ξ))`
when `ε ≠ 0` and `1 + α * ξ ≠ 0`. -/
theorem charpoly_rescaledJacobian_eqTwo {δ m ε α ξ : ℝ} (hε : ε ≠ 0) (hden : 1 + α * ξ ≠ 0)
    (γ : ℝ) (μ : ℂ) :
    ((rescaledJacobian γ δ m ε α ξ (eqTwo δ m ε α ξ).1 (eqTwo δ m ε α ξ).2).map
        Complex.ofReal).charpoly.eval μ = 0 ↔
      μ = 1 ∨ μ = ((-((δ * ξ - m * (1 + α * ξ)) / (1 + α * ξ)) : ℝ) : ℂ) := by
  rw [ODE.isPlanarCharRoot_iff_charpoly, ODE.isPlanarCharRoot_iff,
    rescaledJacobian_eqTwo hε hden]
  simp only [Matrix.of_apply, Fin.isValue, ↓reduceIte, zero_ne_one, one_ne_zero, mul_zero,
    sub_zero, one_mul, Complex.ofReal_add, Complex.ofReal_one]
  have hfac : μ ^ 2 - (1 + ((-((δ * ξ - m * (1 + α * ξ)) / (1 + α * ξ)) : ℝ) : ℂ)) * μ +
      ((-((δ * ξ - m * (1 + α * ξ)) / (1 + α * ξ)) : ℝ) : ℂ) =
      (μ - 1) * (μ - ((-((δ * ξ - m * (1 + α * ξ)) / (1 + α * ξ)) : ℝ) : ℂ)) := by
    push_cast; ring
  rw [hfac, mul_eq_zero, sub_eq_zero, sub_eq_zero]

/-- **Lemma 5.3**: when `0 < ε`, `0 ≤ α, ξ`, and `0 < δ * ξ - m * (1 + α * ξ)`, `E₂` lies on the
positive `y`-axis, satisfies `Det J(E₂) < 0`, and is a saddle (not Lyapunov stable). -/
theorem not_isLyapunovStable_eqTwo_of_pos {γ δ m ε α ξ : ℝ}
    (hε : 0 < ε) (hα : 0 ≤ α) (hξ : 0 ≤ ξ) (hpos : 0 < δ * ξ - m * (1 + α * ξ)) :
    0 < (eqTwo δ m ε α ξ).2 ∧
    (rescaledJacobian γ δ m ε α ξ (eqTwo δ m ε α ξ).1 (eqTwo δ m ε α ξ).2).det < 0 ∧
    ¬ ODE.IsLyapunovStable (rescaledField γ δ m ε α ξ) (eqTwo δ m ε α ξ) := by
  have hc : 0 < 1 + α * ξ := by nlinarith [mul_nonneg hα hξ]
  have hdet : (rescaledJacobian γ δ m ε α ξ (eqTwo δ m ε α ξ).1 (eqTwo δ m ε α ξ).2).det < 0 := by
    rw [rescaledJacobian_eqTwo_det hε.ne' hc.ne']
    exact neg_lt_zero.mpr (div_pos hpos hc)
  have hc1 : ContDiffAt ℝ 1 (rescaledField γ δ m ε α ξ) (eqTwo δ m ε α ξ) :=
    (smooth_rescaledField hα hξ).contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top)
  exact ⟨(eqTwo_snd_pos_iff hε hα hξ).mpr hpos, hdet,
    ODE.not_isLyapunovStable_of_contDiffAt_det_neg (rescaledField_eqTwo hε.ne' hc.ne' γ) hc1
      (hasFDerivAt_rescaledField (by simpa [eqTwo_fst] using hc.ne')) hdet⟩

/-- `E₂` is never Lyapunov stable whenever it lies in `nonnegQuad` (`0 ≤ δ * ξ - m * (1 + α * ξ)`),
including the degenerate case `E₂ = E₀` when `δ * ξ - m * (1 + α * ξ) = 0`. -/
theorem not_isLyapunovStable_eqTwo_of_nonneg {γ δ m ε α ξ : ℝ}
    (hγ : 0 < γ) (hε : 0 < ε) (hα : 0 ≤ α) (hξ : 0 ≤ ξ)
    (hnn : 0 ≤ δ * ξ - m * (1 + α * ξ)) :
    ¬ ODE.IsLyapunovStable (rescaledField γ δ m ε α ξ) (eqTwo δ m ε α ξ) := by
  rcases eq_or_lt_of_le hnn with h0 | hpos
  · have heq : eqTwo δ m ε α ξ = eqZero := by
      ext <;> simp [eqTwo_fst, eqTwo_snd, eqZero_fst, eqZero_snd, ← h0]
    rw [heq]
    exact not_isLyapunovStable_eqZero hγ
  · exact (not_isLyapunovStable_eqTwo_of_pos hε hα hξ hpos).2.2

end BoundaryStability

/-! ### 3. Stability of Interior Equilibria (Subsection 5.1, Theorem `\ref{inteqstab3iscd}`) -/

section InteriorStability

/-- **Determinant formula `\eqref{3iscdintdet}`**: at any equilibrium `(x, y) ∈ posQuad`
(and more generally any positive equilibrium with `0 ≤ ε`),
`Det J(x, y) = 2δ x³ y (1 + αξ - ξ) / (1 + x² + αξ)³`
`+ ε x y (1/γ + (1 + αξ - x²) y / (1 + x² + αξ)²)`. -/
theorem rescaledJacobian_det_eq_of_interior {γ δ m ε α ξ x y : ℝ}
    (hγ : γ ≠ 0) (hα : 0 ≤ α) (hξ : 0 ≤ ξ) (hx : x ≠ 0) (hy : y ≠ 0)
    (heq : rescaledField γ δ m ε α ξ (x, y) = 0) :
    (rescaledJacobian γ δ m ε α ξ x y).det =
      2 * δ * x ^ 3 * y * (1 + α * ξ - ξ) / (1 + x ^ 2 + α * ξ) ^ 3 +
        ε * x * y * (1 / γ + (1 + α * ξ - x ^ 2) * y / (1 + x ^ 2 + α * ξ) ^ 2) := by
  have hden : 1 + x ^ 2 + α * ξ ≠ 0 := (denom_pos' hα hξ x).ne'
  have hfst : x * (1 - x / γ) - x ^ 2 * y / (1 + x ^ 2 + α * ξ) = 0 := by
    simpa [rescaledField_apply, rescaledFst_def] using congrArg Prod.fst heq
  have hsnd : δ * (x ^ 2 + ξ) * y / (1 + x ^ 2 + α * ξ) - m * y - ε * y ^ 2 = 0 := by
    simpa [rescaledField_apply, rescaledSnd_def] using congrArg Prod.snd heq
  have hx_eq : 1 - x / γ = x * y / (1 + x ^ 2 + α * ξ) := by
    have hmul : x * ((1 - x / γ) - x * y / (1 + x ^ 2 + α * ξ)) = 0 := by
      linarith [show x * ((1 - x / γ) - x * y / (1 + x ^ 2 + α * ξ)) =
        x * (1 - x / γ) - x ^ 2 * y / (1 + x ^ 2 + α * ξ) by ring]
    exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hx)
  have hy_eq : δ * (x ^ 2 + ξ) / (1 + x ^ 2 + α * ξ) - m - ε * y = 0 := by
    have hmul : y * (δ * (x ^ 2 + ξ) / (1 + x ^ 2 + α * ξ) - m - ε * y) = 0 := by
      linarith [show y * (δ * (x ^ 2 + ξ) / (1 + x ^ 2 + α * ξ) - m - ε * y) =
        δ * (x ^ 2 + ξ) * y / (1 + x ^ 2 + α * ξ) - m * y - ε * y ^ 2 by ring]
    exact (mul_eq_zero.mp hmul).resolve_left hy
  have hJ00 : rescaledJacobian γ δ m ε α ξ x y 0 0 =
      -(x / γ) + x * y * (x ^ 2 - 1 - α * ξ) / (1 + x ^ 2 + α * ξ) ^ 2 := by
    rw [rescaledJacobian_apply_00]
    have h1 : 1 - 2 * x / γ = (1 - x / γ) - x / γ := by ring
    rw [h1, hx_eq]
    field_simp [hden, hγ]
    ring
  have hJ11 : rescaledJacobian γ δ m ε α ξ x y 1 1 = -(ε * y) := by
    rw [rescaledJacobian_apply_11]
    linarith [hy_eq]
  rw [Matrix.det_fin_two, hJ00, hJ11, rescaledJacobian_apply_01, rescaledJacobian_apply_10]
  field_simp [hden, hγ]
  ring

/-- **Trace formula `\eqref{3iscdinttr}`**: at any equilibrium `(x, y)` with `x ≠ 0, y ≠ 0`,
`Tr J(x, y) = -ε y - x / γ + x y (x² - 1 - αξ) / (1 + x² + αξ)²`. -/
theorem rescaledJacobian_trace_eq_of_interior {γ δ m ε α ξ x y : ℝ}
    (hγ : γ ≠ 0) (hα : 0 ≤ α) (hξ : 0 ≤ ξ) (hx : x ≠ 0) (hy : y ≠ 0)
    (heq : rescaledField γ δ m ε α ξ (x, y) = 0) :
    (rescaledJacobian γ δ m ε α ξ x y).trace =
      -(ε * y) - x / γ + x * y * (x ^ 2 - 1 - α * ξ) / (1 + x ^ 2 + α * ξ) ^ 2 := by
  have hden : 1 + x ^ 2 + α * ξ ≠ 0 := (denom_pos' hα hξ x).ne'
  have hfst : x * (1 - x / γ) - x ^ 2 * y / (1 + x ^ 2 + α * ξ) = 0 := by
    simpa [rescaledField_apply, rescaledFst_def] using congrArg Prod.fst heq
  have hsnd : δ * (x ^ 2 + ξ) * y / (1 + x ^ 2 + α * ξ) - m * y - ε * y ^ 2 = 0 := by
    simpa [rescaledField_apply, rescaledSnd_def] using congrArg Prod.snd heq
  have hx_eq : 1 - x / γ = x * y / (1 + x ^ 2 + α * ξ) := by
    have hmul : x * ((1 - x / γ) - x * y / (1 + x ^ 2 + α * ξ)) = 0 := by
      linarith [show x * ((1 - x / γ) - x * y / (1 + x ^ 2 + α * ξ)) =
        x * (1 - x / γ) - x ^ 2 * y / (1 + x ^ 2 + α * ξ) by ring]
    exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hx)
  have hy_eq : δ * (x ^ 2 + ξ) / (1 + x ^ 2 + α * ξ) - m - ε * y = 0 := by
    have hmul : y * (δ * (x ^ 2 + ξ) / (1 + x ^ 2 + α * ξ) - m - ε * y) = 0 := by
      linarith [show y * (δ * (x ^ 2 + ξ) / (1 + x ^ 2 + α * ξ) - m - ε * y) =
        δ * (x ^ 2 + ξ) * y / (1 + x ^ 2 + α * ξ) - m * y - ε * y ^ 2 by ring]
    exact (mul_eq_zero.mp hmul).resolve_left hy
  rw [Matrix.trace_fin_two, rescaledJacobian_apply_00, rescaledJacobian_apply_11]
  have h1 : 1 - 2 * x / γ = (1 - x / γ) - x / γ := by ring
  rw [h1, hx_eq]
  have h11 : δ * (x ^ 2 + ξ) / (1 + x ^ 2 + α * ξ) - m - 2 * ε * y = -(ε * y) := by linarith
  rw [h11]
  field_simp [hden, hγ]
  ring

/-- Positivity of `Det J(E^*)` and negativity of `Tr J(E^*)` when `0 < 1 + α * ξ - ξ` and
`x^2 < 1 + α * ξ` (valid for all `0 ≤ ε`). -/
theorem rescaledJacobian_hurwitz_of_interior {γ δ m ε α ξ x y : ℝ}
    (hγ : 0 < γ) (hδ : 0 < δ) (hε : 0 ≤ ε) (hα : 0 ≤ α) (hξ : 0 ≤ ξ)
    (hx : 0 < x) (hy : 0 < y) (heq : rescaledField γ δ m ε α ξ (x, y) = 0)
    (h1 : 0 < 1 + α * ξ - ξ) (h2 : x ^ 2 < 1 + α * ξ) :
    (rescaledJacobian γ δ m ε α ξ x y).trace < 0 ∧
    0 < (rescaledJacobian γ δ m ε α ξ x y).det := by
  have hden : 0 < 1 + x ^ 2 + α * ξ := denom_pos' hα hξ x
  rw [rescaledJacobian_trace_eq_of_interior hγ.ne' hα hξ hx.ne' hy.ne' heq,
    rescaledJacobian_det_eq_of_interior hγ.ne' hα hξ hx.ne' hy.ne' heq]
  constructor
  · have ht1 : 0 ≤ ε * y := mul_nonneg hε hy.le
    have ht2 : 0 < x / γ := div_pos hx hγ
    have ht3 : x * y * (x ^ 2 - 1 - α * ξ) / (1 + x ^ 2 + α * ξ) ^ 2 < 0 :=
      div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (mul_pos hx hy) (by linarith))
        (sq_pos_of_pos hden)
    linarith
  · have hd1 : 0 < 2 * δ * x ^ 3 * y * (1 + α * ξ - ξ) / (1 + x ^ 2 + α * ξ) ^ 3 :=
      div_pos (mul_pos (mul_pos (mul_pos (by positivity) (pow_pos hx 3)) hy) h1) (pow_pos hden 3)
    have hd2 : 0 ≤ ε * x * y * (1 / γ + (1 + α * ξ - x ^ 2) * y / (1 + x ^ 2 + α * ξ) ^ 2) := by
      have hsub : 0 ≤ (1 + α * ξ - x ^ 2) * y / (1 + x ^ 2 + α * ξ) ^ 2 :=
        div_nonneg (mul_nonneg (by linarith) hy.le) (sq_nonneg _)
      exact mul_nonneg (mul_nonneg (mul_nonneg hε hx.le) hy.le)
        (add_nonneg (div_nonneg zero_le_one hγ.le) hsub)
    linarith

/-- **Theorem `\ref{inteqstab3iscd}`(a) (Local asymptotic stability of `E^*`)**:
any interior equilibrium `(x, y) ∈ posQuad` satisfying `1 + α * ξ - ξ > 0` and
`x < min (Real.sqrt (1 + α * ξ)) γ` (with `0 < γ, δ`, `0 ≤ ε, α, ξ`) is locally asymptotically
stable. -/
theorem isLocallyAsymptoticallyStable_interior {γ δ m ε α ξ x y : ℝ}
    (hγ : 0 < γ) (hδ : 0 < δ) (hε : 0 ≤ ε) (hα : 0 ≤ α) (hξ : 0 ≤ ξ)
    (hx : 0 < x) (hy : 0 < y) (heq : rescaledField γ δ m ε α ξ (x, y) = 0)
    (h1 : 0 < 1 + α * ξ - ξ) (h2 : x < min (Real.sqrt (1 + α * ξ)) γ) :
    ODE.IsLocallyAsymptoticallyStable (rescaledField γ δ m ε α ξ) (x, y) := by
  have hrt : x < Real.sqrt (1 + α * ξ) := h2.trans_le (min_le_left _ _)
  have hsq : x ^ 2 < 1 + α * ξ := by
    have hc : 0 ≤ 1 + α * ξ := by nlinarith [mul_nonneg hα hξ]
    calc x ^ 2 < (Real.sqrt (1 + α * ξ)) ^ 2 := pow_lt_pow_left₀ hrt hx.le (by norm_num)
      _ = 1 + α * ξ := Real.sq_sqrt hc
  obtain ⟨htr, hdet⟩ := rescaledJacobian_hurwitz_of_interior hγ hδ hε hα hξ hx hy heq h1 hsq
  have hden : 1 + x ^ 2 + α * ξ ≠ 0 := (denom_pos' hα hξ x).ne'
  exact ODE.isLocallyAsymptoticallyStable_of_hasFDerivAt_hurwitz heq
    (hasFDerivAt_rescaledField hden) htr hdet

/-- **Hurwitz focus/node classification at `E^*`**: under the hypotheses of Theorem
`\ref{inteqstab3iscd}`(a), the eigenvalues of `J(E^*)` fall into the stable focus, stable node,
or degenerate stable node trichotomy. -/
theorem charpoly_rescaledJacobian_interior_trichotomy {γ δ m ε α ξ x y : ℝ}
    (hγ : 0 < γ) (hδ : 0 < δ) (hε : 0 ≤ ε) (hα : 0 ≤ α) (hξ : 0 ≤ ξ)
    (hx : 0 < x) (hy : 0 < y) (heq : rescaledField γ δ m ε α ξ (x, y) = 0)
    (h1 : 0 < 1 + α * ξ - ξ) (h2 : x < min (Real.sqrt (1 + α * ξ)) γ) :
    let J := rescaledJacobian γ δ m ε α ξ x y
    (J.trace ^ 2 < 4 * J.det ∧
      ∃ ω > 0, ∀ μ : ℂ, (J.map Complex.ofReal).charpoly.eval μ = 0 ↔
        μ = ⟨J.trace / 2, ω⟩ ∨ μ = ⟨J.trace / 2, -ω⟩) ∨
    (4 * J.det < J.trace ^ 2 ∧
      ∃ r₁ r₂ : ℝ, r₂ < r₁ ∧ r₁ < 0 ∧
        ∀ μ : ℂ, (J.map Complex.ofReal).charpoly.eval μ = 0 ↔ μ = (r₁ : ℂ) ∨ μ = (r₂ : ℂ)) ∨
    (J.trace ^ 2 = 4 * J.det ∧
      ∀ μ : ℂ, (J.map Complex.ofReal).charpoly.eval μ = 0 ↔ μ = ((J.trace / 2 : ℝ) : ℂ)) := by
  have hrt : x < Real.sqrt (1 + α * ξ) := h2.trans_le (min_le_left _ _)
  have hsq : x ^ 2 < 1 + α * ξ := by
    have hc : 0 ≤ 1 + α * ξ := by nlinarith [mul_nonneg hα hξ]
    calc x ^ 2 < (Real.sqrt (1 + α * ξ)) ^ 2 := pow_lt_pow_left₀ hrt hx.le (by norm_num)
      _ = 1 + α * ξ := Real.sq_sqrt hc
  obtain ⟨htr, hdet⟩ := rescaledJacobian_hurwitz_of_interior hγ hδ hε hα hξ hx hy heq h1 hsq
  exact ODE.charpoly_finTwo_hurwitz_trichotomy htr hdet

/-- **Repaired Theorem `\ref{inteqstab3iscd}`(b) (Saddle criterion)**:
any equilibrium `(x, y)` (with `0 ≤ α, ξ`) having `(rescaledJacobian γ δ m ε α ξ x y).det < 0`
is a saddle (not Lyapunov stable). -/
theorem not_isLyapunovStable_interior_of_det_neg {γ δ m ε α ξ x y : ℝ}
    (hα : 0 ≤ α) (hξ : 0 ≤ ξ) (heq : rescaledField γ δ m ε α ξ (x, y) = 0)
    (hdet : (rescaledJacobian γ δ m ε α ξ x y).det < 0) :
    ¬ ODE.IsLyapunovStable (rescaledField γ δ m ε α ξ) (x, y) := by
  have hden : 1 + x ^ 2 + α * ξ ≠ 0 := (denom_pos' hα hξ x).ne'
  have hc1 : ContDiffAt ℝ 1 (rescaledField γ δ m ε α ξ) (x, y) :=
    (smooth_rescaledField hα hξ).contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top)
  exact ODE.not_isLyapunovStable_of_contDiffAt_det_neg heq hc1 (hasFDerivAt_rescaledField hden) hdet

/-- **Repaired Theorem `\ref{inteqstab3iscd}`(b) (unstable focus/node criterion)**:
any equilibrium `(x, y)` (with `0 ≤ α, ξ`) having `0 < (rescaledJacobian γ δ m ε α ξ x y).trace`
and `0 < (rescaledJacobian γ δ m ε α ξ x y).det` (such as an unstable focus or unstable node
past a Hopf threshold) is not Lyapunov stable. -/
theorem not_isLyapunovStable_interior_of_trace_pos_det_pos {γ δ m ε α ξ x y : ℝ}
    (hα : 0 ≤ α) (hξ : 0 ≤ ξ) (heq : rescaledField γ δ m ε α ξ (x, y) = 0)
    (htr : 0 < (rescaledJacobian γ δ m ε α ξ x y).trace)
    (hdet : 0 < (rescaledJacobian γ δ m ε α ξ x y).det) :
    ¬ ODE.IsLyapunovStable (rescaledField γ δ m ε α ξ) (x, y) := by
  have hden : 1 + x ^ 2 + α * ξ ≠ 0 := (denom_pos' hα hξ x).ne'
  have hc1 : ContDiffAt ℝ 1 (rescaledField γ δ m ε α ξ) (x, y) :=
    (smooth_rescaledField hα hξ).contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top)
  exact not_isLyapunovStable_of_contDiffAt_trace_pos_det_pos heq hc1
    (hasFDerivAt_rescaledField hden) htr hdet

/-- In the absence of predator intra-specific competition (`ε = 0`), any interior equilibrium
`(x, y) ∈ posQuad` with `0 < 1 + α * ξ - ξ` satisfies `0 < Det J(E^*)`. -/
theorem rescaledJacobian_det_pos_of_eps_zero {γ δ m α ξ x y : ℝ}
    (hγ : 0 < γ) (hδ : 0 < δ) (hα : 0 ≤ α) (hξ : 0 ≤ ξ)
    (hx : 0 < x) (hy : 0 < y) (heq : rescaledField γ δ m 0 α ξ (x, y) = 0)
    (h1 : 0 < 1 + α * ξ - ξ) :
    0 < (rescaledJacobian γ δ m 0 α ξ x y).det := by
  have hden : 0 < 1 + x ^ 2 + α * ξ := denom_pos' hα hξ x
  rw [rescaledJacobian_det_eq_of_interior hγ.ne' hα hξ hx.ne' hy.ne' heq]
  simp only [zero_mul, add_zero]
  exact div_pos (mul_pos (mul_pos (mul_pos (by positivity) (pow_pos hx 3)) hy) h1)
    (pow_pos hden 3)

/-- In the absence of predator intra-specific competition (`ε = 0`), any interior equilibrium
`(x, y) ∈ posQuad` with `1 + α * ξ - ξ < 0` has `Det J(E^*) < 0` and is a saddle. -/
theorem not_isLyapunovStable_interior_of_eps_zero {γ δ m α ξ x y : ℝ}
    (hγ : 0 < γ) (hδ : 0 < δ) (hα : 0 ≤ α) (hξ : 0 ≤ ξ)
    (hx : 0 < x) (hy : 0 < y) (heq : rescaledField γ δ m 0 α ξ (x, y) = 0)
    (h1 : 1 + α * ξ - ξ < 0) :
    (rescaledJacobian γ δ m 0 α ξ x y).det < 0 ∧
    ¬ ODE.IsLyapunovStable (rescaledField γ δ m 0 α ξ) (x, y) := by
  have hden : 0 < 1 + x ^ 2 + α * ξ := denom_pos' hα hξ x
  have hdet : (rescaledJacobian γ δ m 0 α ξ x y).det < 0 := by
    rw [rescaledJacobian_det_eq_of_interior hγ.ne' hα hξ hx.ne' hy.ne' heq]
    simp only [zero_mul, add_zero]
    exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by positivity) h1) (pow_pos hden 3)
  exact ⟨hdet, not_isLyapunovStable_interior_of_det_neg hα hξ heq hdet⟩

end InteriorStability

end Papers.arxiv_2504_18035

end
