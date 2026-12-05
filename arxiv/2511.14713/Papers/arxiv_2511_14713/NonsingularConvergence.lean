module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tom Werner, Ning Wan, Agnieszka Miedlar,
   "nlKrylov: A Unified Framework for Nonlinear GCR-type Krylov Subspace Methods",
   arXiv:2511.14713, https://arxiv.org/abs/2511.14713. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2511_14713.Framework
public import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Invertible
public import TauCeti.Analysis.Calculus.ContinuousLinearMapInverse

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Local Convergence of `nlKrylov` Methods for Nonsingular Jacobians

Formalizes Section 5.1 of Werner, Wan, and Międlar on the
local convergence of nonlinear Krylov (`nlKrylov`) methods around a root $x^*$ with nonsingular
Jacobian $J_f(x^*)$. All results are proved unconditionally under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2511_14713.inexactNewtonResidual`: inexact Newton residual
  $t_j = J_f(x_j)(x_{j+1} - x_j) + f(x_j)$.
- `Papers.arxiv_2511_14713.muRatio`, `Papers.arxiv_2511_14713.etaRatio`,
  `Papers.arxiv_2511_14713.HoldsUpperBoundAssumption`,
  `Papers.arxiv_2511_14713.HoldsUpperBoundAssumptionOn`: relative Jacobian-model error
  $\mu_j = \|W_j y_j\| / \|f(x_j)\|$, linearized-residual ratio
  $\eta_j = \|f(x_j) + V_j y_j\| / \|f(x_j)\|$, and Assumption 1 ($\mu_j + \eta_j \le c < 1$).
- `Papers.arxiv_2511_14713.inexactNewtonResidual_nlKrylov_eq`,
  `Papers.arxiv_2511_14713.orthProj_norm_sq_add_proj_norm_sq`,
  `Papers.arxiv_2511_14713.norm_inexactNewtonResidual_le`: algebraic identity
  $t_j = (I - V_j V_j^T - W_j V_j^T) f(x_j)$, orthogonal projection Pythagorean identity, and
  the inexact Newton forcing bound $\|t_j\| \le (\eta_j + \mu_j)\|f(x_j)\|$.
- `Papers.arxiv_2511_14713.inexact_newton_local_convergence`: unconditional local linear
  convergence of inexact Newton iterations in the $J_f(x^*)$-norm (`[DemES1982, Theorem 2.3]`).
- `Papers.arxiv_2511_14713.nlKrylov_nonsingular_local_convergence`,
  `Papers.arxiv_2511_14713.nlKrylov_converges_of_holdsUpperBoundAssumption`: local convergence
  of `nlKrylov(k)` iterates to a nonsingular root $x^*$.

## Source correspondence

Read against `nlKrylov_arxiv.tex` (`arXiv:2511.14713`):

- `\label{eq:inexactNewton}`: `inexactNewtonResidual`.
- `\label{ass:upperbound}`, `\eqref{eq:upperbound}`: `muRatio`, `etaRatio`,
  `HoldsUpperBoundAssumption`, `HoldsUpperBoundAssumptionOn`.
- `\eqref{eq:tj}`, `\eqref{eq:inexact}`: `inexactNewtonResidual_nlKrylov_eq`,
  `orthProj_norm_sq_add_proj_norm_sq`, `norm_inexactNewtonResidual_le`.
- `[DemES1982, Theorem 2.3]`: `inexact_newton_local_convergence`.
- `\label{thm:nonsingular}`: `nlKrylov_nonsingular_local_convergence`,
  `nlKrylov_converges_of_holdsUpperBoundAssumption`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2511_14713

open Filter Topology
open scoped InnerProductSpace Matrix

section InexactNewtonFormulas

variable {n : ℕ}

/-- Inexact Newton residual $t_j = J_f(x_j)(x_{j+1} - x_j) + f(x_j)$ (`\eqref{eq:inexactNewton}`).
Exact Newton steps satisfy $t_j = 0$. -/
noncomputable def inexactNewtonResidual (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (J : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (x x_next : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  (J x).toEuclideanLin (x_next - x) + f x

/-- Definitional expansion of `inexactNewtonResidual`. -/
theorem inexactNewtonResidual_def (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (J : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (x x_next : EuclideanSpace ℝ (Fin n)) :
    inexactNewtonResidual f J x x_next = (J x).toEuclideanLin (x_next - x) + f x := rfl

/-- Relative Jacobian-model error ratio $\mu_j = \|W_j y_j\| / \|f(x_j)\|$ from
`\label{ass:upperbound}`. -/
noncomputable def muRatio {s : ℕ} (W : Matrix (Fin n) (Fin s) ℝ)
    (y : EuclideanSpace ℝ (Fin s)) (fx : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ‖W.toEuclideanLin y‖ / ‖fx‖

/-- Definitional expansion of `muRatio`. -/
theorem muRatio_def {s : ℕ} (W : Matrix (Fin n) (Fin s) ℝ)
    (y : EuclideanSpace ℝ (Fin s)) (fx : EuclideanSpace ℝ (Fin n)) :
    muRatio W y fx = ‖W.toEuclideanLin y‖ / ‖fx‖ := rfl

/-- `muRatio` is always nonnegative. -/
theorem muRatio_nonneg {s : ℕ} (W : Matrix (Fin n) (Fin s) ℝ)
    (y : EuclideanSpace ℝ (Fin s)) (fx : EuclideanSpace ℝ (Fin n)) :
    0 ≤ muRatio W y fx :=
  div_nonneg (norm_nonneg _) (norm_nonneg _)

/-- Relative linearized-residual ratio $\eta_j = \|f(x_j) + V_j y_j\| / \|f(x_j)\|$ from
`\label{ass:upperbound}`. -/
noncomputable def etaRatio {s : ℕ} (V : Matrix (Fin n) (Fin s) ℝ)
    (y : EuclideanSpace ℝ (Fin s)) (fx : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ‖fx + V.toEuclideanLin y‖ / ‖fx‖

/-- Definitional expansion of `etaRatio`. -/
theorem etaRatio_def {s : ℕ} (V : Matrix (Fin n) (Fin s) ℝ)
    (y : EuclideanSpace ℝ (Fin s)) (fx : EuclideanSpace ℝ (Fin n)) :
    etaRatio V y fx = ‖fx + V.toEuclideanLin y‖ / ‖fx‖ := rfl

/-- `etaRatio` is always nonnegative. -/
theorem etaRatio_nonneg {s : ℕ} (V : Matrix (Fin n) (Fin s) ℝ)
    (y : EuclideanSpace ℝ (Fin s)) (fx : EuclideanSpace ℝ (Fin n)) :
    0 ≤ etaRatio V y fx :=
  div_nonneg (norm_nonneg _) (norm_nonneg _)

/-- Assumption 1 (`\label{ass:upperbound}`, `\eqref{eq:upperbound}`) for a trajectory starting at
$x_0$: there exists $c \in (0, 1)$ such that $\mu_j + \eta_j \le c$ at every outer iteration $j$. -/
def HoldsUpperBoundAssumption (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (Jf : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (sr : InnerSubroutine n) (k : ℕ) (x₀ : EuclideanSpace ℝ (Fin n)) : Prop :=
  ∃ c : ℝ, 0 < c ∧ c < 1 ∧ ∀ j : ℕ,
    let st := nlKrylovRun f Jf sr k x₀ j
    let V_j := windowMatrix st.vHist j k
    let W_j := jacobianErrorMatrix Jf st.x st.pHist st.vHist j k
    let y_j := V_jᵀ.toEuclideanLin (-f st.x)
    muRatio W_j y_j (f st.x) + etaRatio V_j y_j (f st.x) ≤ c

/-- Uniform version of Assumption 1 over a set $S$ of initial points,
with a shared contraction bound $c \in (0, 1)$. -/
def HoldsUpperBoundAssumptionOn (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (Jf : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (sr : InnerSubroutine n) (k : ℕ) (S : Set (EuclideanSpace ℝ (Fin n))) : Prop :=
  ∃ c : ℝ, 0 < c ∧ c < 1 ∧ ∀ x₀ ∈ S, ∀ j : ℕ,
    let st := nlKrylovRun f Jf sr k x₀ j
    let V_j := windowMatrix st.vHist j k
    let W_j := jacobianErrorMatrix Jf st.x st.pHist st.vHist j k
    let y_j := V_jᵀ.toEuclideanLin (-f st.x)
    muRatio W_j y_j (f st.x) + etaRatio V_j y_j (f st.x) ≤ c

/-- Exact identity for the inexact Newton residual of an `nlKrylov(k)` step (`\eqref{eq:tj}`):
$t_j = J_f(x_j)(x_{j+1} - x_j) + f(x_j) = (I - V_j V_j^T - W_j V_j^T) f(x_j)$. -/
theorem inexactNewtonResidual_nlKrylov_eq
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (Jf : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (sr : InnerSubroutine n) (k : ℕ) (x₀ : EuclideanSpace ℝ (Fin n)) (j : ℕ) :
    let st := nlKrylovRun f Jf sr k x₀ j
    let st_next := nlKrylovRun f Jf sr k x₀ (j + 1)
    let V_j := windowMatrix st.vHist j k
    let W_j := jacobianErrorMatrix Jf st.x st.pHist st.vHist j k
    inexactNewtonResidual f Jf st.x st_next.x =
      (1 - V_j * V_jᵀ - W_j * V_jᵀ).toEuclideanLin (f st.x) := by
  dsimp only
  set st := nlKrylovRun f Jf sr k x₀ j
  set P_j := windowMatrix st.pHist j k
  set V_j := windowMatrix st.vHist j k
  set W_j := jacobianErrorMatrix Jf st.x st.pHist st.vHist j k
  have hstep : st.step = j := nlKrylovRun_step f Jf sr k x₀ j
  have hr : st.r = -f st.x := nlKrylovRun_r f Jf sr k x₀ j
  have hdx : (nlKrylovRun f Jf sr k x₀ (j + 1)).x - st.x =
      -(P_j * V_jᵀ).toEuclideanLin (f st.x) := by
    have hx_next : (nlKrylovRun f Jf sr k x₀ (j + 1)).x =
        st.x + (windowMatrix st.pHist st.step k).toEuclideanLin
          ((windowMatrix st.vHist st.step k)ᵀ.toEuclideanLin st.r) := rfl
    rw [hx_next, add_sub_cancel_left]
    generalize st.step = s at hstep
    cases hstep
    rw [hr, map_neg, map_neg, toEuclideanLin_mul_apply]
  rw [inexactNewtonResidual_def, hdx, map_neg, ← toEuclideanLin_mul_apply]
  have hmat : (1 - V_j * V_jᵀ - W_j * V_jᵀ) = 1 - Jf st.x * (P_j * V_jᵀ) := by
    have hW : W_j = Jf st.x * P_j - V_j := jacobianErrorMatrix_def _ _ _ _ _ _
    rw [hW, Matrix.sub_mul, Matrix.mul_assoc]
    abel
  rw [hmat, map_sub, LinearMap.sub_apply, Matrix.toEuclideanLin, Matrix.toLpLin_one,
    LinearMap.id_apply, sub_eq_neg_add]

/-- When $V^T V = I_s$, the orthogonal projector $V V^T$ and complementary projector $I - V V^T$
split every vector $u \in \mathbb{R}^n$ orthogonally:
$\|(I - V V^T) u\|^2 + \|(V V^T) u\|^2 = \|u\|^2$. -/
theorem orthProj_norm_sq_add_proj_norm_sq {s : ℕ} (V : Matrix (Fin n) (Fin s) ℝ)
    (hV : Vᵀ * V = 1) (u : EuclideanSpace ℝ (Fin n)) :
    ‖(1 - V * Vᵀ).toEuclideanLin u‖ ^ 2 + ‖(V * Vᵀ).toEuclideanLin u‖ ^ 2 = ‖u‖ ^ 2 := by
  let p : EuclideanSpace ℝ (Fin n) := (V * Vᵀ).toEuclideanLin u
  let q : EuclideanSpace ℝ (Fin n) := (1 - V * Vᵀ).toEuclideanLin u
  have hqp : q + p = u := by
    dsimp only [q, p]
    rw [map_sub, LinearMap.sub_apply, Matrix.toEuclideanLin, Matrix.toLpLin_one,
      LinearMap.id_apply, sub_add_cancel]
  have horth : ⟪q, p⟫_ℝ = 0 := by
    have hq_eq : q = u - p := eq_sub_of_add_eq hqp
    rw [hq_eq, inner_sub_left, sub_eq_zero]
    have h1 : p = (1 : Matrix (Fin n) (Fin n) ℝ).toEuclideanLin p := by
      simp [Matrix.toEuclideanLin, Matrix.toLpLin_one]
    conv_rhs => enter [3]; rw [h1]
    dsimp only [p]
    rw [Matrix.inner_toEuclideanLin_toEuclideanLin]
    have hidem : (V * Vᵀ)ᴴ * 1 * (V * Vᵀ) = V * Vᵀ := by
      have hH : (V * Vᵀ)ᴴ = V * Vᵀ := by
        rw [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_mul,
          Matrix.transpose_transpose]
      rw [hH, Matrix.mul_one, Matrix.mul_assoc, ← Matrix.mul_assoc Vᵀ V Vᵀ, hV,
        Matrix.one_mul]
    rw [hidem]
  have hpyth : ‖q + p‖ ^ 2 = ‖q‖ ^ 2 + ‖p‖ ^ 2 := by
    rw [norm_add_sq_real, horth, mul_zero, add_zero]
  rw [← hpyth, hqp]

/-- Inexact Newton residual bound (`\eqref{eq:inexact}`): whenever $V_j^T V_j = I_{n_j}$,
$\|t_j\| \le (\eta_j + \mu_j) \|f(x_j)\|$, valid both when $f(x_j) \ne 0$ and when $f(x_j) = 0$. -/
theorem norm_inexactNewtonResidual_le
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (Jf : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (sr : InnerSubroutine n) (k : ℕ) (x₀ : EuclideanSpace ℝ (Fin n)) (j : ℕ) :
    let st := nlKrylovRun f Jf sr k x₀ j
    let st_next := nlKrylovRun f Jf sr k x₀ (j + 1)
    let V_j := windowMatrix st.vHist j k
    let W_j := jacobianErrorMatrix Jf st.x st.pHist st.vHist j k
    let y_j := V_jᵀ.toEuclideanLin (-f st.x)
    ‖inexactNewtonResidual f Jf st.x st_next.x‖ ≤
      (etaRatio V_j y_j (f st.x) + muRatio W_j y_j (f st.x)) * ‖f st.x‖ := by
  dsimp only
  set st := nlKrylovRun f Jf sr k x₀ j
  set st_next := nlKrylovRun f Jf sr k x₀ (j + 1)
  set V_j := windowMatrix st.vHist j k
  set W_j := jacobianErrorMatrix Jf st.x st.pHist st.vHist j k
  set y_j := V_jᵀ.toEuclideanLin (-f st.x)
  have ht_decomp : inexactNewtonResidual f Jf st.x st_next.x =
      (f st.x + V_j.toEuclideanLin y_j) + W_j.toEuclideanLin y_j := by
    rw [inexactNewtonResidual_nlKrylov_eq]
    dsimp only [st, st_next, V_j, W_j, y_j]
    rw [map_sub, map_sub, LinearMap.sub_apply, LinearMap.sub_apply,
      Matrix.toEuclideanLin, Matrix.toLpLin_one, LinearMap.id_apply, map_neg, map_neg,
      map_neg, toEuclideanLin_mul_apply, toEuclideanLin_mul_apply]
    abel_nf
  have htri : ‖inexactNewtonResidual f Jf st.x st_next.x‖ ≤
      ‖f st.x + V_j.toEuclideanLin y_j‖ + ‖W_j.toEuclideanLin y_j‖ := by
    rw [ht_decomp]
    exact norm_add_le _ _
  by_cases hfx : f st.x = 0
  · have hy0 : y_j = 0 := by simp [y_j, hfx]
    simp [ht_decomp, hfx, hy0]
  · have hnorm_ne : ‖f st.x‖ ≠ 0 := norm_ne_zero_iff.mpr hfx
    rw [etaRatio_def, muRatio_def, ← add_div, div_mul_cancel₀ _ hnorm_ne]
    exact htri

end InexactNewtonFormulas

section DemboEisenstatSteihaug

variable {n : ℕ}

private lemma unit_matrix_left_inv_norm_bound (A : Matrix (Fin n) (Fin n) ℝ) (hA : IsUnit A) :
    ∃ (Linv : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)),
      ∀ v : EuclideanSpace ℝ (Fin n), ‖v‖ ≤ ‖Linv‖ * ‖Matrix.toEuclideanCLM (𝕜 := ℝ) A v‖ := by
  obtain ⟨u, hu⟩ := hA
  refine ⟨Matrix.toEuclideanCLM (𝕜 := ℝ) (u⁻¹ : Matrix (Fin n) (Fin n) ℝ), fun v ↦ ?_⟩
  have hid : Matrix.toEuclideanCLM (𝕜 := ℝ) (u⁻¹ : Matrix (Fin n) (Fin n) ℝ)
      (Matrix.toEuclideanCLM (𝕜 := ℝ) A v) = v := by
    rw [Matrix.toEuclideanCLM_apply, Matrix.toEuclideanCLM_apply, ← toEuclideanLin_mul_apply]
    simp [← hu, Matrix.toEuclideanLin, Matrix.toLpLin_one]
  calc ‖v‖ = ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (u⁻¹ : Matrix (Fin n) (Fin n) ℝ)
        (Matrix.toEuclideanCLM (𝕜 := ℝ) A v)‖ := by rw [hid]
    _ ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (u⁻¹ : Matrix (Fin n) (Fin n) ℝ)‖ *
        ‖Matrix.toEuclideanCLM (𝕜 := ℝ) A v‖ := ContinuousLinearMap.le_opNorm _ _

private lemma inexact_newton_step_L_norm_bound
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {J : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {x_star x x_next : EuclideanSpace ℝ (Fin n)}
    {δ₁ ε c M τ : ℝ} (hδ₁ : 0 < δ₁) (hε : 0 < ε) (hc0 : 0 ≤ c)
    (hx_ball : x ∈ Metric.ball x_star δ₁)
    (hf_ball : ∀ y ∈ Metric.ball x_star δ₁,
      HasFDerivAt f (Matrix.toEuclideanCLM (𝕜 := ℝ) (J y)) y)
    (hJ_ball : ∀ y ∈ Metric.ball x_star δ₁,
      ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (J y) - Matrix.toEuclideanCLM (𝕜 := ℝ) (J x_star)‖ ≤ ε)
    (hfx : f x_star = 0)
    (ht : ‖inexactNewtonResidual f J x x_next‖ ≤ c * ‖f x‖)
    (hLinv : ∀ v : EuclideanSpace ℝ (Fin n),
      ‖v‖ ≤ M * ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (J x_star) v‖)
    (hM_eps : M * ε ≤ 1 / 2)
    (h_tau : c + (2 + c) * M * ε ≤ τ * (1 - M * ε)) :
    ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (J x_star) (x_next - x_star)‖ ≤
      τ * ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (J x_star) (x - x_star)‖ := by
  set L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    Matrix.toEuclideanCLM (𝕜 := ℝ) (J x_star)
  set Jx : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    Matrix.toEuclideanCLM (𝕜 := ℝ) (J x)
  have hconvex : Convex ℝ (Metric.ball x_star δ₁) := convex_ball x_star δ₁
  have hxstar_ball : x_star ∈ Metric.ball x_star δ₁ := Metric.mem_ball_self hδ₁
  have hmvt : ‖f x - L (x - x_star)‖ ≤ ε * ‖x - x_star‖ := by
    have h := Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le'
      (fun y hy ↦ (hf_ball y hy).hasFDerivWithinAt) hJ_ball hconvex hxstar_ball hx_ball
    simpa [hfx] using h
  have hfx_bound : ‖f x‖ ≤ ‖L (x - x_star)‖ + ε * ‖x - x_star‖ := by
    calc ‖f x‖ = ‖L (x - x_star) + (f x - L (x - x_star))‖ := by abel_nf
      _ ≤ ‖L (x - x_star)‖ + ‖f x - L (x - x_star)‖ := norm_add_le _ _
      _ ≤ ‖L (x - x_star)‖ + ε * ‖x - x_star‖ := by linarith
  have hid : L (x_next - x_star) =
      (L - Jx) (x_next - x_star) + inexactNewtonResidual f J x x_next -
        (f x - L (x - x_star)) + (Jx - L) (x - x_star) := by
    rw [inexactNewtonResidual_def]
    simp only [sub_apply, Jx, Matrix.toEuclideanCLM_apply]
    have h1 : (J x).toEuclideanLin (x_next - x) =
        (J x).toEuclideanLin (x_next - x_star) - (J x).toEuclideanLin (x - x_star) := by
      rw [← map_sub]; congr 1; abel
    rw [h1]
    abel
  have hJxL : ‖Jx - L‖ ≤ ε := hJ_ball x hx_ball
  have hLJx : ‖L - Jx‖ ≤ ε := by
    rw [← neg_sub, norm_neg]
    exact hJxL
  have hstep1 : ‖L (x_next - x_star)‖ ≤
      ε * ‖x_next - x_star‖ + ‖inexactNewtonResidual f J x x_next‖ + 2 * ε * ‖x - x_star‖ := by
    calc ‖L (x_next - x_star)‖
        = ‖(L - Jx) (x_next - x_star) + inexactNewtonResidual f J x x_next -
            (f x - L (x - x_star)) + (Jx - L) (x - x_star)‖ := by rw [hid]
      _ ≤ ‖(L - Jx) (x_next - x_star) + inexactNewtonResidual f J x x_next -
            (f x - L (x - x_star))‖ + ‖(Jx - L) (x - x_star)‖ := norm_add_le _ _
      _ ≤ ‖(L - Jx) (x_next - x_star) + inexactNewtonResidual f J x x_next‖ +
            ‖f x - L (x - x_star)‖ + ‖(Jx - L) (x - x_star)‖ := by
          linarith [norm_sub_le ((L - Jx) (x_next - x_star) + inexactNewtonResidual f J x x_next)
            (f x - L (x - x_star))]
      _ ≤ ‖(L - Jx) (x_next - x_star)‖ + ‖inexactNewtonResidual f J x x_next‖ +
            ‖f x - L (x - x_star)‖ + ‖(Jx - L) (x - x_star)‖ := by
          linarith [norm_add_le ((L - Jx) (x_next - x_star)) (inexactNewtonResidual f J x x_next)]
      _ ≤ ‖L - Jx‖ * ‖x_next - x_star‖ + ‖inexactNewtonResidual f J x x_next‖ +
            ε * ‖x - x_star‖ + ‖Jx - L‖ * ‖x - x_star‖ := by
          gcongr <;> exact ContinuousLinearMap.le_opNorm _ _
      _ ≤ ε * ‖x_next - x_star‖ + ‖inexactNewtonResidual f J x x_next‖ +
            ε * ‖x - x_star‖ + ε * ‖x - x_star‖ := by
          gcongr
      _ = ε * ‖x_next - x_star‖ + ‖inexactNewtonResidual f J x x_next‖ + 2 * ε * ‖x - x_star‖ := by
          ring
  have hstep2 : ‖L (x_next - x_star)‖ ≤
      (M * ε) * ‖L (x_next - x_star)‖ + (c + (2 + c) * M * ε) * ‖L (x - x_star)‖ := by
    have hx_next_M := hLinv (x_next - x_star)
    have hx_M := hLinv (x - x_star)
    have hmul_next : ε * ‖x_next - x_star‖ ≤ (M * ε) * ‖L (x_next - x_star)‖ := by
      calc ε * ‖x_next - x_star‖ ≤ ε * (M * ‖L (x_next - x_star)‖) := by gcongr
        _ = (M * ε) * ‖L (x_next - x_star)‖ := by ring
    have hmul_curr : ε * ‖x - x_star‖ ≤ (M * ε) * ‖L (x - x_star)‖ := by
      calc ε * ‖x - x_star‖ ≤ ε * (M * ‖L (x - x_star)‖) := by gcongr
        _ = (M * ε) * ‖L (x - x_star)‖ := by ring
    have ht_bound : ‖inexactNewtonResidual f J x x_next‖ ≤
        c * (‖L (x - x_star)‖ + (M * ε) * ‖L (x - x_star)‖) := by
      calc ‖inexactNewtonResidual f J x x_next‖ ≤ c * ‖f x‖ := ht
        _ ≤ c * (‖L (x - x_star)‖ + ε * ‖x - x_star‖) := by gcongr
        _ ≤ c * (‖L (x - x_star)‖ + (M * ε) * ‖L (x - x_star)‖) := by gcongr
    linarith
  have hpos_lhs : 0 < 1 - M * ε := by linarith
  have hL_nonneg : 0 ≤ ‖L (x - x_star)‖ := norm_nonneg _
  have hmul_tau : (c + (2 + c) * M * ε) * ‖L (x - x_star)‖ ≤
      (τ * (1 - M * ε)) * ‖L (x - x_star)‖ := by
    gcongr
  have hrearr : (1 - M * ε) * ‖L (x_next - x_star)‖ ≤
      (1 - M * ε) * (τ * ‖L (x - x_star)‖) := by
    linarith
  exact le_of_mul_le_mul_left hrearr hpos_lhs

/-- **Dembo–Eisenstat–Steihaug Local Convergence (`[DemES1982, Theorem 2.3]`)**:
If $f : \mathbb{R}^n \to \mathbb{R}^n$ is differentiable near $x^*$ with Jacobian $J$ continuous at
$x^*$, $f(x^*) = 0$, and $J(x^*)$ is invertible, then for any $c \in (0, 1)$ and $\delta > 0$ there
exists a uniform radius $\delta_0 \in (0, \delta]$ such that every sequence $\{x_j\}$ starting in
$B_{\delta_0}(x^*)$ and satisfying $\|J(x_j)(x_{j+1} - x_j) + f(x_j)\| \le c \|f(x_j)\|$ whenever
$x_j \in B_\delta(x^*)$ remains in $B_\delta(x^*)$, contracts at rate $\tau = (c + 1)/2$ in the
$J(x^*)$-norm, satisfies an explicit geometric error bound in the Euclidean norm, and converges to
$x^*$. -/
theorem inexact_newton_local_convergence
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {J : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {x_star : EuclideanSpace ℝ (Fin n)}
    (hf : ∀ᶠ x in nhds x_star, HasFDerivAt f (Matrix.toEuclideanCLM (𝕜 := ℝ) (J x)) x)
    (hJ_cont : ContinuousAt J x_star)
    (hfx : f x_star = 0)
    (hJ_unit : IsUnit (J x_star))
    {δ c : ℝ} (hδ : 0 < δ) (hc0 : 0 < c) (hc1 : c < 1) :
    ∃ δ_init δ₀ : ℝ, 0 < δ_init ∧ δ_init ≤ δ₀ ∧ δ₀ ≤ δ ∧
      ∀ (x : ℕ → EuclideanSpace ℝ (Fin n)),
        x 0 ∈ Metric.ball x_star δ_init →
        (∀ j : ℕ, x j ∈ Metric.ball x_star δ →
          ‖inexactNewtonResidual f J (x j) (x (j + 1))‖ ≤ c * ‖f (x j)‖) →
        (∀ j : ℕ, x j ∈ Metric.ball x_star δ₀) ∧
        (∀ j : ℕ, ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (J x_star) (x (j + 1) - x_star)‖ ≤
          ((c + 1) / 2) * ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (J x_star) (x j - x_star)‖) ∧
        Filter.Tendsto x Filter.atTop (nhds x_star) := by
  obtain ⟨Linv, hLinv_bound⟩ := unit_matrix_left_inv_norm_bound (J x_star) hJ_unit
  set L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    Matrix.toEuclideanCLM (𝕜 := ℝ) (J x_star)
  set M : ℝ := ‖Linv‖
  set K : ℝ := ‖L‖
  set τ : ℝ := (c + 1) / 2
  have hM_nonneg : 0 ≤ M := norm_nonneg _
  have hK_nonneg : 0 ≤ K := norm_nonneg _
  have hτ_pos : 0 < τ := by dsimp [τ]; linarith
  have hτ_lt : τ < 1 := by dsimp [τ]; linarith
  have hτ_sub : 0 < τ - c := by dsimp [τ]; linarith
  have hM1_pos : 0 < M + 1 := by linarith
  have hcoef_pos : 0 < 2 + c + τ := by linarith
  set ε : ℝ := min ((1 / 2) / (M + 1)) ((τ - c) / ((2 + c + τ) * (M + 1)))
  have hε_pos : 0 < ε :=
    lt_min (div_pos (by norm_num) hM1_pos) (div_pos hτ_sub (mul_pos hcoef_pos hM1_pos))
  have hM_eps : M * ε ≤ 1 / 2 := by
    have h1 : ε ≤ (1 / 2) / (M + 1) := min_le_left _ _
    have h2 : (M + 1) * ε ≤ 1 / 2 := (le_div_iff₀' hM1_pos).mp h1
    nlinarith
  have h_tau_ineq : c + (2 + c) * M * ε ≤ τ * (1 - M * ε) := by
    have h1 : ε ≤ (τ - c) / ((2 + c + τ) * (M + 1)) := min_le_right _ _
    have h2 : ((2 + c + τ) * (M + 1)) * ε ≤ τ - c :=
      (le_div_iff₀' (mul_pos hcoef_pos hM1_pos)).mp h1
    nlinarith
  have hJ_clm_cont : ContinuousAt (fun x ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) (J x)) x_star :=
    Matrix.continuous_toEuclideanCLM.continuousAt.comp hJ_cont
  have hev_J : ∀ᶠ x in nhds x_star, ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (J x) - L‖ < ε := by
    rw [Metric.nhds_basis_ball.eventually_iff]
    obtain ⟨δJ, hδJ_pos, hδJ⟩ := Metric.continuousAt_iff.mp hJ_clm_cont ε hε_pos
    exact ⟨δJ, hδJ_pos, fun x hx ↦ by simpa [L, dist_eq_norm] using hδJ hx⟩
  have hev_ball : ∀ᶠ x in nhds x_star,
      HasFDerivAt f (Matrix.toEuclideanCLM (𝕜 := ℝ) (J x)) x ∧
        ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (J x) - L‖ < ε :=
    hf.and hev_J
  obtain ⟨δ₁, hδ₁_pos, hball₁⟩ := Metric.eventually_nhds_iff_ball.mp hev_ball
  set δ₀ : ℝ := min δ δ₁
  have hδ₀_pos : 0 < δ₀ := lt_min hδ hδ₁_pos
  have hδ₀_le : δ₀ ≤ δ := min_le_left _ _
  set C_cond : ℝ := M * K + 1
  have hC_cond_ge : 1 ≤ C_cond := by dsimp [C_cond]; nlinarith
  have hC_cond_pos : 0 < C_cond := by linarith
  set δ_init : ℝ := δ₀ / C_cond
  have hδ_init_pos : 0 < δ_init := div_pos hδ₀_pos hC_cond_pos
  have hδ_init_le : δ_init ≤ δ₀ := div_le_self hδ₀_pos.le hC_cond_ge
  refine ⟨δ_init, δ₀, hδ_init_pos, hδ_init_le, hδ₀_le, fun x hx0 ht_bound ↦ ?_⟩
  have h_ind : ∀ j : ℕ,
      ‖L (x j - x_star)‖ ≤ τ ^ j * ‖L (x 0 - x_star)‖ ∧ x j ∈ Metric.ball x_star δ₀ := by
    intro j
    induction j with
    | zero =>
      refine ⟨by simp, ?_⟩
      rw [Metric.mem_ball] at hx0 ⊢
      exact hx0.trans_le hδ_init_le
    | succ j ih =>
      obtain ⟨ih_norm, ih_ball⟩ := ih
      have hx_δ : x j ∈ Metric.ball x_star δ :=
        Metric.ball_subset_ball hδ₀_le ih_ball
      have hx_δ₁ : x j ∈ Metric.ball x_star δ₁ :=
        Metric.ball_subset_ball (min_le_right _ _) ih_ball
      have hstep_L : ‖L (x (j + 1) - x_star)‖ ≤ τ * ‖L (x j - x_star)‖ :=
        inexact_newton_step_L_norm_bound hδ₁_pos hε_pos hc0.le hx_δ₁
          (fun y hy ↦ (hball₁ y hy).1)
          (fun y hy ↦ (hball₁ y hy).2.le)
          hfx (ht_bound j hx_δ) hLinv_bound hM_eps h_tau_ineq
      have hnext_norm : ‖L (x (j + 1) - x_star)‖ ≤ τ ^ (j + 1) * ‖L (x 0 - x_star)‖ := by
        calc ‖L (x (j + 1) - x_star)‖ ≤ τ * ‖L (x j - x_star)‖ := hstep_L
          _ ≤ τ * (τ ^ j * ‖L (x 0 - x_star)‖) := by gcongr
          _ = τ ^ (j + 1) * ‖L (x 0 - x_star)‖ := by ring
      have hnext_ball : x (j + 1) ∈ Metric.ball x_star δ₀ := by
        rw [Metric.mem_ball, dist_eq_norm] at hx0 ⊢
        have hpow_le : τ ^ (j + 1) ≤ 1 := pow_le_one₀ hτ_pos.le hτ_lt.le
        have hL0_le : ‖L (x 0 - x_star)‖ ≤ K * ‖x 0 - x_star‖ :=
          ContinuousLinearMap.le_opNorm L (x 0 - x_star)
        have hx0_nonneg : 0 ≤ ‖x 0 - x_star‖ := norm_nonneg _
        calc ‖x (j + 1) - x_star‖ ≤ M * ‖L (x (j + 1) - x_star)‖ :=
              hLinv_bound (x (j + 1) - x_star)
          _ ≤ M * (τ ^ (j + 1) * ‖L (x 0 - x_star)‖) := by gcongr
          _ ≤ M * (1 * (K * ‖x 0 - x_star‖)) := by gcongr
          _ ≤ C_cond * ‖x 0 - x_star‖ := by dsimp [C_cond]; nlinarith
          _ < C_cond * δ_init := by gcongr
          _ = δ₀ := mul_div_cancel₀ _ hC_cond_pos.ne'
      exact ⟨hnext_norm, hnext_ball⟩
  refine ⟨fun j ↦ (h_ind j).2,
    fun j ↦ ?_,
    ?_⟩
  · have hx_δ₁ : x j ∈ Metric.ball x_star δ₁ :=
      Metric.ball_subset_ball (min_le_right _ _) (h_ind j).2
    have hx_δ : x j ∈ Metric.ball x_star δ :=
      Metric.ball_subset_ball hδ₀_le (h_ind j).2
    exact inexact_newton_step_L_norm_bound hδ₁_pos hε_pos hc0.le hx_δ₁
      (fun y hy ↦ (hball₁ y hy).1)
      (fun y hy ↦ (hball₁ y hy).2.le)
      hfx (ht_bound j hx_δ) hLinv_bound hM_eps h_tau_ineq
  · rw [tendsto_iff_dist_tendsto_zero]
    refine squeeze_zero (g := fun j ↦ (M * ‖L (x 0 - x_star)‖) * τ ^ j)
      (fun _ ↦ dist_nonneg) (fun j ↦ ?_) ?_
    · rw [dist_eq_norm]
      calc ‖x j - x_star‖ ≤ M * ‖L (x j - x_star)‖ := hLinv_bound (x j - x_star)
        _ ≤ M * (τ ^ j * ‖L (x 0 - x_star)‖) := by gcongr; exact (h_ind j).1
        _ = (M * ‖L (x 0 - x_star)‖) * τ ^ j := by ring
    · simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hτ_pos.le hτ_lt).const_mul
        (M * ‖L (x 0 - x_star)‖)

end DemboEisenstatSteihaug

section NlKrylovNonsingular

variable {n : ℕ}

private lemma continuousAt_matrix_of_hasFDerivAt
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {J : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {x_star : EuclideanSpace ℝ (Fin n)}
    (hf : ContDiffAt ℝ 1 f x_star)
    (hJ : ∀ᶠ x in nhds x_star, HasFDerivAt f (Matrix.toEuclideanCLM (𝕜 := ℝ) (J x)) x) :
    ContinuousAt J x_star := by
  have heq : J =ᶠ[nhds x_star]
      fun x ↦ (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)).symm (fderiv ℝ f x) := by
    filter_upwards [hJ] with x hx
    rw [hx.fderiv, StarAlgEquiv.symm_apply_apply]
  refine ContinuousAt.congr ?_ heq.symm
  exact Matrix.continuous_toEuclideanCLM_symm.continuousAt.comp
    (hf.continuousAt_fderiv one_ne_zero)

private lemma nlKrylovRun_inexact_bound_of_upperBound
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {Jf : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {sr : InnerSubroutine n} {k : ℕ} {x₀ : EuclideanSpace ℝ (Fin n)} {c : ℝ}
    (hub : ∀ j : ℕ,
      let st := nlKrylovRun f Jf sr k x₀ j
      let V_j := windowMatrix st.vHist j k
      let W_j := jacobianErrorMatrix Jf st.x st.pHist st.vHist j k
      let y_j := V_jᵀ.toEuclideanLin (-f st.x)
      muRatio W_j y_j (f st.x) + etaRatio V_j y_j (f st.x) ≤ c)
    (j : ℕ) :
    ‖inexactNewtonResidual f Jf
        (nlKrylovRun f Jf sr k x₀ j).x
        (nlKrylovRun f Jf sr k x₀ (j + 1)).x‖ ≤
      c * ‖f (nlKrylovRun f Jf sr k x₀ j).x‖ := by
  set st := nlKrylovRun f Jf sr k x₀ j
  set st_next := nlKrylovRun f Jf sr k x₀ (j + 1)
  set V_j := windowMatrix st.vHist j k
  set W_j := jacobianErrorMatrix Jf st.x st.pHist st.vHist j k
  set y_j := V_jᵀ.toEuclideanLin (-f st.x)
  have h1 := norm_inexactNewtonResidual_le f Jf sr k x₀ j
  dsimp only at h1
  have h2 := hub j
  dsimp only at h2
  calc ‖inexactNewtonResidual f Jf st.x st_next.x‖
      ≤ (etaRatio V_j y_j (f st.x) + muRatio W_j y_j (f st.x)) * ‖f st.x‖ := h1
    _ ≤ c * ‖f st.x‖ := by
        have hcomm : etaRatio V_j y_j (f st.x) + muRatio W_j y_j (f st.x) ≤ c := by linarith
        exact mul_le_mul_of_nonneg_right hcomm (norm_nonneg _)

/-- **Theorem 1 (`\label{thm:nonsingular}`, uniform neighborhood version)**:
Let $f : \mathbb{R}^n \to \mathbb{R}^n$ be $C^1$ near a root $x^*$ with $J_f(x^*)$ nonsingular,
and suppose Assumption 1 (`HoldsUpperBoundAssumptionOn`) holds on a ball $B_\delta(x^*)$ with
uniform constant $c \in (0, 1)$. Then there exists $\delta_0 \in (0, \delta]$ such that for every
$x_0 \in B_{\delta_0}(x^*)$, the `nlKrylov(k)` iterates remain in $B_\delta(x^*)$, contract
linearly at rate $\tau = (c + 1)/2$ in the $J_f(x^*)$-norm, and converge to $x^*$. -/
theorem nlKrylov_nonsingular_local_convergence
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {Jf : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {x_star : EuclideanSpace ℝ (Fin n)}
    (hf : ContDiffAt ℝ 1 f x_star)
    (hJf : ∀ᶠ x in nhds x_star, HasFDerivAt f (Matrix.toEuclideanCLM (𝕜 := ℝ) (Jf x)) x)
    (hfx : f x_star = 0)
    (hJ_unit : IsUnit (Jf x_star))
    (sr : InnerSubroutine n) (k : ℕ)
    {δ : ℝ} (hδ : 0 < δ)
    (hass : HoldsUpperBoundAssumptionOn f Jf sr k (Metric.ball x_star δ)) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ δ₀ ≤ δ ∧
      ∀ x₀ ∈ Metric.ball x_star δ₀,
        (∀ j : ℕ, (nlKrylovRun f Jf sr k x₀ j).x ∈ Metric.ball x_star δ) ∧
        Filter.Tendsto (fun j ↦ (nlKrylovRun f Jf sr k x₀ j).x) Filter.atTop (nhds x_star) := by
  obtain ⟨c, hc0, hc1, hub⟩ := hass
  have hJ_cont : ContinuousAt Jf x_star := continuousAt_matrix_of_hasFDerivAt hf hJf
  obtain ⟨δ_init, δ₀, hδ_init_pos, hδ_init_le, hδ₀_le, hconv⟩ :=
    inexact_newton_local_convergence hJf hJ_cont hfx hJ_unit hδ hc0 hc1
  refine ⟨δ_init, hδ_init_pos, hδ_init_le.trans hδ₀_le, fun x₀ hx₀ ↦ ?_⟩
  have hx₀_δ : x₀ ∈ Metric.ball x_star δ :=
    Metric.ball_subset_ball (hδ_init_le.trans hδ₀_le) hx₀
  obtain ⟨hstay, _, htendsto⟩ :=
    hconv (fun j ↦ (nlKrylovRun f Jf sr k x₀ j).x) hx₀
      (fun j _ ↦ nlKrylovRun_inexact_bound_of_upperBound (hub x₀ hx₀_δ) j)
  exact ⟨fun j ↦ Metric.ball_subset_ball hδ₀_le (hstay j), htendsto⟩

/-- Trajectory-specific form of Theorem 1: if $x_0$ lies within the
uniform Dembo–Eisenstat–Steihaug basin $B_{\delta_0}(x^*)$ for $c \in (0, 1)$ and satisfies
`HoldsUpperBoundAssumption` with constant $c$, then the `nlKrylov(k)` iterates from $x_0$
converge to $x^*$. -/
theorem nlKrylov_converges_of_holdsUpperBoundAssumption
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {Jf : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {x_star : EuclideanSpace ℝ (Fin n)}
    (hf : ContDiffAt ℝ 1 f x_star)
    (hJf : ∀ᶠ x in nhds x_star, HasFDerivAt f (Matrix.toEuclideanCLM (𝕜 := ℝ) (Jf x)) x)
    (hfx : f x_star = 0)
    (hJ_unit : IsUnit (Jf x_star))
    (sr : InnerSubroutine n) (k : ℕ)
    {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧
      ∀ x₀ ∈ Metric.ball x_star δ₀,
        (∀ j : ℕ,
          let st := nlKrylovRun f Jf sr k x₀ j
          let V_j := windowMatrix st.vHist j k
          let W_j := jacobianErrorMatrix Jf st.x st.pHist st.vHist j k
          let y_j := V_jᵀ.toEuclideanLin (-f st.x)
          muRatio W_j y_j (f st.x) + etaRatio V_j y_j (f st.x) ≤ c) →
        Filter.Tendsto (fun j ↦ (nlKrylovRun f Jf sr k x₀ j).x) Filter.atTop (nhds x_star) := by
  have hJ_cont : ContinuousAt Jf x_star := continuousAt_matrix_of_hasFDerivAt hf hJf
  obtain ⟨δ_init, _, hδ_init_pos, _, _, hconv⟩ :=
    inexact_newton_local_convergence hJf hJ_cont hfx hJ_unit zero_lt_one hc0 hc1
  refine ⟨δ_init, hδ_init_pos, fun x₀ hx₀ hub ↦ ?_⟩
  obtain ⟨_, _, htendsto⟩ :=
    hconv (fun j ↦ (nlKrylovRun f Jf sr k x₀ j).x) hx₀
      (fun j _ ↦ nlKrylovRun_inexact_bound_of_upperBound hub j)
  exact htendsto

end NlKrylovNonsingular

end Papers.arxiv_2511_14713
