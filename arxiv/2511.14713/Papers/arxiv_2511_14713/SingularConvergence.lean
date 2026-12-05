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

public import Papers.arxiv_2511_14713.SingularJacobianInverse

import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Local Convergence of `nlKrylov` Methods for Singular Jacobians (Theorem 2)

Formalizes Section 5.2 Theorem 2 and Appendix B (`\section{Extended
proof of \Cref{thm:singular}}`) of Werner, Wan, and Międlar on local convergence of inexact Newton
and `nlKrylov` methods in a starlike cone neighborhood $W(\rho, \gamma)$ of a singular root $x^*$
whose Jacobian $J_f(x^*)$ has a one-dimensional null space $\mathcal{N} = \mathrm{span}\{\phi\}$.
All results are proved unconditionally under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2511_14713.singularCubicRemainder`: cubic remainder
  $r_3(x) = f(x) - (J_f(x)(x - x^*) - \tfrac{1}{2} H_f(x^*)(x - x^*, x - x^*))$
  (`\eqref{eq:fx0}`, `\eqref{eq:star}`).
- `Papers.arxiv_2511_14713.singularCubicRemainder_def`: definitional expansion of
  `singularCubicRemainder`.
- `Papers.arxiv_2511_14713.f_eq_jacobian_sub_half_blockOps`: block-operator decomposition of
  $f(x)$ around $x^*$ (`\eqref{eq:fx0}`, `\eqref{eq:star}`).
- `Papers.arxiv_2511_14713.norm_singularCubicRemainder_le`: cubic bound
  $\|r_3(x)\| \le 2 L_H \|x - x^*\|^3$ on $B_{\delta_f}(x^*)$.
- `Papers.arxiv_2511_14713.norm_f_le_on_singularCone`: cone residual bound
  $\|f(x)\| \le K_f \gamma \|x - x^*\|$ on $W(\rho, \gamma)$ (`nlKrylov_arxiv.tex:822, 1693`).
- `Papers.arxiv_2511_14713.singular_inexact_newton_one_step`: one-step expansion and bounds
  for $\|P_{\mathcal{X}}(x_+ - x^*)\|$ and $\|P_{\mathcal{N}}(x_+ - x^*)\|$
  (`\eqref{eq:singularupdate}`, `\eqref{eq:showconv}`, `\eqref{eq:boundPn}`).
- `Papers.arxiv_2511_14713.singular_inexact_newton_convergence`: inductive convergence of
  inexact Newton iterates under $\|t_j\| \le c \|f(x_j)\|^2$ with quadratic tangential decay
  and asymptotic null-space contraction factor $1/2$ (`\eqref{eq:ConvQuadTerm}`,
  `\eqref{eq:limitnull}`).
- `nlKrylov_singular_local_convergence`: **Theorem 2** specialized to `nlKrylov(k)` iterates.

## Source correspondence

Read against `nlKrylov_arxiv.tex` (`arXiv:2511.14713`):

- `\eqref{eq:expandf}`–`\eqref{eq:fx0}`, `\eqref{eq:expandfj}`–`\eqref{eq:star}`:
  `singularCubicRemainder`, `f_eq_jacobian_sub_half_blockOps`, `norm_singularCubicRemainder_le`.
- Residual cone bound (`nlKrylov_arxiv.tex:822, 1693`): `norm_f_le_on_singularCone`.
- `\eqref{eq:singularupdate}`, `\eqref{eq:xjupdate}`, `\eqref{eq:showconv}`, `\eqref{eq:boundPn}`:
  `singular_inexact_newton_one_step`.
- Theorem 2 (`\label{thm:singular}`, `\eqref{eq:ConvQuadTerm}`, `\eqref{eq:limitnull}`,
  Appendix B): `singular_inexact_newton_convergence`, `nlKrylov_singular_local_convergence`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2511_14713

open Filter Topology
open scoped InnerProductSpace Matrix

section TaylorExpansions

variable {n : ℕ}

/-- Cubic Taylor remainder $r_3(x) = f(x) - (J_f(x)(x - x^*) - \tfrac{1}{2} H_f(x^*)(x - x^*,
x - x^*))$ appearing in `\eqref{eq:fx0}` and `\eqref{eq:star}`. -/
noncomputable def singularCubicRemainder
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (Jf : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (Hf : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ]
      EuclideanSpace ℝ (Fin n))
    (x_star x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  let x_tilde := x - x_star
  f x - (Matrix.toEuclideanCLM (𝕜 := ℝ) (Jf x) x_tilde -
    (1 / 2 : ℝ) • (Hf x_tilde x_tilde))

/-- Definitional expansion of `singularCubicRemainder`. -/
theorem singularCubicRemainder_def
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (Jf : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (Hf : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ]
      EuclideanSpace ℝ (Fin n))
    (x_star x : EuclideanSpace ℝ (Fin n)) :
    singularCubicRemainder f Jf Hf x_star x =
      f x - (Matrix.toEuclideanCLM (𝕜 := ℝ) (Jf x) (x - x_star) -
        (1 / 2 : ℝ) • (Hf (x - x_star) (x - x_star))) := rfl

/-- Exact decomposition of $f(x)$ in terms of $J_f(x)\tilde{x}$, the block Hessian operators
$A_1, B_1, C_1, D_1$, and `singularCubicRemainder` (`\eqref{eq:fx0}`, `\eqref{eq:star}`). -/
theorem f_eq_jacobian_sub_half_blockOps
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (Jf : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (Hf : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ]
      EuclideanSpace ℝ (Fin n))
    {PN PX : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)}
    (hsum : ∀ v, PN v + PX v = v)
    (x_star x : EuclideanSpace ℝ (Fin n)) :
    let x_tilde := x - x_star
    f x = Matrix.toEuclideanCLM (𝕜 := ℝ) (Jf x) x_tilde -
      (1 / 2 : ℝ) • ((opA1 Hf PN PX x_tilde + opB1 Hf PN PX x_tilde +
        opC1 Hf PN PX x_tilde + opD1 Hf PN PX x_tilde) x_tilde) +
      singularCubicRemainder f Jf Hf x_star x := by
  dsimp only
  rw [← hessian_eq_sum_blockOps Hf hsum (x - x_star), singularCubicRemainder_def]
  abel

/-- Under Assumption 2 (`IsSingularRootAssumptions`), the second Fréchet derivative $H_f(x^*)$ is
symmetric as a bilinear map. -/
private lemma hessian_symm_of_assumptions
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {Jf : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {Hf : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ]
      EuclideanSpace ℝ (Fin n)}
    {x_star φ : EuclideanSpace ℝ (Fin n)}
    (hass : IsSingularRootAssumptions f Jf Hf x_star φ)
    (u v : EuclideanSpace ℝ (Fin n)) :
    Hf u v = Hf v u := by
  obtain ⟨δ_f, hδ_f_pos, _, _, hf_ball, hHf_deriv, _⟩ := hass.twice_lipschitz_diff
  have hev : ∀ᶠ y in nhds x_star,
      HasFDerivAt f (Matrix.toEuclideanCLM (𝕜 := ℝ) (Jf y)) y :=
    Metric.eventually_nhds_iff_ball.mpr ⟨δ_f, hδ_f_pos, hf_ball⟩
  exact second_derivative_symmetric_of_eventually_of_real hev hHf_deriv u v

/-- Fréchet derivative of the quadratic form $y \mapsto \tfrac{1}{2} H_f(y - x^*, y - x^*)$
when $H_f$ is symmetric. -/
private lemma hasFDerivAt_half_quadratic {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Hf : E →L[ℝ] E →L[ℝ] E)
    (hsymm : ∀ u v, Hf u v = Hf v u)
    (x_star y : E) :
    HasFDerivAt (fun z ↦ (1 / 2 : ℝ) • Hf (z - x_star) (z - x_star))
      (Hf (y - x_star)) y := by
  have hsub : HasFDerivAt (fun z ↦ z - x_star) (ContinuousLinearMap.id ℝ E) y :=
    (hasFDerivAt_id y).sub_const x_star
  have hlin : HasFDerivAt (fun z ↦ Hf (z - x_star)) Hf y :=
    (Hf.hasFDerivAt.comp y hsub).congr_fderiv (ContinuousLinearMap.comp_id Hf)
  have hquad : HasFDerivAt (fun z ↦ Hf (z - x_star) (z - x_star))
      ((Hf (y - x_star)).comp (ContinuousLinearMap.id ℝ E) + Hf.flip (y - x_star)) y :=
    hlin.clm_apply hsub
  have hscaled := hquad.const_smul (1 / 2 : ℝ)
  refine hscaled.congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
  simp only [smul_apply, add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.id_apply, ContinuousLinearMap.flip_apply]
  rw [hsymm v (y - x_star), ← two_smul ℝ (Hf (y - x_star) v), smul_smul]
  norm_num

/-- Second-order Taylor expansion on an abstract Fréchet-derivative family `Df`:
$\|f(x) - (Df(x^*)\tilde{x} + \tfrac{1}{2} H_f(x^*)(\tilde{x}, \tilde{x}))\| \le
L_H \|\tilde{x}\|^3$ on $B_{\delta_f}(x^*)$. -/
private lemma norm_f_sub_second_taylor_clm_le
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → E} {Df : E → E →L[ℝ] E} {Hf : E →L[ℝ] E →L[ℝ] E}
    {x_star : E} (hf_root : f x_star = 0)
    (hsymm : ∀ u v, Hf u v = Hf v u)
    {δ_f L_H : ℝ} (hL_H : 0 ≤ L_H)
    (hf_ball : ∀ y ∈ Metric.ball x_star δ_f, HasFDerivAt f (Df y) y)
    (hJ_taylor : ∀ y ∈ Metric.ball x_star δ_f,
      ‖Df y - Df x_star - Hf (y - x_star)‖ ≤ L_H * ‖y - x_star‖ ^ 2)
    {x : E} (hx : x ∈ Metric.ball x_star δ_f) :
    ‖f x - (Df x_star (x - x_star) +
      (1 / 2 : ℝ) • Hf (x - x_star) (x - x_star))‖ ≤ L_H * ‖x - x_star‖ ^ 3 := by
  let r : ℝ := ‖x - x_star‖
  have hr_lt : r < δ_f := by
    dsimp only [r]
    rw [← dist_eq_norm]
    exact Metric.mem_ball.mp hx
  have hsub_ball : Metric.closedBall x_star r ⊆ Metric.ball x_star δ_f :=
    Metric.closedBall_subset_ball hr_lt
  have hbound_on : ∀ y ∈ Metric.closedBall x_star r,
      ‖(Df y - Hf (y - x_star)) - Df x_star‖ ≤ L_H * r ^ 2 := by
    intro y hy
    have hy_r : ‖y - x_star‖ ≤ r := by
      dsimp only [r]
      rw [← dist_eq_norm]
      exact Metric.mem_closedBall.mp hy
    rw [sub_right_comm]
    calc ‖Df y - Df x_star - Hf (y - x_star)‖
        ≤ L_H * ‖y - x_star‖ ^ 2 := hJ_taylor y (hsub_ball hy)
      _ ≤ L_H * r ^ 2 := by gcongr
  have hmvt := Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le' (φ := Df x_star)
    (fun y hy ↦ ((hf_ball y (hsub_ball hy)).sub
      (hasFDerivAt_half_quadratic Hf hsymm x_star y)).hasFDerivWithinAt)
    hbound_on (convex_closedBall x_star r)
    (Metric.mem_closedBall_self (norm_nonneg _))
    (Metric.mem_closedBall.mpr (by rw [dist_eq_norm]))
  have h_eq : f x - (Df x_star (x - x_star) + (1 / 2 : ℝ) • Hf (x - x_star) (x - x_star)) =
      (f x - (1 / 2 : ℝ) • Hf (x - x_star) (x - x_star)) -
      (f x_star - (1 / 2 : ℝ) • Hf (x_star - x_star) (x_star - x_star)) -
      Df x_star (x - x_star) := by
    rw [hf_root, sub_self, map_zero, smul_zero]
    abel
  calc ‖f x - (Df x_star (x - x_star) + (1 / 2 : ℝ) • Hf (x - x_star) (x - x_star))‖
      = ‖(f x - (1 / 2 : ℝ) • Hf (x - x_star) (x - x_star)) -
          (f x_star - (1 / 2 : ℝ) • Hf (x_star - x_star) (x_star - x_star)) -
          Df x_star (x - x_star)‖ := congrArg norm h_eq
    _ ≤ (L_H * r ^ 2) * ‖x - x_star‖ := hmvt
    _ = L_H * ‖x - x_star‖ ^ 3 := by dsimp only [r]; ring

/-- Second-order Taylor expansion of $f$ around $x^*$ (`\eqref{eq:expandf}`):
$\|f(x) - (J_f(x^*)\tilde{x} + \tfrac{1}{2} H_f(x^*)(\tilde{x}, \tilde{x}))\| \le
L_H \|\tilde{x}\|^3$ on $B_{\delta_f}(x^*)$. -/
private lemma norm_f_sub_second_taylor_le
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {Jf : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {Hf : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ]
      EuclideanSpace ℝ (Fin n)}
    {x_star φ : EuclideanSpace ℝ (Fin n)}
    (hass : IsSingularRootAssumptions f Jf Hf x_star φ)
    {δ_f L_H : ℝ} (hL_H : 0 ≤ L_H)
    (hf_ball : ∀ y ∈ Metric.ball x_star δ_f,
      HasFDerivAt f (Matrix.toEuclideanCLM (𝕜 := ℝ) (Jf y)) y)
    (hJ_taylor : ∀ y ∈ Metric.ball x_star δ_f,
      ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (Jf y) -
        Matrix.toEuclideanCLM (𝕜 := ℝ) (Jf x_star) - Hf (y - x_star)‖ ≤
          L_H * ‖y - x_star‖ ^ 2)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Metric.ball x_star δ_f) :
    ‖f x - (Matrix.toEuclideanCLM (𝕜 := ℝ) (Jf x_star) (x - x_star) +
      (1 / 2 : ℝ) • Hf (x - x_star) (x - x_star))‖ ≤ L_H * ‖x - x_star‖ ^ 3 :=
  norm_f_sub_second_taylor_clm_le hass.root (hessian_symm_of_assumptions hass)
    hL_H hf_ball hJ_taylor hx

/-- Cubic bound $\|r_3(x)\| \le 2 L_H \|x - x^*\|^3$ on $B_{\delta_f}(x^*)$
(`\eqref{eq:fx0}`, `\eqref{eq:star}`). -/
theorem norm_singularCubicRemainder_le
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {Jf : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {Hf : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ]
      EuclideanSpace ℝ (Fin n)}
    {x_star φ : EuclideanSpace ℝ (Fin n)}
    (hass : IsSingularRootAssumptions f Jf Hf x_star φ)
    {δ_f L_H : ℝ} (hL_H : 0 ≤ L_H)
    (hf_ball : ∀ y ∈ Metric.ball x_star δ_f,
      HasFDerivAt f (Matrix.toEuclideanCLM (𝕜 := ℝ) (Jf y)) y)
    (hJ_taylor : ∀ y ∈ Metric.ball x_star δ_f,
      ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (Jf y) -
        Matrix.toEuclideanCLM (𝕜 := ℝ) (Jf x_star) - Hf (y - x_star)‖ ≤
          L_H * ‖y - x_star‖ ^ 2)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Metric.ball x_star δ_f) :
    ‖singularCubicRemainder f Jf Hf x_star x‖ ≤ (2 * L_H) * ‖x - x_star‖ ^ 3 := by
  let Jstar := Matrix.toEuclideanCLM (𝕜 := ℝ) (Jf x_star)
  let Jx := Matrix.toEuclideanCLM (𝕜 := ℝ) (Jf x)
  let x_tilde := x - x_star
  have h1 : ‖f x - (Jstar x_tilde + (1 / 2 : ℝ) • Hf x_tilde x_tilde)‖ ≤
      L_H * ‖x_tilde‖ ^ 3 :=
    norm_f_sub_second_taylor_le hass hL_H hf_ball hJ_taylor hx
  have h2 : ‖Jx x_tilde - (Jstar x_tilde + Hf x_tilde x_tilde)‖ ≤ L_H * ‖x_tilde‖ ^ 3 := by
    have heq : Jx x_tilde - (Jstar x_tilde + Hf x_tilde x_tilde) =
        (Jx - Jstar - Hf x_tilde) x_tilde := by
      simp only [sub_apply]
      abel
    rw [heq]
    calc ‖(Jx - Jstar - Hf x_tilde) x_tilde‖
        ≤ ‖Jx - Jstar - Hf x_tilde‖ * ‖x_tilde‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ (L_H * ‖x_tilde‖ ^ 2) * ‖x_tilde‖ := by gcongr; exact hJ_taylor x hx
      _ = L_H * ‖x_tilde‖ ^ 3 := by ring
  have hid : singularCubicRemainder f Jf Hf x_star x =
      (f x - (Jstar x_tilde + (1 / 2 : ℝ) • Hf x_tilde x_tilde)) -
        (Jx x_tilde - (Jstar x_tilde + Hf x_tilde x_tilde)) := by
    rw [singularCubicRemainder_def]
    dsimp only [Jx, x_tilde]
    module
  rw [hid]
  calc ‖(f x - (Jstar x_tilde + (1 / 2 : ℝ) • Hf x_tilde x_tilde)) -
        (Jx x_tilde - (Jstar x_tilde + Hf x_tilde x_tilde))‖
      ≤ ‖f x - (Jstar x_tilde + (1 / 2 : ℝ) • Hf x_tilde x_tilde)‖ +
          ‖Jx x_tilde - (Jstar x_tilde + Hf x_tilde x_tilde)‖ := norm_sub_le _ _
    _ ≤ L_H * ‖x_tilde‖ ^ 3 + L_H * ‖x_tilde‖ ^ 3 := add_le_add h1 h2
    _ = (2 * L_H) * ‖x_tilde‖ ^ 3 := by ring

/-- Cone residual bound (`nlKrylov_arxiv.tex:822, 1693`): inside $W(\rho, \gamma)$ with
$0 \le \gamma \le 1$, $\rho \le 1$, $\rho \le \gamma$, and $x \in B_{\delta_f}(x^*)$,
$\|f(x)\| \le K_f \gamma \|x - x^*\|$. -/
theorem norm_f_le_on_singularCone
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {Jf : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {Hf : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ]
      EuclideanSpace ℝ (Fin n)}
    {x_star φ : EuclideanSpace ℝ (Fin n)}
    (hass : IsSingularRootAssumptions f Jf Hf x_star φ)
    {δ_f L_H : ℝ} (hL_H : 0 ≤ L_H)
    (hf_ball : ∀ y ∈ Metric.ball x_star δ_f,
      HasFDerivAt f (Matrix.toEuclideanCLM (𝕜 := ℝ) (Jf y)) y)
    (hJ_taylor : ∀ y ∈ Metric.ball x_star δ_f,
      ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (Jf y) -
        Matrix.toEuclideanCLM (𝕜 := ℝ) (Jf x_star) - Hf (y - x_star)‖ ≤
          L_H * ‖y - x_star‖ ^ 2)
    {ρ γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (hρ1 : ρ ≤ 1) (hργ : ρ ≤ γ)
    {x : EuclideanSpace ℝ (Fin n)}
    (hx_cone : x ∈ singularCone x_star
      (nullProj (Matrix.toEuclideanCLM (𝕜 := ℝ) (Jf x_star)) hass.compl_ker_range)
      (rangeProj (Matrix.toEuclideanCLM (𝕜 := ℝ) (Jf x_star)) hass.compl_ker_range) ρ γ)
    (hx_ball : x ∈ Metric.ball x_star δ_f) :
    let Jstar := Matrix.toEuclideanCLM (𝕜 := ℝ) (Jf x_star)
    let PN := nullProj Jstar hass.compl_ker_range
    let K_f := (‖Jstar‖ + ‖Hf‖ + 2 * L_H) * (‖PN‖ + 1)
    ‖f x‖ ≤ K_f * γ * ‖x - x_star‖ := by
  dsimp only
  let Jstar := Matrix.toEuclideanCLM (𝕜 := ℝ) (Jf x_star)
  let hcompl := hass.compl_ker_range
  let PN := nullProj Jstar hcompl
  let PX := rangeProj Jstar hcompl
  let x_tilde := x - x_star
  have hx_le_ρ : ‖x_tilde‖ ≤ ρ := hx_cone.2.1
  have hx_le_one : ‖x_tilde‖ ≤ 1 := hx_le_ρ.trans hρ1
  have hx_le_γ : ‖x_tilde‖ ≤ γ := hx_le_ρ.trans hργ
  have hx_cone_PN : ‖x_tilde‖ ≤ (1 + γ) * ‖PN x_tilde‖ :=
    norm_sub_le_of_mem_singularCone (nullProj_add_rangeProj Jstar hcompl) hx_cone
  have htaylor := norm_f_sub_second_taylor_le hass hL_H hf_ball hJ_taylor hx_ball
  have hf_split : f x = Jstar (PX x_tilde) + (1 / 2 : ℝ) • Hf x_tilde x_tilde +
      (f x - (Jstar x_tilde + (1 / 2 : ℝ) • Hf x_tilde x_tilde)) := by
    rw [apply_rangeProj_eq Jstar hcompl x_tilde]
    abel
  have h1 : ‖Jstar (PX x_tilde)‖ ≤ ‖Jstar‖ * (γ * ‖PN x_tilde‖) := by
    calc ‖Jstar (PX x_tilde)‖ ≤ ‖Jstar‖ * ‖PX x_tilde‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ ‖Jstar‖ * (γ * ‖PN x_tilde‖) := by gcongr; exact hx_cone.2.2
  have h2 : ‖(1 / 2 : ℝ) • Hf x_tilde x_tilde‖ ≤ ‖Hf‖ * (γ * ‖PN x_tilde‖) := by
    calc ‖(1 / 2 : ℝ) • Hf x_tilde x_tilde‖
        = (1 / 2 : ℝ) * ‖Hf x_tilde x_tilde‖ := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      _ ≤ (1 / 2 : ℝ) * (‖Hf‖ * ‖x_tilde‖ * ‖x_tilde‖) := by
          gcongr
          exact (ContinuousLinearMap.le_opNorm _ _).trans
            (mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _))
      _ ≤ (1 / 2 : ℝ) * (‖Hf‖ * γ * ((1 + γ) * ‖PN x_tilde‖)) := by gcongr
      _ ≤ (1 / 2 : ℝ) * (‖Hf‖ * γ * (2 * ‖PN x_tilde‖)) := by gcongr; linarith
      _ = ‖Hf‖ * (γ * ‖PN x_tilde‖) := by ring
  have h3 : ‖f x - (Jstar x_tilde + (1 / 2 : ℝ) • Hf x_tilde x_tilde)‖ ≤
      (2 * L_H) * (γ * ‖PN x_tilde‖) := by
    calc ‖f x - (Jstar x_tilde + (1 / 2 : ℝ) • Hf x_tilde x_tilde)‖
        ≤ L_H * ‖x_tilde‖ ^ 3 := htaylor
      _ = L_H * (‖x_tilde‖ * (‖x_tilde‖ * ‖x_tilde‖)) := by ring
      _ ≤ L_H * (1 * (γ * ((1 + γ) * ‖PN x_tilde‖))) := by gcongr
      _ ≤ L_H * (1 * (γ * (2 * ‖PN x_tilde‖))) := by gcongr; linarith
      _ = (2 * L_H) * (γ * ‖PN x_tilde‖) := by ring
  have hPN_le : ‖PN x_tilde‖ ≤ (‖PN‖ + 1) * ‖x_tilde‖ :=
    (ContinuousLinearMap.le_opNorm PN x_tilde).trans
      (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))
  conv_lhs => rw [hf_split]
  calc ‖Jstar (PX x_tilde) + (1 / 2 : ℝ) • Hf x_tilde x_tilde +
          (f x - (Jstar x_tilde + (1 / 2 : ℝ) • Hf x_tilde x_tilde))‖
      ≤ ‖Jstar (PX x_tilde) + (1 / 2 : ℝ) • Hf x_tilde x_tilde‖ +
          ‖f x - (Jstar x_tilde + (1 / 2 : ℝ) • Hf x_tilde x_tilde)‖ := norm_add_le _ _
    _ ≤ ‖Jstar (PX x_tilde)‖ + ‖(1 / 2 : ℝ) • Hf x_tilde x_tilde‖ +
          ‖f x - (Jstar x_tilde + (1 / 2 : ℝ) • Hf x_tilde x_tilde)‖ := by
        linarith [norm_add_le (Jstar (PX x_tilde)) ((1 / 2 : ℝ) • Hf x_tilde x_tilde)]
    _ ≤ ‖Jstar‖ * (γ * ‖PN x_tilde‖) + ‖Hf‖ * (γ * ‖PN x_tilde‖) +
          (2 * L_H) * (γ * ‖PN x_tilde‖) := by linarith
    _ = (‖Jstar‖ + ‖Hf‖ + 2 * L_H) * γ * ‖PN x_tilde‖ := by ring
    _ ≤ (‖Jstar‖ + ‖Hf‖ + 2 * L_H) * γ * ((‖PN‖ + 1) * ‖x_tilde‖) := by gcongr
    _ = ((‖Jstar‖ + ‖Hf‖ + 2 * L_H) * (‖PN‖ + 1)) * γ * ‖x_tilde‖ := by ring

end TaylorExpansions

section OneStepSingularUpdate

variable {n : ℕ}

/-- Algebraic expansion of a single singular inexact Newton step $x_+ - x^* = \tilde{x} -
J_f(x)^{-1}(f(x) - t)$ using `singularCubicRemainder` and `opD1InvExt`
(`\eqref{eq:singularupdate}`, `\eqref{eq:xjupdate}`). -/
private lemma singular_step_expansion
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {Jf : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {Hf : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ]
      EuclideanSpace ℝ (Fin n)}
    {Jstar PN PX : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)}
    (hcompl : IsCompl (nullSpace Jstar) (rangeSpace Jstar))
    (hsum : ∀ v, PN v + PX v = v)
    {x_star x x_next : EuclideanSpace ℝ (Fin n)}
    (hJx_inv : (Matrix.toEuclideanCLM (𝕜 := ℝ) (Jf x)).IsInvertible) :
    let x_tilde := x - x_star
    let Jx := Matrix.toEuclideanCLM (𝕜 := ℝ) (Jf x)
    let D1plus := opD1InvExt Jstar hcompl Hf x_tilde
    let t := inexactNewtonResidual f Jf x x_next
    let r3 := singularCubicRemainder f Jf Hf x_star x
    x_next - x_star =
      (1 / 2 : ℝ) • PN x_tilde +
      (1 / 2 : ℝ) • Jx.inverse (opA1 Hf PN PX x_tilde x_tilde) +
      (1 / 2 : ℝ) • Jx.inverse (opB1 Hf PN PX x_tilde x_tilde) +
      (1 / 2 : ℝ) • D1plus (opC1 Hf PN PX x_tilde x_tilde) +
      (1 / 2 : ℝ) • (Jx.inverse - D1plus) (opC1 Hf PN PX x_tilde x_tilde) +
      (1 / 2 : ℝ) • (Jx.inverse (opD1 Hf PN PX x_tilde x_tilde) - PN x_tilde) -
      D1plus r3 -
      (Jx.inverse - D1plus) r3 +
      D1plus t +
      (Jx.inverse - D1plus) t := by
  dsimp only
  let x_tilde := x - x_star
  let Jx := Matrix.toEuclideanCLM (𝕜 := ℝ) (Jf x)
  let D1plus := opD1InvExt Jstar hcompl Hf x_tilde
  let t := inexactNewtonResidual f Jf x x_next
  let r3 := singularCubicRemainder f Jf Hf x_star x
  let A1x := opA1 Hf PN PX x_tilde x_tilde
  let B1x := opB1 Hf PN PX x_tilde x_tilde
  let C1x := opC1 Hf PN PX x_tilde x_tilde
  let D1x := opD1 Hf PN PX x_tilde x_tilde
  have hf_exp : f x = Jx x_tilde - (1 / 2 : ℝ) • (A1x + B1x + C1x + D1x) + r3 := by
    simpa [x_tilde, Jx, A1x, B1x, C1x, D1x, r3] using
      f_eq_jacobian_sub_half_blockOps f Jf Hf hsum x_star x
  have hJx_step : Jx (x_next - x_star) =
      (1 / 2 : ℝ) • (A1x + B1x + C1x + D1x) - r3 + t := by
    have ht_eq : t = Jx (x_next - x_star) - Jx x_tilde + f x := by
      dsimp only [t]
      rw [inexactNewtonResidual_def]
      have hdiff : x_next - x = (x_next - x_star) - x_tilde := by dsimp [x_tilde]; abel
      rw [hdiff, map_sub]
      simp only [Jx, Matrix.toEuclideanCLM_apply]
    rw [ht_eq, hf_exp]
    abel
  have hstep : x_next - x_star = Jx.inverse ((1 / 2 : ℝ) • (A1x + B1x + C1x + D1x) - r3 + t) := by
    rw [← hJx_step, hJx_inv.inverse_apply_self]
  rw [hstep, map_add, map_sub, map_smul, map_add, map_add, map_add, smul_add, smul_add, smul_add]
  have hC1_split : Jx.inverse C1x = D1plus C1x + (Jx.inverse - D1plus) C1x := by
    simp only [sub_apply]; abel
  have hD1_split : Jx.inverse D1x = PN x_tilde + (Jx.inverse D1x - PN x_tilde) := by abel
  have hr3_split : Jx.inverse r3 = D1plus r3 + (Jx.inverse - D1plus) r3 := by
    simp only [sub_apply]; abel
  have ht_split : Jx.inverse t = D1plus t + (Jx.inverse - D1plus) t := by
    simp only [sub_apply]; abel
  rw [hC1_split, hD1_split, hr3_split, ht_split, smul_add, smul_add]
  dsimp only [x_tilde, Jx, D1plus, t, r3, A1x, B1x, C1x, D1x]
  abel_nf

/-- Helper combining norms of 6 vectors `v₁ + v₂ + v₃ + v₄ - v₅ + v₆`. -/
private lemma norm_six_terms_le {E : Type*} [NormedAddCommGroup E]
    (v₁ v₂ v₃ v₄ v₅ v₆ : E) :
    ‖v₁ + v₂ + v₃ + v₄ - v₅ + v₆‖ ≤
      ‖v₁‖ + ‖v₂‖ + ‖v₃‖ + ‖v₄‖ + ‖v₅‖ + ‖v₆‖ := by
  calc ‖v₁ + v₂ + v₃ + v₄ - v₅ + v₆‖
      ≤ ‖v₁ + v₂ + v₃ + v₄ - v₅‖ + ‖v₆‖ := norm_add_le _ _
    _ ≤ (‖v₁ + v₂ + v₃ + v₄‖ + ‖v₅‖) + ‖v₆‖ := by gcongr; exact norm_sub_le _ _
    _ ≤ ((‖v₁ + v₂ + v₃‖ + ‖v₄‖) + ‖v₅‖) + ‖v₆‖ := by gcongr; exact norm_add_le _ _
    _ ≤ (((‖v₁ + v₂‖ + ‖v₃‖) + ‖v₄‖) + ‖v₅‖) + ‖v₆‖ := by gcongr; exact norm_add_le _ _
    _ ≤ ((((‖v₁‖ + ‖v₂‖) + ‖v₃‖) + ‖v₄‖) + ‖v₅‖) + ‖v₆‖ := by gcongr; exact norm_add_le _ _
    _ = ‖v₁‖ + ‖v₂‖ + ‖v₃‖ + ‖v₄‖ + ‖v₅‖ + ‖v₆‖ := by ring

/-- Helper combining norms of 9 vectors `u₁ + u₂ + u₃ + u₄ + u₅ - u₆ - u₇ + u₈ + u₉`. -/
private lemma norm_nine_terms_le {E : Type*} [NormedAddCommGroup E]
    (u₁ u₂ u₃ u₄ u₅ u₆ u₇ u₈ u₉ : E) :
    ‖u₁ + u₂ + u₃ + u₄ + u₅ - u₆ - u₇ + u₈ + u₉‖ ≤
      ‖u₁‖ + ‖u₂‖ + ‖u₃‖ + ‖u₄‖ + ‖u₅‖ + ‖u₆‖ + ‖u₇‖ + ‖u₈‖ + ‖u₉‖ := by
  calc ‖u₁ + u₂ + u₃ + u₄ + u₅ - u₆ - u₇ + u₈ + u₉‖
      ≤ ‖u₁ + u₂ + u₃ + u₄ + u₅ - u₆ - u₇ + u₈‖ + ‖u₉‖ := norm_add_le _ _
    _ ≤ (‖u₁ + u₂ + u₃ + u₄ + u₅ - u₆ - u₇‖ + ‖u₈‖) + ‖u₉‖ := by gcongr; exact norm_add_le _ _
    _ ≤ ((‖u₁ + u₂ + u₃ + u₄ + u₅ - u₆‖ + ‖u₇‖) + ‖u₈‖) + ‖u₉‖ := by
          gcongr; exact norm_sub_le _ _
    _ ≤ (((‖u₁ + u₂ + u₃ + u₄ + u₅‖ + ‖u₆‖) + ‖u₇‖) + ‖u₈‖) + ‖u₉‖ := by
          gcongr; exact norm_sub_le _ _
    _ ≤ ((((‖u₁ + u₂ + u₃ + u₄‖ + ‖u₅‖) + ‖u₆‖) + ‖u₇‖) + ‖u₈‖) + ‖u₉‖ := by
          gcongr; exact norm_add_le _ _
    _ ≤ (((((‖u₁ + u₂ + u₃‖ + ‖u₄‖) + ‖u₅‖) + ‖u₆‖) + ‖u₇‖) + ‖u₈‖) + ‖u₉‖ := by
          gcongr; exact norm_add_le _ _
    _ ≤ ((((((‖u₁ + u₂‖ + ‖u₃‖) + ‖u₄‖) + ‖u₅‖) + ‖u₆‖) + ‖u₇‖) + ‖u₈‖) + ‖u₉‖ := by
          gcongr; exact norm_add_le _ _
    _ ≤ (((((((‖u₁‖ + ‖u₂‖) + ‖u₃‖) + ‖u₄‖) + ‖u₅‖) + ‖u₆‖) + ‖u₇‖) + ‖u₈‖) + ‖u₉‖ := by
          gcongr; exact norm_add_le _ _
    _ = ‖u₁‖ + ‖u₂‖ + ‖u₃‖ + ‖u₄‖ + ‖u₅‖ + ‖u₆‖ + ‖u₇‖ + ‖u₈‖ + ‖u₉‖ := by ring

/-- Tangential range-space bound $\|P_{\mathcal{X}}(x_+ - x^*)\| \le K_1 \|\tilde{x}\|^2$
(`\eqref{eq:showconv}`). -/
private lemma singular_step_rangeProj_bound
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {Jf : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {Hf : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ]
      EuclideanSpace ℝ (Fin n)}
    {Jstar PN PX : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)}
    (hcompl : IsCompl (nullSpace Jstar) (rangeSpace Jstar))
    (hsum : ∀ v, PN v + PX v = v)
    {x_star x x_next : EuclideanSpace ℝ (Fin n)}
    {C_inv L_H c K_f : ℝ}
    (hJx_inv : (Matrix.toEuclideanCLM (𝕜 := ℝ) (Jf x)).IsInvertible)
    (hJinv_rem : ‖(Matrix.toEuclideanCLM (𝕜 := ℝ) (Jf x)).inverse -
      opD1InvExt Jstar hcompl Hf (x - x_star)‖ ≤ C_inv)
    (hPX_Jinv : ∀ w, ‖PX ((Matrix.toEuclideanCLM (𝕜 := ℝ) (Jf x)).inverse w)‖ ≤ C_inv * ‖w‖)
    (hJinv_D1 : ‖(Matrix.toEuclideanCLM (𝕜 := ℝ) (Jf x)).inverse
        (opD1 Hf PN PX (x - x_star) (x - x_star)) - PN (x - x_star)‖ ≤
      C_inv * ‖opD1 Hf PN PX (x - x_star) (x - x_star)‖)
    (hPX_PN : ∀ v, PX (PN v) = 0)
    (hPX_D1 : ∀ w, PX (opD1InvExt Jstar hcompl Hf (x - x_star) w) = 0)
    (hr3_sq : ‖singularCubicRemainder f Jf Hf x_star x‖ ≤ (2 * L_H) * ‖x - x_star‖ ^ 2)
    (ht_sq : ‖inexactNewtonResidual f Jf x x_next‖ ≤ c * K_f ^ 2 * ‖x - x_star‖ ^ 2) :
    let K_A := ‖PX‖ * ‖Hf‖ * ‖PX‖
    let K_B := ‖PX‖ * ‖Hf‖ * ‖PN‖
    let K_C := ‖PN‖ * ‖Hf‖ * ‖PX‖
    let K_D := ‖PN‖ * ‖Hf‖ * ‖PN‖
    let K₁ := (1 / 2) * C_inv * (K_A + K_B) +
      ‖PX‖ * C_inv * ((1 / 2) * (K_C + K_D) + 2 * L_H + c * K_f ^ 2) + 1
    ‖PX (x_next - x_star)‖ ≤ K₁ * ‖x - x_star‖ ^ 2 := by
  dsimp only
  let x_tilde := x - x_star
  let Jx := Matrix.toEuclideanCLM (𝕜 := ℝ) (Jf x)
  let D1plus := opD1InvExt Jstar hcompl Hf x_tilde
  let K_A := ‖PX‖ * ‖Hf‖ * ‖PX‖
  let K_B := ‖PX‖ * ‖Hf‖ * ‖PN‖
  let K_C := ‖PN‖ * ‖Hf‖ * ‖PX‖
  let K_D := ‖PN‖ * ‖Hf‖ * ‖PN‖
  let t := inexactNewtonResidual f Jf x x_next
  let r3 := singularCubicRemainder f Jf Hf x_star x
  have hC_inv_nonneg : 0 ≤ C_inv := (norm_nonneg _).trans hJinv_rem
  have half_pos : (0 : ℝ) < 1 / 2 := by norm_num
  have hrem_op : ∀ w, ‖(Jx.inverse - D1plus) w‖ ≤ C_inv * ‖w‖ := fun w ↦
    (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right hJinv_rem (norm_nonneg _))
  have hA1 : ‖opA1 Hf PN PX x_tilde x_tilde‖ ≤ K_A * ‖x_tilde‖ ^ 2 :=
    (ContinuousLinearMap.le_opNorm _ _).trans
      ((mul_le_mul_of_nonneg_right (norm_opA1_le Hf PN PX x_tilde) (norm_nonneg _)).trans_eq
        (by dsimp [K_A]; ring))
  have hB1 : ‖opB1 Hf PN PX x_tilde x_tilde‖ ≤ K_B * ‖x_tilde‖ ^ 2 :=
    (ContinuousLinearMap.le_opNorm _ _).trans
      ((mul_le_mul_of_nonneg_right (norm_opB1_le Hf PN PX x_tilde) (norm_nonneg _)).trans_eq
        (by dsimp [K_B]; ring))
  have hC1 : ‖opC1 Hf PN PX x_tilde x_tilde‖ ≤ K_C * ‖x_tilde‖ ^ 2 :=
    (ContinuousLinearMap.le_opNorm _ _).trans
      ((mul_le_mul_of_nonneg_right (norm_opC1_le Hf PN PX x_tilde) (norm_nonneg _)).trans_eq
        (by dsimp [K_C]; ring))
  have hD1 : ‖opD1 Hf PN PX x_tilde x_tilde‖ ≤ K_D * ‖x_tilde‖ ^ 2 :=
    (ContinuousLinearMap.le_opNorm _ _).trans
      ((mul_le_mul_of_nonneg_right (norm_opD1_le Hf PN PX x_tilde) (norm_nonneg _)).trans_eq
        (by dsimp [K_D]; ring))
  have hPX_eq : PX (x_next - x_star) =
      (1 / 2 : ℝ) • PX (Jx.inverse (opA1 Hf PN PX x_tilde x_tilde)) +
      (1 / 2 : ℝ) • PX (Jx.inverse (opB1 Hf PN PX x_tilde x_tilde)) +
      (1 / 2 : ℝ) • PX ((Jx.inverse - D1plus) (opC1 Hf PN PX x_tilde x_tilde)) +
      (1 / 2 : ℝ) • PX (Jx.inverse (opD1 Hf PN PX x_tilde x_tilde) - PN x_tilde) -
      PX ((Jx.inverse - D1plus) r3) +
      PX ((Jx.inverse - D1plus) t) := by
    have h0 := congrArg PX
      (@singular_step_expansion n f Jf Hf Jstar PN PX hcompl hsum x_star x x_next hJx_inv)
    rw [h0]
    simp only [PX.map_add, PX.map_sub, PX.map_smul, hPX_PN, hPX_D1, smul_zero, add_zero,
      sub_zero, zero_add]
    rfl
  have t1 : ‖(1 / 2 : ℝ) • PX (Jx.inverse (opA1 Hf PN PX x_tilde x_tilde))‖ ≤
      ((1 / 2) * C_inv * K_A) * ‖x_tilde‖ ^ 2 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos half_pos]
    calc (1 / 2 : ℝ) * ‖PX (Jx.inverse (opA1 Hf PN PX x_tilde x_tilde))‖
        ≤ (1 / 2 : ℝ) * (C_inv * ‖opA1 Hf PN PX x_tilde x_tilde‖) := by gcongr; exact hPX_Jinv _
      _ ≤ (1 / 2 : ℝ) * (C_inv * (K_A * ‖x_tilde‖ ^ 2)) := by gcongr
      _ = ((1 / 2) * C_inv * K_A) * ‖x_tilde‖ ^ 2 := by ring
  have t2 : ‖(1 / 2 : ℝ) • PX (Jx.inverse (opB1 Hf PN PX x_tilde x_tilde))‖ ≤
      ((1 / 2) * C_inv * K_B) * ‖x_tilde‖ ^ 2 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos half_pos]
    calc (1 / 2 : ℝ) * ‖PX (Jx.inverse (opB1 Hf PN PX x_tilde x_tilde))‖
        ≤ (1 / 2 : ℝ) * (C_inv * ‖opB1 Hf PN PX x_tilde x_tilde‖) := by gcongr; exact hPX_Jinv _
      _ ≤ (1 / 2 : ℝ) * (C_inv * (K_B * ‖x_tilde‖ ^ 2)) := by gcongr
      _ = ((1 / 2) * C_inv * K_B) * ‖x_tilde‖ ^ 2 := by ring
  have t3 : ‖(1 / 2 : ℝ) • PX ((Jx.inverse - D1plus) (opC1 Hf PN PX x_tilde x_tilde))‖ ≤
      (‖PX‖ * C_inv * ((1 / 2) * K_C)) * ‖x_tilde‖ ^ 2 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos half_pos]
    calc (1 / 2 : ℝ) * ‖PX ((Jx.inverse - D1plus) (opC1 Hf PN PX x_tilde x_tilde))‖
        ≤ (1 / 2 : ℝ) * (‖PX‖ * (C_inv * ‖opC1 Hf PN PX x_tilde x_tilde‖)) := by
          gcongr
          exact (ContinuousLinearMap.le_opNorm _ _).trans
            (mul_le_mul_of_nonneg_left (hrem_op _) (norm_nonneg _))
      _ ≤ (1 / 2 : ℝ) * (‖PX‖ * (C_inv * (K_C * ‖x_tilde‖ ^ 2))) := by gcongr
      _ = (‖PX‖ * C_inv * ((1 / 2) * K_C)) * ‖x_tilde‖ ^ 2 := by ring
  have t4 : ‖(1 / 2 : ℝ) • PX (Jx.inverse (opD1 Hf PN PX x_tilde x_tilde) - PN x_tilde)‖ ≤
      (‖PX‖ * C_inv * ((1 / 2) * K_D)) * ‖x_tilde‖ ^ 2 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos half_pos]
    calc (1 / 2 : ℝ) * ‖PX (Jx.inverse (opD1 Hf PN PX x_tilde x_tilde) - PN x_tilde)‖
        ≤ (1 / 2 : ℝ) * (‖PX‖ * (C_inv * ‖opD1 Hf PN PX x_tilde x_tilde‖)) := by
          gcongr
          exact (ContinuousLinearMap.le_opNorm _ _).trans
            (mul_le_mul_of_nonneg_left hJinv_D1 (norm_nonneg _))
      _ ≤ (1 / 2 : ℝ) * (‖PX‖ * (C_inv * (K_D * ‖x_tilde‖ ^ 2))) := by gcongr
      _ = (‖PX‖ * C_inv * ((1 / 2) * K_D)) * ‖x_tilde‖ ^ 2 := by ring
  have t5 : ‖PX ((Jx.inverse - D1plus) r3)‖ ≤ (‖PX‖ * C_inv * (2 * L_H)) * ‖x_tilde‖ ^ 2 := by
    calc ‖PX ((Jx.inverse - D1plus) r3)‖
        ≤ ‖PX‖ * (C_inv * ‖r3‖) :=
          (ContinuousLinearMap.le_opNorm _ _).trans
            (mul_le_mul_of_nonneg_left (hrem_op _) (norm_nonneg _))
      _ ≤ ‖PX‖ * (C_inv * ((2 * L_H) * ‖x_tilde‖ ^ 2)) := by gcongr
      _ = (‖PX‖ * C_inv * (2 * L_H)) * ‖x_tilde‖ ^ 2 := by ring
  have t6 : ‖PX ((Jx.inverse - D1plus) t)‖ ≤
      (‖PX‖ * C_inv * (c * K_f ^ 2)) * ‖x_tilde‖ ^ 2 := by
    calc ‖PX ((Jx.inverse - D1plus) t)‖
        ≤ ‖PX‖ * (C_inv * ‖t‖) :=
          (ContinuousLinearMap.le_opNorm _ _).trans
            (mul_le_mul_of_nonneg_left (hrem_op _) (norm_nonneg _))
      _ ≤ ‖PX‖ * (C_inv * (c * K_f ^ 2 * ‖x_tilde‖ ^ 2)) := by gcongr
      _ = (‖PX‖ * C_inv * (c * K_f ^ 2)) * ‖x_tilde‖ ^ 2 := by ring
  rw [hPX_eq]
  have hsum_le := add_le_add (add_le_add (add_le_add (add_le_add (add_le_add t1 t2) t3) t4) t5) t6
  have hcoef : ((1 / 2) * C_inv * K_A) + ((1 / 2) * C_inv * K_B) +
      (‖PX‖ * C_inv * ((1 / 2) * K_C)) + (‖PX‖ * C_inv * ((1 / 2) * K_D)) +
      (‖PX‖ * C_inv * (2 * L_H)) + (‖PX‖ * C_inv * (c * K_f ^ 2)) ≤
      (1 / 2) * C_inv * (K_A + K_B) +
        ‖PX‖ * C_inv * ((1 / 2) * (K_C + K_D) + 2 * L_H + c * K_f ^ 2) + 1 := by linarith
  calc _ ≤ _ := (norm_six_terms_le _ _ _ _ _ _).trans hsum_le
    _ = (((1 / 2) * C_inv * K_A) + ((1 / 2) * C_inv * K_B) +
          (‖PX‖ * C_inv * ((1 / 2) * K_C)) + (‖PX‖ * C_inv * ((1 / 2) * K_D)) +
          (‖PX‖ * C_inv * (2 * L_H)) + (‖PX‖ * C_inv * (c * K_f ^ 2))) * ‖x_tilde‖ ^ 2 := by ring
    _ ≤ ((1 / 2) * C_inv * (K_A + K_B) +
          ‖PX‖ * C_inv * ((1 / 2) * (K_C + K_D) + 2 * L_H + c * K_f ^ 2) + 1) *
          ‖x_tilde‖ ^ 2 := mul_le_mul_of_nonneg_right hcoef (sq_nonneg _)

/-- Null-space perturbation bound
$\|P_{\mathcal{N}}(x_+ - x^*) - \tfrac{1}{2} P_{\mathcal{N}}\tilde{x}\| \le
K_0 \gamma \|P_{\mathcal{N}}\tilde{x}\|$ (`\eqref{eq:boundPn}`). -/
private lemma singular_step_nullProj_diff_bound
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {Jf : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {Hf : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ]
      EuclideanSpace ℝ (Fin n)}
    {Jstar PN PX : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)}
    (hcompl : IsCompl (nullSpace Jstar) (rangeSpace Jstar))
    (hsum : ∀ v, PN v + PX v = v)
    {x_star x x_next : EuclideanSpace ℝ (Fin n)}
    {γ C_inv C_D L_H c K_f : ℝ}
    (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (hc0 : 0 ≤ c) (hLH : 0 ≤ L_H)
    (hx_le_one : ‖x - x_star‖ ≤ 1) (hx_le_γ : ‖x - x_star‖ ≤ γ)
    (hxN_pos : 0 < ‖PN (x - x_star)‖)
    (hx_cone_PN : ‖x - x_star‖ ≤ 2 * ‖PN (x - x_star)‖)
    (hJx_inv : (Matrix.toEuclideanCLM (𝕜 := ℝ) (Jf x)).IsInvertible)
    (hJinv_rem : ‖(Matrix.toEuclideanCLM (𝕜 := ℝ) (Jf x)).inverse -
      opD1InvExt Jstar hcompl Hf (x - x_star)‖ ≤ C_inv)
    (hJinv_PX : ∀ w, ‖(Matrix.toEuclideanCLM (𝕜 := ℝ) (Jf x)).inverse (PX w)‖ ≤
      C_inv * ‖PX w‖)
    (hJinv_D1 : ‖(Matrix.toEuclideanCLM (𝕜 := ℝ) (Jf x)).inverse
        (opD1 Hf PN PX (x - x_star) (x - x_star)) - PN (x - x_star)‖ ≤
      C_inv * ‖opD1 Hf PN PX (x - x_star) (x - x_star)‖)
    (hD1plus_norm : ‖opD1InvExt Jstar hcompl Hf (x - x_star)‖ ≤
      C_D / ‖PN (x - x_star)‖)
    (hPN_D1 : ∀ w, PN (opD1InvExt Jstar hcompl Hf (x - x_star) w) =
      opD1InvExt Jstar hcompl Hf (x - x_star) w)
    (hPX_idem : ∀ v, PX (PX v) = PX v)
    (hPN_idem : ∀ v, PN (PN v) = PN v)
    (hC1_cone : ‖opC1 Hf PN PX (x - x_star) (x - x_star)‖ ≤
      ‖PN‖ ^ 2 * ‖Hf‖ * γ * ‖x - x_star‖ ^ 2)
    (hr3_norm : ‖singularCubicRemainder f Jf Hf x_star x‖ ≤ (2 * L_H) * ‖x - x_star‖ ^ 3)
    (ht_norm : ‖inexactNewtonResidual f Jf x x_next‖ ≤ c * K_f ^ 2 * γ ^ 2 * ‖x - x_star‖ ^ 2) :
    let K_A := ‖PX‖ * ‖Hf‖ * ‖PX‖
    let K_B := ‖PX‖ * ‖Hf‖ * ‖PN‖
    let K_D := ‖PN‖ * ‖Hf‖ * ‖PN‖
    let K₀ := (‖PN‖ + 1) * (2 * C_inv * (K_A + K_B + K_D + 2 * L_H + c * K_f ^ 2) +
      2 * C_D * ‖PN‖ ^ 2 * ‖Hf‖ + C_inv * ‖PN‖ ^ 3 * ‖Hf‖ +
      8 * C_D * L_H + 4 * C_D * c * K_f ^ 2) + 1
    ‖PN (x_next - x_star) - (1 / 2 : ℝ) • PN (x - x_star)‖ ≤
      K₀ * γ * ‖PN (x - x_star)‖ := by
  dsimp only
  let x_tilde := x - x_star
  let Jx := Matrix.toEuclideanCLM (𝕜 := ℝ) (Jf x)
  let D1plus := opD1InvExt Jstar hcompl Hf x_tilde
  let t := inexactNewtonResidual f Jf x x_next
  let r3 := singularCubicRemainder f Jf Hf x_star x
  let K_A := ‖PX‖ * ‖Hf‖ * ‖PX‖
  let K_B := ‖PX‖ * ‖Hf‖ * ‖PN‖
  let K_D := ‖PN‖ * ‖Hf‖ * ‖PN‖
  have hC_inv_nonneg : 0 ≤ C_inv := (norm_nonneg _).trans hJinv_rem
  have hC_D_nonneg : 0 ≤ C_D :=
    nonneg_of_mul_nonneg_left ((norm_nonneg D1plus).trans hD1plus_norm)
      (inv_pos.mpr hxN_pos)
  have half_pos : (0 : ℝ) < 1 / 2 := by norm_num
  have hrem_op : ∀ w, ‖(Jx.inverse - D1plus) w‖ ≤ C_inv * ‖w‖ := fun w ↦
    (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right hJinv_rem (norm_nonneg _))
  have hx_sq_cone : ‖x_tilde‖ ^ 2 ≤ 2 * γ * ‖PN x_tilde‖ := by
    calc ‖x_tilde‖ ^ 2 = ‖x_tilde‖ * ‖x_tilde‖ := by ring
      _ ≤ γ * (2 * ‖PN x_tilde‖) := by gcongr
      _ = 2 * γ * ‖PN x_tilde‖ := by ring
  have hx_sq_PN2 : ‖x_tilde‖ ^ 2 ≤ 4 * ‖PN x_tilde‖ ^ 2 := by
    calc ‖x_tilde‖ ^ 2 ≤ (2 * ‖PN x_tilde‖) ^ 2 := by gcongr
      _ = 4 * ‖PN x_tilde‖ ^ 2 := by ring
  have hD1_mul_PN2 : ‖D1plus‖ * ‖x_tilde‖ ^ 2 ≤ 4 * C_D * ‖PN x_tilde‖ := by
    calc ‖D1plus‖ * ‖x_tilde‖ ^ 2
        ≤ (C_D / ‖PN x_tilde‖) * (4 * ‖PN x_tilde‖ ^ 2) := by gcongr
      _ = 4 * C_D * ‖PN x_tilde‖ := by field_simp [hxN_pos.ne']
  have hA1 : ‖opA1 Hf PN PX x_tilde x_tilde‖ ≤ K_A * ‖x_tilde‖ ^ 2 :=
    (ContinuousLinearMap.le_opNorm _ _).trans
      ((mul_le_mul_of_nonneg_right (norm_opA1_le Hf PN PX x_tilde) (norm_nonneg _)).trans_eq
        (by dsimp [K_A]; ring))
  have hB1 : ‖opB1 Hf PN PX x_tilde x_tilde‖ ≤ K_B * ‖x_tilde‖ ^ 2 :=
    (ContinuousLinearMap.le_opNorm _ _).trans
      ((mul_le_mul_of_nonneg_right (norm_opB1_le Hf PN PX x_tilde) (norm_nonneg _)).trans_eq
        (by dsimp [K_B]; ring))
  have hD1 : ‖opD1 Hf PN PX x_tilde x_tilde‖ ≤ K_D * ‖x_tilde‖ ^ 2 :=
    (ContinuousLinearMap.le_opNorm _ _).trans
      ((mul_le_mul_of_nonneg_right (norm_opD1_le Hf PN PX x_tilde) (norm_nonneg _)).trans_eq
        (by dsimp [K_D]; ring))
  have hPN_eq : PN (x_next - x_star) - (1 / 2 : ℝ) • PN x_tilde =
      (1 / 2 : ℝ) • PN (Jx.inverse (opA1 Hf PN PX x_tilde x_tilde)) +
      (1 / 2 : ℝ) • PN (Jx.inverse (opB1 Hf PN PX x_tilde x_tilde)) +
      (1 / 2 : ℝ) • PN (D1plus (opC1 Hf PN PX x_tilde x_tilde)) +
      (1 / 2 : ℝ) • PN ((Jx.inverse - D1plus) (opC1 Hf PN PX x_tilde x_tilde)) +
      (1 / 2 : ℝ) • PN (Jx.inverse (opD1 Hf PN PX x_tilde x_tilde) - PN x_tilde) -
      PN (D1plus r3) -
      PN ((Jx.inverse - D1plus) r3) +
      PN (D1plus t) +
      PN ((Jx.inverse - D1plus) t) := by
    have h0 := congrArg PN
      (@singular_step_expansion n f Jf Hf Jstar PN PX hcompl hsum x_star x x_next hJx_inv)
    rw [h0]
    dsimp only [x_tilde, Jx, D1plus, t, r3]
    simp only [PN.map_add, PN.map_sub, PN.map_smul, hPN_idem]
    abel
  have u1 : ‖(1 / 2 : ℝ) • PN (Jx.inverse (opA1 Hf PN PX x_tilde x_tilde))‖ ≤
      (‖PN‖ * C_inv * K_A) * γ * ‖PN x_tilde‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos half_pos]
    have hA_PX : opA1 Hf PN PX x_tilde x_tilde = PX (opA1 Hf PN PX x_tilde x_tilde) := by
      rw [opA1_apply, hPX_idem]
    calc (1 / 2 : ℝ) * ‖PN (Jx.inverse (opA1 Hf PN PX x_tilde x_tilde))‖
        ≤ (1 / 2 : ℝ) * (‖PN‖ * (C_inv * ‖opA1 Hf PN PX x_tilde x_tilde‖)) := by
          gcongr
          refine (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_left ?_
            (norm_nonneg _))
          rw [hA_PX]; exact hJinv_PX _
      _ ≤ (1 / 2 : ℝ) * (‖PN‖ * (C_inv * (K_A * (2 * γ * ‖PN x_tilde‖)))) := by
          gcongr; exact hA1.trans (mul_le_mul_of_nonneg_left hx_sq_cone (by positivity))
      _ = (‖PN‖ * C_inv * K_A) * γ * ‖PN x_tilde‖ := by ring
  have u2 : ‖(1 / 2 : ℝ) • PN (Jx.inverse (opB1 Hf PN PX x_tilde x_tilde))‖ ≤
      (‖PN‖ * C_inv * K_B) * γ * ‖PN x_tilde‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos half_pos]
    have hB_PX : opB1 Hf PN PX x_tilde x_tilde = PX (opB1 Hf PN PX x_tilde x_tilde) := by
      rw [opB1_apply, hPX_idem]
    calc (1 / 2 : ℝ) * ‖PN (Jx.inverse (opB1 Hf PN PX x_tilde x_tilde))‖
        ≤ (1 / 2 : ℝ) * (‖PN‖ * (C_inv * ‖opB1 Hf PN PX x_tilde x_tilde‖)) := by
          gcongr
          refine (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_left ?_
            (norm_nonneg _))
          rw [hB_PX]; exact hJinv_PX _
      _ ≤ (1 / 2 : ℝ) * (‖PN‖ * (C_inv * (K_B * (2 * γ * ‖PN x_tilde‖)))) := by
          gcongr; exact hB1.trans (mul_le_mul_of_nonneg_left hx_sq_cone (by positivity))
      _ = (‖PN‖ * C_inv * K_B) * γ * ‖PN x_tilde‖ := by ring
  have u3 : ‖(1 / 2 : ℝ) • PN (D1plus (opC1 Hf PN PX x_tilde x_tilde))‖ ≤
      (2 * C_D * ‖PN‖ ^ 2 * ‖Hf‖) * γ * ‖PN x_tilde‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos half_pos]
    dsimp only [D1plus]
    rw [hPN_D1]
    calc (1 / 2 : ℝ) * ‖opD1InvExt Jstar hcompl Hf x_tilde (opC1 Hf PN PX x_tilde x_tilde)‖
        ≤ (1 / 2 : ℝ) * (‖D1plus‖ * ‖opC1 Hf PN PX x_tilde x_tilde‖) := by
          gcongr; exact ContinuousLinearMap.le_opNorm _ _
      _ ≤ (1 / 2 : ℝ) * (‖D1plus‖ * (‖PN‖ ^ 2 * ‖Hf‖ * γ * ‖x_tilde‖ ^ 2)) := by gcongr
      _ = (1 / 2 : ℝ) * (‖PN‖ ^ 2 * ‖Hf‖ * γ) * (‖D1plus‖ * ‖x_tilde‖ ^ 2) := by ring
      _ ≤ (1 / 2 : ℝ) * (‖PN‖ ^ 2 * ‖Hf‖ * γ) * (4 * C_D * ‖PN x_tilde‖) := by gcongr
      _ = (2 * C_D * ‖PN‖ ^ 2 * ‖Hf‖) * γ * ‖PN x_tilde‖ := by ring
  have u4 : ‖(1 / 2 : ℝ) • PN ((Jx.inverse - D1plus) (opC1 Hf PN PX x_tilde x_tilde))‖ ≤
      (‖PN‖ * C_inv * ‖PN‖ ^ 2 * ‖Hf‖) * γ * ‖PN x_tilde‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos half_pos]
    calc (1 / 2 : ℝ) * ‖PN ((Jx.inverse - D1plus) (opC1 Hf PN PX x_tilde x_tilde))‖
        ≤ (1 / 2 : ℝ) * (‖PN‖ * (C_inv * ‖opC1 Hf PN PX x_tilde x_tilde‖)) := by
          gcongr
          exact (ContinuousLinearMap.le_opNorm _ _).trans
            (mul_le_mul_of_nonneg_left (hrem_op _) (norm_nonneg _))
      _ ≤ (1 / 2 : ℝ) * (‖PN‖ * (C_inv * (‖PN‖ ^ 2 * ‖Hf‖ * γ * (2 * ‖PN x_tilde‖)))) := by
          gcongr
          calc ‖opC1 Hf PN PX x_tilde x_tilde‖
              ≤ ‖PN‖ ^ 2 * ‖Hf‖ * γ * (‖x_tilde‖ * ‖x_tilde‖) := by
                convert hC1_cone using 2; ring
            _ ≤ ‖PN‖ ^ 2 * ‖Hf‖ * γ * (1 * (2 * ‖PN x_tilde‖)) := by gcongr
            _ = ‖PN‖ ^ 2 * ‖Hf‖ * γ * (2 * ‖PN x_tilde‖) := by ring
      _ = (‖PN‖ * C_inv * ‖PN‖ ^ 2 * ‖Hf‖) * γ * ‖PN x_tilde‖ := by ring
  have u5 : ‖(1 / 2 : ℝ) • PN (Jx.inverse (opD1 Hf PN PX x_tilde x_tilde) - PN x_tilde)‖ ≤
      (‖PN‖ * C_inv * K_D) * γ * ‖PN x_tilde‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos half_pos]
    calc (1 / 2 : ℝ) * ‖PN (Jx.inverse (opD1 Hf PN PX x_tilde x_tilde) - PN x_tilde)‖
        ≤ (1 / 2 : ℝ) * (‖PN‖ * (C_inv * ‖opD1 Hf PN PX x_tilde x_tilde‖)) := by
          gcongr
          exact (ContinuousLinearMap.le_opNorm _ _).trans
            (mul_le_mul_of_nonneg_left hJinv_D1 (norm_nonneg _))
      _ ≤ (1 / 2 : ℝ) * (‖PN‖ * (C_inv * (K_D * (2 * γ * ‖PN x_tilde‖)))) := by
          gcongr; exact hD1.trans (mul_le_mul_of_nonneg_left hx_sq_cone (by positivity))
      _ = (‖PN‖ * C_inv * K_D) * γ * ‖PN x_tilde‖ := by ring
  have u6 : ‖PN (D1plus r3)‖ ≤ (8 * C_D * L_H) * γ * ‖PN x_tilde‖ := by
    dsimp only [D1plus]
    rw [hPN_D1]
    calc ‖opD1InvExt Jstar hcompl Hf x_tilde r3‖ ≤ ‖D1plus‖ * ‖r3‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ ≤ ‖D1plus‖ * ((2 * L_H) * (‖x_tilde‖ * ‖x_tilde‖ ^ 2)) := by
          gcongr; convert hr3_norm using 2; ring
      _ ≤ ‖D1plus‖ * ((2 * L_H) * (γ * ‖x_tilde‖ ^ 2)) := by gcongr
      _ = (2 * L_H * γ) * (‖D1plus‖ * ‖x_tilde‖ ^ 2) := by ring
      _ ≤ (2 * L_H * γ) * (4 * C_D * ‖PN x_tilde‖) := by gcongr
      _ = (8 * C_D * L_H) * γ * ‖PN x_tilde‖ := by ring
  have u7 : ‖PN ((Jx.inverse - D1plus) r3)‖ ≤
      (2 * ‖PN‖ * C_inv * (2 * L_H)) * γ * ‖PN x_tilde‖ := by
    calc ‖PN ((Jx.inverse - D1plus) r3)‖
        ≤ ‖PN‖ * (C_inv * ‖r3‖) :=
          (ContinuousLinearMap.le_opNorm _ _).trans
            (mul_le_mul_of_nonneg_left (hrem_op _) (norm_nonneg _))
      _ ≤ ‖PN‖ * (C_inv * ((2 * L_H) * (1 * (γ * (2 * ‖PN x_tilde‖))))) := by
          gcongr
          calc ‖r3‖ ≤ (2 * L_H) * (‖x_tilde‖ * (‖x_tilde‖ * ‖x_tilde‖)) := by
                convert hr3_norm using 2; ring
            _ ≤ (2 * L_H) * (1 * (γ * (2 * ‖PN x_tilde‖))) := by gcongr
      _ = (2 * ‖PN‖ * C_inv * (2 * L_H)) * γ * ‖PN x_tilde‖ := by ring
  have hγ_sq : γ ^ 2 ≤ γ := by
    calc γ ^ 2 = γ * γ := sq γ
      _ ≤ 1 * γ := mul_le_mul_of_nonneg_right hγ1 hγ0
      _ = γ := one_mul γ
  have u8 : ‖PN (D1plus t)‖ ≤ (4 * C_D * c * K_f ^ 2) * γ * ‖PN x_tilde‖ := by
    dsimp only [D1plus]
    rw [hPN_D1]
    calc ‖opD1InvExt Jstar hcompl Hf x_tilde t‖ ≤ ‖D1plus‖ * ‖t‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ ≤ ‖D1plus‖ * (c * K_f ^ 2 * γ * ‖x_tilde‖ ^ 2) := by
          gcongr
          exact ht_norm.trans (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hγ_sq (by positivity)) (sq_nonneg _))
      _ = (c * K_f ^ 2 * γ) * (‖D1plus‖ * ‖x_tilde‖ ^ 2) := by ring
      _ ≤ (c * K_f ^ 2 * γ) * (4 * C_D * ‖PN x_tilde‖) := by gcongr
      _ = (4 * C_D * c * K_f ^ 2) * γ * ‖PN x_tilde‖ := by ring
  have u9 : ‖PN ((Jx.inverse - D1plus) t)‖ ≤
      (2 * ‖PN‖ * C_inv * (c * K_f ^ 2)) * γ * ‖PN x_tilde‖ := by
    calc ‖PN ((Jx.inverse - D1plus) t)‖
        ≤ ‖PN‖ * (C_inv * ‖t‖) :=
          (ContinuousLinearMap.le_opNorm _ _).trans
            (mul_le_mul_of_nonneg_left (hrem_op _) (norm_nonneg _))
      _ ≤ ‖PN‖ * (C_inv * (c * K_f ^ 2 * γ * (1 * (2 * ‖PN x_tilde‖)))) := by
          gcongr
          calc ‖t‖ ≤ c * K_f ^ 2 * γ * (‖x_tilde‖ * ‖x_tilde‖) := by
                have h1 := ht_norm.trans (mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_left hγ_sq (by positivity)) (sq_nonneg _))
                convert h1 using 2; ring
            _ ≤ c * K_f ^ 2 * γ * (1 * (2 * ‖PN x_tilde‖)) := by gcongr
      _ = (2 * ‖PN‖ * C_inv * (c * K_f ^ 2)) * γ * ‖PN x_tilde‖ := by ring
  rw [hPN_eq]
  have hsum_le := add_le_add (add_le_add (add_le_add (add_le_add (add_le_add
    (add_le_add (add_le_add (add_le_add u1 u2) u3) u4) u5) u6) u7) u8) u9
  have hγN_nonneg : 0 ≤ γ * ‖PN x_tilde‖ := mul_nonneg hγ0 (norm_nonneg _)
  let B : ℝ := 2 * C_inv * (K_A + K_B + K_D + 2 * L_H + c * K_f ^ 2) +
    2 * C_D * ‖PN‖ ^ 2 * ‖Hf‖ + C_inv * ‖PN‖ ^ 3 * ‖Hf‖ +
    8 * C_D * L_H + 4 * C_D * c * K_f ^ 2
  have hcoef : (‖PN‖ * C_inv * K_A) + (‖PN‖ * C_inv * K_B) +
      (2 * C_D * ‖PN‖ ^ 2 * ‖Hf‖) + (‖PN‖ * C_inv * ‖PN‖ ^ 2 * ‖Hf‖) +
      (‖PN‖ * C_inv * K_D) + (8 * C_D * L_H) + (2 * ‖PN‖ * C_inv * (2 * L_H)) +
      (4 * C_D * c * K_f ^ 2) + (2 * ‖PN‖ * C_inv * (c * K_f ^ 2)) ≤
      (‖PN‖ + 1) * B + 1 := by
    have hKA_nonneg : 0 ≤ K_A := by dsimp only [K_A]; positivity
    have hKB_nonneg : 0 ≤ K_B := by dsimp only [K_B]; positivity
    have hKD_nonneg : 0 ≤ K_D := by dsimp only [K_D]; positivity
    have h1 : (‖PN‖ * C_inv * K_A) + (‖PN‖ * C_inv * K_B) +
        (2 * C_D * ‖PN‖ ^ 2 * ‖Hf‖) + (‖PN‖ * C_inv * ‖PN‖ ^ 2 * ‖Hf‖) +
        (‖PN‖ * C_inv * K_D) + (8 * C_D * L_H) + (2 * ‖PN‖ * C_inv * (2 * L_H)) +
        (4 * C_D * c * K_f ^ 2) + (2 * ‖PN‖ * C_inv * (c * K_f ^ 2)) ≤
        ‖PN‖ * (2 * C_inv * (K_A + K_B + K_D + 2 * L_H + c * K_f ^ 2)) +
        2 * C_D * ‖PN‖ ^ 2 * ‖Hf‖ + C_inv * ‖PN‖ ^ 3 * ‖Hf‖ +
        8 * C_D * L_H + 4 * C_D * c * K_f ^ 2 := by
      have hpos_terms : 0 ≤ ‖PN‖ * C_inv * (K_A + K_B + K_D) := by positivity
      linarith [show (‖PN‖ * C_inv * K_A) + (‖PN‖ * C_inv * K_B) +
          (2 * C_D * ‖PN‖ ^ 2 * ‖Hf‖) + (‖PN‖ * C_inv * ‖PN‖ ^ 2 * ‖Hf‖) +
          (‖PN‖ * C_inv * K_D) + (8 * C_D * L_H) + (2 * ‖PN‖ * C_inv * (2 * L_H)) +
          (4 * C_D * c * K_f ^ 2) + (2 * ‖PN‖ * C_inv * (c * K_f ^ 2)) +
          ‖PN‖ * C_inv * (K_A + K_B + K_D) =
          ‖PN‖ * (2 * C_inv * (K_A + K_B + K_D + 2 * L_H + c * K_f ^ 2)) +
          2 * C_D * ‖PN‖ ^ 2 * ‖Hf‖ + C_inv * ‖PN‖ ^ 3 * ‖Hf‖ +
          8 * C_D * L_H + 4 * C_D * c * K_f ^ 2 by ring]
    have h2 : ‖PN‖ * (2 * C_inv * (K_A + K_B + K_D + 2 * L_H + c * K_f ^ 2)) +
        2 * C_D * ‖PN‖ ^ 2 * ‖Hf‖ + C_inv * ‖PN‖ ^ 3 * ‖Hf‖ +
        8 * C_D * L_H + 4 * C_D * c * K_f ^ 2 ≤ (‖PN‖ + 1) * B := by
      dsimp only [B]
      have hrest_nonneg : 0 ≤ 2 * C_D * ‖PN‖ ^ 2 * ‖Hf‖ + C_inv * ‖PN‖ ^ 3 * ‖Hf‖ +
          8 * C_D * L_H + 4 * C_D * c * K_f ^ 2 := by positivity
      have hPN_mul : 0 ≤ ‖PN‖ * (2 * C_D * ‖PN‖ ^ 2 * ‖Hf‖ + C_inv * ‖PN‖ ^ 3 * ‖Hf‖ +
          8 * C_D * L_H + 4 * C_D * c * K_f ^ 2) := mul_nonneg (norm_nonneg _) hrest_nonneg
      have h0_mul : 0 ≤ 2 * C_inv * (K_A + K_B + K_D + 2 * L_H + c * K_f ^ 2) := by positivity
      linarith [show (‖PN‖ + 1) * (2 * C_inv * (K_A + K_B + K_D + 2 * L_H + c * K_f ^ 2) +
          2 * C_D * ‖PN‖ ^ 2 * ‖Hf‖ + C_inv * ‖PN‖ ^ 3 * ‖Hf‖ +
          8 * C_D * L_H + 4 * C_D * c * K_f ^ 2) =
          ‖PN‖ * (2 * C_inv * (K_A + K_B + K_D + 2 * L_H + c * K_f ^ 2)) +
          2 * C_D * ‖PN‖ ^ 2 * ‖Hf‖ + C_inv * ‖PN‖ ^ 3 * ‖Hf‖ +
          8 * C_D * L_H + 4 * C_D * c * K_f ^ 2 +
          2 * C_inv * (K_A + K_B + K_D + 2 * L_H + c * K_f ^ 2) +
          ‖PN‖ * (2 * C_D * ‖PN‖ ^ 2 * ‖Hf‖ + C_inv * ‖PN‖ ^ 3 * ‖Hf‖ +
            8 * C_D * L_H + 4 * C_D * c * K_f ^ 2) by ring]
    linarith
  calc _ ≤ _ := (norm_nine_terms_le _ _ _ _ _ _ _ _ _).trans hsum_le
    _ = ((‖PN‖ * C_inv * K_A) + (‖PN‖ * C_inv * K_B) +
          (2 * C_D * ‖PN‖ ^ 2 * ‖Hf‖) + (‖PN‖ * C_inv * ‖PN‖ ^ 2 * ‖Hf‖) +
          (‖PN‖ * C_inv * K_D) + (8 * C_D * L_H) + (2 * ‖PN‖ * C_inv * (2 * L_H)) +
          (4 * C_D * c * K_f ^ 2) + (2 * ‖PN‖ * C_inv * (c * K_f ^ 2))) *
          (γ * ‖PN x_tilde‖) := by ring
    _ ≤ ((‖PN‖ + 1) * B + 1) * (γ * ‖PN x_tilde‖) :=
          mul_le_mul_of_nonneg_right hcoef hγN_nonneg
    _ = ((‖PN‖ + 1) * B + 1) * γ * ‖PN x_tilde‖ := by ring

/-- **One-step singular inexact Newton bounds (`\eqref{eq:showconv}`, `\eqref{eq:boundPn}`)**:
under Assumption 2 and $\|t\| \le c \|f(x)\|^2$ ($c \ge 0$), for $\rho, \gamma > 0$ sufficiently
small with $\rho \le \gamma$ and $x \in W(\rho, \gamma)$, $J_f(x)$ is invertible,
$\|P_{\mathcal{X}}(x_+ - x^*)\| \le K_1 \|x - x^*\|^2$, and
$(\tfrac{1}{2} - K_0 \gamma) \|P_{\mathcal{N}}(x - x^*)\| \le \|P_{\mathcal{N}}(x_+ - x^*)\| \le
(\tfrac{1}{2} + K_0 \gamma) \|P_{\mathcal{N}}(x - x^*)\|$. -/
theorem singular_inexact_newton_one_step
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {Jf : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {Hf : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ]
      EuclideanSpace ℝ (Fin n)}
    {x_star φ : EuclideanSpace ℝ (Fin n)}
    (hass : IsSingularRootAssumptions f Jf Hf x_star φ)
    {c : ℝ} (hc0 : 0 ≤ c) :
    let Jstar := Matrix.toEuclideanCLM (𝕜 := ℝ) (Jf x_star)
    let PN := nullProj Jstar hass.compl_ker_range
    let PX := rangeProj Jstar hass.compl_ker_range
    ∃ ρ₁ > 0, ∃ γ₁ > 0, ∃ K₁ ≥ (1 : ℝ), ∃ K₀ > 0,
      ∀ {ρ γ : ℝ} {x x_next : EuclideanSpace ℝ (Fin n)},
        0 < ρ → ρ ≤ ρ₁ → 0 < γ → γ ≤ γ₁ → ρ ≤ γ →
        x ∈ singularCone x_star PN PX ρ γ →
        ‖inexactNewtonResidual f Jf x x_next‖ ≤ c * ‖f x‖ ^ 2 →
        IsUnit (Jf x) ∧
        ‖PX (x_next - x_star)‖ ≤ K₁ * ‖x - x_star‖ ^ 2 ∧
        (1 / 2 - K₀ * γ) * ‖PN (x - x_star)‖ ≤ ‖PN (x_next - x_star)‖ ∧
        ‖PN (x_next - x_star)‖ ≤ (1 / 2 + K₀ * γ) * ‖PN (x - x_star)‖ := by
  dsimp only
  let Jstar := Matrix.toEuclideanCLM (𝕜 := ℝ) (Jf x_star)
  let hcompl := hass.compl_ker_range
  let PN := nullProj Jstar hcompl
  let PX := rangeProj Jstar hcompl
  obtain ⟨δ_f, hδ_f_pos, L_H, hL_H_pos, hf_ball, _, hJ_taylor⟩ := hass.twice_lipschitz_diff
  obtain ⟨ρ_inv, hρ_inv_pos, γ_inv, hγ_inv_pos, C_inv, hC_inv_pos, hJinv⟩ :=
    singular_jacobian_inverse_expansion hass
  obtain ⟨γ_D, hγ_D_pos, C_D, hC_D_pos, hD1_cone⟩ :=
    opD1OnNull_isInvertible_on_cone Jstar hcompl Hf hass.ker_eq_span hass.nondegenerate
  let K_A : ℝ := ‖PX‖ * ‖Hf‖ * ‖PX‖
  let K_B : ℝ := ‖PX‖ * ‖Hf‖ * ‖PN‖
  let K_C : ℝ := ‖PN‖ * ‖Hf‖ * ‖PX‖
  let K_D : ℝ := ‖PN‖ * ‖Hf‖ * ‖PN‖
  let K_f : ℝ := (‖Jstar‖ + ‖Hf‖ + 2 * L_H) * (‖PN‖ + 1)
  let K₁ : ℝ := (1 / 2) * C_inv * (K_A + K_B) +
    ‖PX‖ * C_inv * ((1 / 2) * (K_C + K_D) + 2 * L_H + c * K_f ^ 2) + 1
  have hK₁_ge_one : 1 ≤ K₁ := by
    have hnonneg : 0 ≤ (1 / 2) * C_inv * (K_A + K_B) +
        ‖PX‖ * C_inv * ((1 / 2) * (K_C + K_D) + 2 * L_H + c * K_f ^ 2) := by
      dsimp only [K_A, K_B, K_C, K_D]; positivity
    exact le_add_of_nonneg_left hnonneg
  let K₀ : ℝ := (‖PN‖ + 1) * (2 * C_inv * (K_A + K_B + K_D + 2 * L_H + c * K_f ^ 2) +
    2 * C_D * ‖PN‖ ^ 2 * ‖Hf‖ + C_inv * ‖PN‖ ^ 3 * ‖Hf‖ +
    8 * C_D * L_H + 4 * C_D * c * K_f ^ 2) + 1
  have hK₀_pos : 0 < K₀ := by dsimp only [K₀, K_A, K_B, K_D]; positivity
  let γ₁ : ℝ := min (min γ_inv γ_D) 1
  have hγ₁_pos : 0 < γ₁ := by dsimp only [γ₁]; positivity
  let ρ₁ : ℝ := min (min (min ρ_inv (δ_f / 2)) 1) γ₁
  have hρ₁_pos : 0 < ρ₁ := by dsimp only [ρ₁]; positivity
  refine ⟨ρ₁, hρ₁_pos, γ₁, hγ₁_pos, K₁, hK₁_ge_one, K₀, hK₀_pos, ?_⟩
  intro ρ γ x x_next hρ0 hρ_le hγ0 hγ_le hργ hx_cone ht_bound
  let x_tilde := x - x_star
  have hγ_le_one : γ ≤ 1 := hγ_le.trans (min_le_right _ _)
  have hρ_le_one : ρ ≤ 1 := hρ_le.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hx_le_ρ : ‖x_tilde‖ ≤ ρ := hx_cone.2.1
  have hx_le_one : ‖x_tilde‖ ≤ 1 := hx_le_ρ.trans hρ_le_one
  have hx_le_γ : ‖x_tilde‖ ≤ γ := hx_le_ρ.trans hργ
  have hx_ball : x ∈ Metric.ball x_star δ_f := by
    rw [Metric.mem_ball, dist_eq_norm]
    have hρ_lt_δf : ρ < δ_f := by
      have h1 : ρ ≤ δ_f / 2 := hρ_le.trans ((min_le_left _ _).trans
        ((min_le_left _ _).trans (min_le_right _ _)))
      linarith
    exact hx_le_ρ.trans_lt hρ_lt_δf
  have hx_cone_inv : x ∈ singularCone x_star PN PX ρ_inv γ_inv := by
    refine ⟨hx_cone.1, hx_le_ρ.trans (hρ_le.trans ((min_le_left _ _).trans
      ((min_le_left _ _).trans (min_le_left _ _)))), ?_⟩
    exact hx_cone.2.2.trans (mul_le_mul_of_nonneg_right
      (hγ_le.trans ((min_le_left _ _).trans (min_le_left _ _))) (norm_nonneg _))
  obtain ⟨hJf_unit, hJx_inv, hJinv_rem, hJinv_PX, hPX_Jinv, hJinv_D1⟩ := hJinv x hx_cone_inv
  obtain ⟨_, hD1plus_norm⟩ :=
    hD1_cone hγ0.le (hγ_le.trans ((min_le_left _ _).trans (min_le_right _ _))) hx_cone
  have hxN_pos : 0 < ‖PN x_tilde‖ :=
    norm_nullProj_pos_of_mem_singularCone (nullProj_add_rangeProj Jstar hcompl) hγ0.le hx_cone
  have hx_cone_PN : ‖x_tilde‖ ≤ 2 * ‖PN x_tilde‖ :=
    (norm_sub_le_of_mem_singularCone (nullProj_add_rangeProj Jstar hcompl) hx_cone).trans
      (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))
  have hr3_norm : ‖singularCubicRemainder f Jf Hf x_star x‖ ≤ (2 * L_H) * ‖x_tilde‖ ^ 3 :=
    norm_singularCubicRemainder_le hass hL_H_pos.le hf_ball hJ_taylor hx_ball
  have hr3_sq : ‖singularCubicRemainder f Jf Hf x_star x‖ ≤ (2 * L_H) * ‖x_tilde‖ ^ 2 := by
    calc ‖singularCubicRemainder f Jf Hf x_star x‖
        ≤ (2 * L_H) * (‖x_tilde‖ * ‖x_tilde‖ ^ 2) := by convert hr3_norm using 2; ring
      _ ≤ (2 * L_H) * (1 * ‖x_tilde‖ ^ 2) := by gcongr
      _ = (2 * L_H) * ‖x_tilde‖ ^ 2 := by ring
  have hfx_norm : ‖f x‖ ≤ K_f * γ * ‖x_tilde‖ :=
    norm_f_le_on_singularCone hass hL_H_pos.le hf_ball hJ_taylor
      hγ0.le hγ_le_one hρ_le_one hργ hx_cone hx_ball
  have ht_norm : ‖inexactNewtonResidual f Jf x x_next‖ ≤ c * K_f ^ 2 * γ ^ 2 * ‖x_tilde‖ ^ 2 := by
    calc ‖inexactNewtonResidual f Jf x x_next‖
        ≤ c * ‖f x‖ ^ 2 := ht_bound
      _ ≤ c * (K_f * γ * ‖x_tilde‖) ^ 2 := by gcongr
      _ = c * K_f ^ 2 * γ ^ 2 * ‖x_tilde‖ ^ 2 := by ring
  have ht_sq : ‖inexactNewtonResidual f Jf x x_next‖ ≤ c * K_f ^ 2 * ‖x_tilde‖ ^ 2 := by
    have hγ_sq_le : γ ^ 2 ≤ 1 := by
      calc γ ^ 2 = γ * γ := sq γ
        _ ≤ 1 * 1 := mul_self_le_mul_self hγ0.le hγ_le_one
        _ = 1 := one_mul 1
    calc ‖inexactNewtonResidual f Jf x x_next‖
        ≤ c * K_f ^ 2 * γ ^ 2 * ‖x_tilde‖ ^ 2 := ht_norm
      _ ≤ c * K_f ^ 2 * 1 * ‖x_tilde‖ ^ 2 := by gcongr
      _ = c * K_f ^ 2 * ‖x_tilde‖ ^ 2 := by ring
  have hPX_bound : ‖PX (x_next - x_star)‖ ≤ K₁ * ‖x_tilde‖ ^ 2 :=
    singular_step_rangeProj_bound hcompl (nullProj_add_rangeProj Jstar hcompl)
      hJx_inv hJinv_rem hPX_Jinv hJinv_D1
      (rangeProj_nullProj_apply Jstar hcompl)
      (fun w ↦ rangeProj_opD1InvExt_apply Jstar hcompl Hf x_tilde w)
      hr3_sq ht_sq
  have hPN_diff : ‖PN (x_next - x_star) - (1 / 2 : ℝ) • PN x_tilde‖ ≤
      K₀ * γ * ‖PN x_tilde‖ :=
    singular_step_nullProj_diff_bound hcompl (nullProj_add_rangeProj Jstar hcompl)
      hγ0.le hγ_le_one hc0 hL_H_pos.le hx_le_one hx_le_γ hxN_pos hx_cone_PN
      hJx_inv hJinv_rem hJinv_PX hJinv_D1 hD1plus_norm
      (fun w ↦ nullProj_opD1InvExt_apply Jstar hcompl Hf x_tilde w)
      (rangeProj_rangeProj_apply Jstar hcompl)
      (nullProj_nullProj_apply Jstar hcompl)
      (norm_opC1_self_le Hf hγ0.le hx_cone) hr3_norm ht_norm
  have hhalf_norm : ‖(1 / 2 : ℝ) • PN x_tilde‖ = (1 / 2 : ℝ) * ‖PN x_tilde‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  have hPN_lo : (1 / 2 - K₀ * γ) * ‖PN x_tilde‖ ≤ ‖PN (x_next - x_star)‖ := by
    have hsub : ‖(1 / 2 : ℝ) • PN x_tilde‖ ≤
        ‖PN (x_next - x_star)‖ + ‖PN (x_next - x_star) - (1 / 2 : ℝ) • PN x_tilde‖ :=
      (congrArg norm (by abel : (1 / 2 : ℝ) • PN x_tilde =
        PN (x_next - x_star) - (PN (x_next - x_star) - (1 / 2 : ℝ) • PN x_tilde))).trans_le
        (norm_sub_le _ _)
    calc (1 / 2 - K₀ * γ) * ‖PN x_tilde‖
        = (1 / 2) * ‖PN x_tilde‖ - K₀ * γ * ‖PN x_tilde‖ := by ring
      _ ≤ ‖(1 / 2 : ℝ) • PN x_tilde‖ -
            ‖PN (x_next - x_star) - (1 / 2 : ℝ) • PN x_tilde‖ := by
          rw [hhalf_norm]; exact sub_le_sub_left hPN_diff _
      _ ≤ ‖PN (x_next - x_star)‖ := sub_le_iff_le_add.mpr hsub
  have hPN_hi : ‖PN (x_next - x_star)‖ ≤ (1 / 2 + K₀ * γ) * ‖PN x_tilde‖ := by
    have hadd : ‖PN (x_next - x_star)‖ ≤
        ‖(1 / 2 : ℝ) • PN x_tilde‖ + ‖PN (x_next - x_star) - (1 / 2 : ℝ) • PN x_tilde‖ :=
      (congrArg norm (by abel : PN (x_next - x_star) =
        (1 / 2 : ℝ) • PN x_tilde + (PN (x_next - x_star) - (1 / 2 : ℝ) • PN x_tilde))).trans_le
        (norm_add_le _ _)
    calc ‖PN (x_next - x_star)‖
        ≤ ‖(1 / 2 : ℝ) • PN x_tilde‖ +
            ‖PN (x_next - x_star) - (1 / 2 : ℝ) • PN x_tilde‖ := hadd
      _ ≤ (1 / 2) * ‖PN x_tilde‖ + K₀ * γ * ‖PN x_tilde‖ := by
          rw [hhalf_norm]; exact add_le_add_right hPN_diff _
      _ = (1 / 2 + K₀ * γ) * ‖PN x_tilde‖ := by ring
  exact ⟨hJf_unit, hPX_bound, hPN_lo, hPN_hi⟩

end OneStepSingularUpdate

section SingularConvergenceInduction

variable {n : ℕ}

/-- Lower bound $(1 - \gamma) \|P_{\mathcal{N}}(x - x^*)\| \le \|x - x^*\|$ on
$W(\rho, \gamma)$. -/
private lemma norm_nullProj_le_of_mem_singularCone
    {x_star x : EuclideanSpace ℝ (Fin n)}
    {PN PX : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)}
    {ρ γ : ℝ} (hsum : ∀ v, PN v + PX v = v)
    (hx : x ∈ singularCone x_star PN PX ρ γ) :
    (1 - γ) * ‖PN (x - x_star)‖ ≤ ‖x - x_star‖ := by
  have htri : ‖PN (x - x_star)‖ ≤ ‖x - x_star‖ + ‖PX (x - x_star)‖ := by
    calc ‖PN (x - x_star)‖
        = ‖(PN (x - x_star) + PX (x - x_star)) - PX (x - x_star)‖ := by congr 1; abel
      _ ≤ ‖PN (x - x_star) + PX (x - x_star)‖ + ‖PX (x - x_star)‖ := norm_sub_le _ _
      _ = ‖x - x_star‖ + ‖PX (x - x_star)‖ := by rw [hsum]
  linarith [hx.2.2]

/-- Core Appendix B induction establishing shrinking cone parameters
$\rho_{j+1} \le \tfrac{3}{4} \rho_j$, $\gamma_{j+1} \le \tfrac{3}{4} \gamma_j$,
$x_j \in W(\rho_j, \gamma_j)$, quadratic tangential decay, and two-sided null-space bounds. -/
private lemma singular_cone_seq_induction
    {x_star : EuclideanSpace ℝ (Fin n)}
    {PN PX : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)}
    (hsum : ∀ v, PN v + PX v = v)
    {ρ₁ γ₁ K₁ K₀ : ℝ}
    (hρ₁ : 0 < ρ₁) (hγ₁ : 0 < γ₁) (hK₁ : 1 ≤ K₁) (hK₀ : 0 < K₀)
    {x : ℕ → EuclideanSpace ℝ (Fin n)} :
    let C_γ := (16 / 3 : ℝ) * K₁
    let γ₀ := min (min γ₁ (1 / 8)) (1 / (8 * K₀))
    let ρ₀ := min (min (min ρ₁ γ₀) (1 / (28 * K₁))) ((3 / 4 : ℝ) * γ₀ / C_γ)
    x 0 ∈ singularCone x_star PN PX ρ₀ γ₀ →
    (∀ (j : ℕ) {ρ γ : ℝ},
      0 < ρ → ρ ≤ ρ₀ → 0 < γ → γ ≤ γ₀ → ρ ≤ γ →
      x j ∈ singularCone x_star PN PX ρ γ →
      ‖PX (x (j + 1) - x_star)‖ ≤ K₁ * ‖x j - x_star‖ ^ 2 ∧
      (1 / 2 - K₀ * γ) * ‖PN (x j - x_star)‖ ≤ ‖PN (x (j + 1) - x_star)‖ ∧
      ‖PN (x (j + 1) - x_star)‖ ≤ (1 / 2 + K₀ * γ) * ‖PN (x j - x_star)‖) →
    ∃ γ_seq : ℕ → ℝ,
      (∀ j : ℕ, 0 < γ_seq j ∧ γ_seq j ≤ (3 / 4 : ℝ) ^ j * γ₀) ∧
      (∀ j : ℕ, 0 < ‖x j - x_star‖ ∧ ‖x j - x_star‖ ≤ (3 / 4 : ℝ) ^ j * ρ₀) ∧
      (∀ j : ℕ, x j ∈ singularCone x_star PN PX ((3 / 4 : ℝ) ^ j * ρ₀) ((3 / 4 : ℝ) ^ j * γ₀)) ∧
      (∀ j : ℕ, ‖PX (x (j + 1) - x_star)‖ ≤ K₁ * ‖x j - x_star‖ ^ 2) ∧
      (∀ j : ℕ, (1 / 2 - K₀ * γ_seq j) * ‖PN (x j - x_star)‖ ≤ ‖PN (x (j + 1) - x_star)‖ ∧
        ‖PN (x (j + 1) - x_star)‖ ≤ (1 / 2 + K₀ * γ_seq j) * ‖PN (x j - x_star)‖) := by
  dsimp only
  let C_γ : ℝ := (16 / 3) * K₁
  let γ₀ : ℝ := min (min γ₁ (1 / 8)) (1 / (8 * K₀))
  let ρ₀ : ℝ := min (min (min ρ₁ γ₀) (1 / (28 * K₁))) ((3 / 4) * γ₀ / C_γ)
  have hK₁_pos : 0 < K₁ := by linarith
  have hC_γ_pos : 0 < C_γ := by dsimp only [C_γ]; positivity
  have hγ₀_pos : 0 < γ₀ := by dsimp only [γ₀]; positivity
  have hρ₀_pos : 0 < ρ₀ := by dsimp only [ρ₀]; positivity
  intro hx0 hstep
  let ρ_seq : ℕ → ℝ := fun j ↦ ‖x j - x_star‖
  let γ_seq : ℕ → ℝ := Nat.rec γ₀ fun j γ_prev ↦
    K₁ * ρ_seq j * (1 + γ_prev) * (1 / 2 - K₀ * γ_prev)⁻¹
  have hinv : ∀ j : ℕ,
      x j ∈ singularCone x_star PN PX (ρ_seq j) (γ_seq j) ∧
      (0 < ρ_seq j ∧ ρ_seq j ≤ (3 / 4 : ℝ) ^ j * ρ₀) ∧
      (0 < γ_seq j ∧ γ_seq j ≤ (3 / 4 : ℝ) ^ j * γ₀) ∧
      ρ_seq j ≤ γ_seq j := by
    intro j
    induction j with
    | zero =>
      have hx0_le_ρ₀ : ‖x 0 - x_star‖ ≤ ρ₀ := hx0.2.1
      refine ⟨⟨hx0.1, le_rfl, hx0.2.2⟩,
        ⟨hx0.1, by simpa [ρ_seq] using hx0_le_ρ₀⟩,
        ⟨hγ₀_pos, by simp [γ_seq]⟩,
        hx0_le_ρ₀.trans ((min_le_left _ _).trans ((min_le_left _ _).trans (min_le_right _ _)))⟩
    | succ j ih =>
      obtain ⟨hxj, ⟨hρj_pos, hρj_pow⟩, ⟨hγj_pos, hγj_pow⟩, hρj_le_γj⟩ := ih
      have hpow_le_one : (3 / 4 : ℝ) ^ j ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      have hρj_le_ρ₀ : ρ_seq j ≤ ρ₀ :=
        hρj_pow.trans (mul_le_of_le_one_left hρ₀_pos.le hpow_le_one)
      have hγj_le_γ₀ : γ_seq j ≤ γ₀ :=
        hγj_pow.trans (mul_le_of_le_one_left hγ₀_pos.le hpow_le_one)
      have hK₀_γj : K₀ * γ_seq j ≤ 1 / 8 := by
        have h1 : γ_seq j ≤ 1 / (8 * K₀) := hγj_le_γ₀.trans (min_le_right _ _)
        have h2 : (8 * K₀) * γ_seq j ≤ 1 := (le_div_iff₀' (by positivity)).mp h1
        linarith
      have hγj_le_eighth : γ_seq j ≤ 1 / 8 :=
        hγj_le_γ₀.trans ((min_le_left _ _).trans (min_le_right _ _))
      have hden_lo : 3 / 8 ≤ 1 / 2 - K₀ * γ_seq j := by linarith
      have hden_pos : 0 < 1 / 2 - K₀ * γ_seq j := by linarith
      have hden_hi : 1 / 2 - K₀ * γ_seq j ≤ 1 / 2 := by nlinarith
      have hinv_le : (1 / 2 - K₀ * γ_seq j)⁻¹ ≤ 8 / 3 := by
        calc (1 / 2 - K₀ * γ_seq j)⁻¹ ≤ (3 / 8)⁻¹ := inv_anti₀ (by norm_num) hden_lo
          _ = 8 / 3 := by norm_num
      have hinv_ge_two : 2 ≤ (1 / 2 - K₀ * γ_seq j)⁻¹ := by
        calc (2 : ℝ) = (1 / 2)⁻¹ := by norm_num
          _ ≤ (1 / 2 - K₀ * γ_seq j)⁻¹ := inv_anti₀ hden_pos hden_hi
      obtain ⟨hPX_next, hPN_lo, hPN_hi⟩ :=
        hstep j hρj_pos hρj_le_ρ₀ hγj_pos hγj_le_γ₀ hρj_le_γj hxj
      have hxjN_pos : 0 < ‖PN (x j - x_star)‖ :=
        norm_nullProj_pos_of_mem_singularCone hsum hγj_pos.le hxj
      have hxj1N_pos : 0 < ‖PN (x (j + 1) - x_star)‖ :=
        lt_of_lt_of_le (mul_pos hden_pos hxjN_pos) hPN_lo
      have hρj1_pos : 0 < ρ_seq (j + 1) := by
        by_contra hnonpos
        push Not at hnonpos
        have hz : ‖x (j + 1) - x_star‖ = 0 := le_antisymm hnonpos (norm_nonneg _)
        have hPNz : ‖PN (x (j + 1) - x_star)‖ ≤ 0 := by
          calc ‖PN (x (j + 1) - x_star)‖ ≤ ‖PN‖ * ‖x (j + 1) - x_star‖ :=
                ContinuousLinearMap.le_opNorm _ _
            _ = 0 := by rw [hz, mul_zero]
        linarith
      have hγj1_pos : 0 < γ_seq (j + 1) := by
        dsimp only [γ_seq]
        positivity
      have hcone_next : ‖PX (x (j + 1) - x_star)‖ ≤
          γ_seq (j + 1) * ‖PN (x (j + 1) - x_star)‖ := by
        have hxj_sub : ‖x j - x_star‖ ≤ (1 + γ_seq j) * ‖PN (x j - x_star)‖ :=
          norm_sub_le_of_mem_singularCone hsum hxj
        have hPN_prev_le : ‖PN (x j - x_star)‖ ≤
            (1 / 2 - K₀ * γ_seq j)⁻¹ * ‖PN (x (j + 1) - x_star)‖ := by
          rw [inv_mul_eq_div, le_div_iff₀' hden_pos]
          exact hPN_lo
        calc ‖PX (x (j + 1) - x_star)‖
            ≤ K₁ * ‖x j - x_star‖ ^ 2 := hPX_next
          _ = K₁ * ρ_seq j * ‖x j - x_star‖ := by dsimp only [ρ_seq]; ring
          _ ≤ K₁ * ρ_seq j * ((1 + γ_seq j) * ‖PN (x j - x_star)‖) := by gcongr
          _ ≤ K₁ * ρ_seq j * ((1 + γ_seq j) *
                ((1 / 2 - K₀ * γ_seq j)⁻¹ * ‖PN (x (j + 1) - x_star)‖)) := by gcongr
          _ = γ_seq (j + 1) * ‖PN (x (j + 1) - x_star)‖ := by dsimp only [γ_seq]; ring
      have hρj1_step : ρ_seq (j + 1) ≤ (3 / 4 : ℝ) * ρ_seq j := by
        have hPN_j_le : ‖PN (x j - x_star)‖ ≤ (8 / 7 : ℝ) * ρ_seq j := by
          have h1 : (7 / 8 : ℝ) * ‖PN (x j - x_star)‖ ≤ ρ_seq j := by
            calc (7 / 8 : ℝ) * ‖PN (x j - x_star)‖
                ≤ (1 - γ_seq j) * ‖PN (x j - x_star)‖ := by gcongr; linarith
              _ ≤ ρ_seq j := norm_nullProj_le_of_mem_singularCone hsum hxj
          linarith
        have hK₁_ρj : K₁ * ρ_seq j ≤ 1 / 28 := by
          have h1 : ρ_seq j ≤ 1 / (28 * K₁) :=
            hρj_le_ρ₀.trans ((min_le_left _ _).trans (min_le_right _ _))
          have h2 : (28 * K₁) * ρ_seq j ≤ 1 := (le_div_iff₀' (by positivity)).mp h1
          linarith
        have htri : ρ_seq (j + 1) ≤
            ‖PN (x (j + 1) - x_star)‖ + ‖PX (x (j + 1) - x_star)‖ := by
          calc ‖x (j + 1) - x_star‖
              = ‖PN (x (j + 1) - x_star) + PX (x (j + 1) - x_star)‖ := by rw [hsum]
            _ ≤ ‖PN (x (j + 1) - x_star)‖ + ‖PX (x (j + 1) - x_star)‖ := norm_add_le _ _
        calc ρ_seq (j + 1)
            ≤ (1 / 2 + K₀ * γ_seq j) * ‖PN (x j - x_star)‖ + K₁ * ρ_seq j ^ 2 := by
              dsimp only [ρ_seq] at htri ⊢; linarith [htri, hPN_hi, hPX_next]
          _ ≤ (5 / 8 : ℝ) * ((8 / 7 : ℝ) * ρ_seq j) + (1 / 28 : ℝ) * ρ_seq j := by
              have hsq_le : K₁ * ρ_seq j ^ 2 ≤ (1 / 28 : ℝ) * ρ_seq j := by
                calc K₁ * ρ_seq j ^ 2 = (K₁ * ρ_seq j) * ρ_seq j := by ring
                  _ ≤ (1 / 28 : ℝ) * ρ_seq j := by gcongr
              have hpn_mul : (1 / 2 + K₀ * γ_seq j) * ‖PN (x j - x_star)‖ ≤
                  (5 / 8 : ℝ) * ((8 / 7 : ℝ) * ρ_seq j) := by
                have h1 : 1 / 2 + K₀ * γ_seq j ≤ 5 / 8 := by linarith
                calc (1 / 2 + K₀ * γ_seq j) * ‖PN (x j - x_star)‖
                    ≤ (5 / 8 : ℝ) * ‖PN (x j - x_star)‖ := by gcongr
                  _ ≤ (5 / 8 : ℝ) * ((8 / 7 : ℝ) * ρ_seq j) := by gcongr
              linarith
          _ = (3 / 4 : ℝ) * ρ_seq j := by ring
      have hρj1_pow : ρ_seq (j + 1) ≤ (3 / 4 : ℝ) ^ (j + 1) * ρ₀ := by
        calc ρ_seq (j + 1) ≤ (3 / 4 : ℝ) * ρ_seq j := hρj1_step
          _ ≤ (3 / 4 : ℝ) * ((3 / 4 : ℝ) ^ j * ρ₀) := by gcongr
          _ = (3 / 4 : ℝ) ^ (j + 1) * ρ₀ := by ring
      have hγj1_pow : γ_seq (j + 1) ≤ (3 / 4 : ℝ) ^ (j + 1) * γ₀ := by
        have hCρ₀ : C_γ * ρ₀ ≤ (3 / 4 : ℝ) * γ₀ :=
          (mul_le_mul_of_nonneg_left (min_le_right _ _) hC_γ_pos.le).trans_eq
            (mul_div_cancel₀ _ hC_γ_pos.ne')
        calc γ_seq (j + 1)
            = K₁ * ρ_seq j * (1 + γ_seq j) * (1 / 2 - K₀ * γ_seq j)⁻¹ := rfl
          _ ≤ K₁ * ρ_seq j * 2 * (8 / 3 : ℝ) := by gcongr; linarith
          _ = C_γ * ρ_seq j := by dsimp only [C_γ]; ring
          _ ≤ C_γ * ((3 / 4 : ℝ) ^ j * ρ₀) := by gcongr
          _ = (3 / 4 : ℝ) ^ j * (C_γ * ρ₀) := by ring
          _ ≤ (3 / 4 : ℝ) ^ j * ((3 / 4 : ℝ) * γ₀) := by gcongr
          _ = (3 / 4 : ℝ) ^ (j + 1) * γ₀ := by ring
      have hρj1_le_γj1 : ρ_seq (j + 1) ≤ γ_seq (j + 1) := by
        calc ρ_seq (j + 1) ≤ (3 / 4 : ℝ) * ρ_seq j := hρj1_step
          _ ≤ 1 * ρ_seq j * 1 * 2 := by linarith
          _ ≤ K₁ * ρ_seq j * (1 + γ_seq j) * (1 / 2 - K₀ * γ_seq j)⁻¹ := by
              gcongr; linarith
          _ = γ_seq (j + 1) := rfl
      exact ⟨⟨hρj1_pos, le_rfl, hcone_next⟩,
        ⟨hρj1_pos, hρj1_pow⟩, ⟨hγj1_pos, hγj1_pow⟩, hρj1_le_γj1⟩
  refine ⟨γ_seq,
    fun j ↦ (hinv j).2.2.1,
    fun j ↦ (hinv j).2.1,
    fun j ↦ ?_,
    fun j ↦ ?_,
    fun j ↦ ?_⟩
  · obtain ⟨hxj, ⟨_, hρj_pow⟩, ⟨_, hγj_pow⟩, _⟩ := hinv j
    exact ⟨hxj.1, hxj.2.1.trans hρj_pow,
      hxj.2.2.trans (mul_le_mul_of_nonneg_right hγj_pow (norm_nonneg _))⟩
  · obtain ⟨hxj, ⟨hρj_pos, hρj_pow⟩, ⟨hγj_pos, hγj_pow⟩, hρj_le_γj⟩ := hinv j
    have hpow_le_one : (3 / 4 : ℝ) ^ j ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    exact (hstep j hρj_pos (hρj_pow.trans (mul_le_of_le_one_left hρ₀_pos.le hpow_le_one))
      hγj_pos (hγj_pow.trans (mul_le_of_le_one_left hγ₀_pos.le hpow_le_one)) hρj_le_γj hxj).1
  · obtain ⟨hxj, ⟨hρj_pos, hρj_pow⟩, ⟨hγj_pos, hγj_pow⟩, hρj_le_γj⟩ := hinv j
    have hpow_le_one : (3 / 4 : ℝ) ^ j ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    exact (hstep j hρj_pos (hρj_pow.trans (mul_le_of_le_one_left hρ₀_pos.le hpow_le_one))
      hγj_pos (hγj_pow.trans (mul_le_of_le_one_left hγ₀_pos.le hpow_le_one)) hρj_le_γj hxj).2

/-- **General Singular Inexact Newton Convergence (`\label{thm:singular}`, Appendix B)**:
under Assumption 2 (`IsSingularRootAssumptions`), if an inexact Newton sequence $\{x_j\}$
satisfies $\|J_f(x_j)(x_{j+1} - x_j) + f(x_j)\| \le c \|f(x_j)\|^2$ whenever
$x_j \in W(\rho, \gamma)$, then for $\rho, \gamma > 0$ sufficiently small and every
$x_0 \in W(\rho, \gamma)$:
1. $J_f(x_j)$ is nonsingular and $x_j \in W(\rho, \gamma)$ for all $j \ge 0$,
2. $\|P_{\mathcal{X}}(x_{j+1} - x^*)\| \le K_1 \|x_j - x^*\|^2$ (`\eqref{eq:ConvQuadTerm}`),
3. $x_j \to x^*$ geometrically as $j \to \infty$,
4. $\lim_{j \to \infty} \frac{\|P_{\mathcal{N}}(x_{j+1} - x^*)\|}{\|P_{\mathcal{N}}(x_j - x^*)\|} =
   \frac{1}{2}$ (`\eqref{eq:limitnull}`). -/
theorem singular_inexact_newton_convergence
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {Jf : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {Hf : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ]
      EuclideanSpace ℝ (Fin n)}
    {x_star φ : EuclideanSpace ℝ (Fin n)}
    (hass : IsSingularRootAssumptions f Jf Hf x_star φ)
    (c : ℝ) :
    let Jstar := Matrix.toEuclideanCLM (𝕜 := ℝ) (Jf x_star)
    let PN := nullProj Jstar hass.compl_ker_range
    let PX := rangeProj Jstar hass.compl_ker_range
    ∃ ρ > 0, ∃ γ > 0,
      ∀ (x : ℕ → EuclideanSpace ℝ (Fin n)),
        x 0 ∈ singularCone x_star PN PX ρ γ →
        (∀ j : ℕ, x j ∈ singularCone x_star PN PX ρ γ →
          ‖inexactNewtonResidual f Jf (x j) (x (j + 1))‖ ≤ c * ‖f (x j)‖ ^ 2) →
        (∀ j : ℕ, IsUnit (Jf (x j))) ∧
        (∀ j : ℕ, x j ∈ singularCone x_star PN PX ρ γ) ∧
        (∃ K_1 > 0, ∀ j : ℕ, ‖PX (x (j + 1) - x_star)‖ ≤ K_1 * ‖x j - x_star‖ ^ 2) ∧
        Filter.Tendsto x Filter.atTop (nhds x_star) ∧
        Filter.Tendsto
          (fun j ↦ ‖PN (x (j + 1) - x_star)‖ / ‖PN (x j - x_star)‖)
          Filter.atTop (nhds (1 / 2)) := by
  dsimp only
  let Jstar := Matrix.toEuclideanCLM (𝕜 := ℝ) (Jf x_star)
  let hcompl := hass.compl_ker_range
  let PN := nullProj Jstar hcompl
  let PX := rangeProj Jstar hcompl
  let c' : ℝ := max c 0
  have hc'_nonneg : 0 ≤ c' := le_max_right _ _
  obtain ⟨ρ₁, hρ₁, γ₁, hγ₁, K₁, hK₁, K₀, hK₀, hstep⟩ :=
    singular_inexact_newton_one_step hass hc'_nonneg
  let C_γ : ℝ := (16 / 3) * K₁
  let γ₀ : ℝ := min (min γ₁ (1 / 8)) (1 / (8 * K₀))
  let ρ₀ : ℝ := min (min (min ρ₁ γ₀) (1 / (28 * K₁))) ((3 / 4) * γ₀ / C_γ)
  have hC_γ_pos : 0 < C_γ := by dsimp only [C_γ]; linarith
  have hγ₀_pos : 0 < γ₀ := by dsimp only [γ₀]; positivity
  have hρ₀_pos : 0 < ρ₀ := by dsimp only [ρ₀]; positivity
  have hγ₀_le_γ₁ : γ₀ ≤ γ₁ := (min_le_left _ _).trans (min_le_left _ _)
  have hρ₀_le_ρ₁ : ρ₀ ≤ ρ₁ := (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
  refine ⟨ρ₀, hρ₀_pos, γ₀, hγ₀_pos, fun x hx0 ht_bound ↦ ?_⟩
  have ht_bound' : ∀ j : ℕ, x j ∈ singularCone x_star PN PX ρ₀ γ₀ →
      ‖inexactNewtonResidual f Jf (x j) (x (j + 1))‖ ≤ c' * ‖f (x j)‖ ^ 2 := fun j hxj ↦
    (ht_bound j hxj).trans (mul_le_mul_of_nonneg_right (le_max_left c 0) (sq_nonneg _))
  obtain ⟨γ_seq, hγ_seq, hρ_seq, hcone_seq, hPX_seq, hPN_seq⟩ :=
    singular_cone_seq_induction (nullProj_add_rangeProj Jstar hcompl)
      hρ₁ hγ₁ hK₁ hK₀ hx0 fun j {ρ γ} hρ0 hρ_le hγ0 hγ_le hργ hxj ↦ by
        have hxj₀ : x j ∈ singularCone x_star PN PX ρ₀ γ₀ :=
          ⟨hxj.1, hxj.2.1.trans hρ_le,
            hxj.2.2.trans (mul_le_mul_of_nonneg_right hγ_le (norm_nonneg _))⟩
        obtain ⟨_, h1, h2, h3⟩ := hstep hρ0 (hρ_le.trans hρ₀_le_ρ₁)
          hγ0 (hγ_le.trans hγ₀_le_γ₁) hργ hxj (ht_bound' j hxj₀)
        exact ⟨h1, h2, h3⟩
  have hcone_in_W0 : ∀ j : ℕ, x j ∈ singularCone x_star PN PX ρ₀ γ₀ := by
    intro j
    have hpow_le : (3 / 4 : ℝ) ^ j ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    exact ⟨(hcone_seq j).1,
      (hcone_seq j).2.1.trans (mul_le_of_le_one_left hρ₀_pos.le hpow_le),
      (hcone_seq j).2.2.trans (mul_le_mul_of_nonneg_right
        (mul_le_of_le_one_left hγ₀_pos.le hpow_le) (norm_nonneg _))⟩
  have hunit_seq : ∀ j : ℕ, IsUnit (Jf (x j)) := fun j ↦
    (hstep hρ₀_pos hρ₀_le_ρ₁ hγ₀_pos hγ₀_le_γ₁
      ((min_le_left _ _).trans ((min_le_left _ _).trans (min_le_right _ _)))
      (hcone_in_W0 j) (ht_bound' j (hcone_in_W0 j))).1
  have htendsto_x : Filter.Tendsto x Filter.atTop (nhds x_star) := by
    rw [tendsto_iff_dist_tendsto_zero]
    refine squeeze_zero (g := fun j ↦ (3 / 4 : ℝ) ^ j * ρ₀)
      (fun _ ↦ dist_nonneg) (fun j ↦ ?_) ?_
    · rw [dist_eq_norm]
      exact (hρ_seq j).2
    · simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).mul_const ρ₀
  have htendsto_γ : Filter.Tendsto γ_seq Filter.atTop (nhds 0) := by
    refine squeeze_zero (g := fun j ↦ (3 / 4 : ℝ) ^ j * γ₀)
      (fun j ↦ (hγ_seq j).1.le) (fun j ↦ (hγ_seq j).2) ?_
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).mul_const γ₀
  have htendsto_ratio : Filter.Tendsto
      (fun j ↦ ‖PN (x (j + 1) - x_star)‖ / ‖PN (x j - x_star)‖)
      Filter.atTop (nhds (1 / 2)) := by
    have hlo : Filter.Tendsto (fun j ↦ 1 / 2 - K₀ * γ_seq j) Filter.atTop (nhds (1 / 2)) := by
      simpa using tendsto_const_nhds.sub (htendsto_γ.const_mul K₀)
    have hhi : Filter.Tendsto (fun j ↦ 1 / 2 + K₀ * γ_seq j) Filter.atTop (nhds (1 / 2)) := by
      simpa using tendsto_const_nhds.add (htendsto_γ.const_mul K₀)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi
      (Filter.Eventually.of_forall fun j ↦ ?_) (Filter.Eventually.of_forall fun j ↦ ?_)
    · have hxN_pos : 0 < ‖PN (x j - x_star)‖ :=
        norm_nullProj_pos_of_mem_singularCone (nullProj_add_rangeProj Jstar hcompl)
          hγ₀_pos.le (hcone_in_W0 j)
      rw [le_div_iff₀' hxN_pos, mul_comm]
      exact (hPN_seq j).1
    · have hxN_pos : 0 < ‖PN (x j - x_star)‖ :=
        norm_nullProj_pos_of_mem_singularCone (nullProj_add_rangeProj Jstar hcompl)
          hγ₀_pos.le (hcone_in_W0 j)
      rw [div_le_iff₀' hxN_pos, mul_comm]
      exact (hPN_seq j).2
  exact ⟨hunit_seq, hcone_in_W0, ⟨K₁, by linarith, hPX_seq⟩, htendsto_x, htendsto_ratio⟩

/-- **Theorem 2**: Let Assumption 2 (`IsSingularRootAssumptions`) hold
at $x^*$ with null vector $\phi$ (which automatically guarantees invertibility of $\bar{D}_1(x)$
on $\mathcal{N}$ for $P_{\mathcal{N}}\tilde{x} \ne 0$). If the `nlKrylov(k)` inexact Newton
residuals satisfy $\|t_j\| \le c \|f(x_j)\|^2$ inside $W(\rho, \gamma)$, then for $\rho > 0$ and
$\gamma > 0$ sufficiently small and every $x_0 \in W(\rho, \gamma)$, $J_f(x_j)$ is nonsingular for
all $j \ge 0$, the `nlKrylov(k)` iterates $\{x_j\}$ remain in $W(\rho, \gamma)$ and converge to
$x^*$ with quadratic tangential decay $\|P_{\mathcal{X}}(x_{j+1} - x^*)\| \le K_1 \|x_j - x^*\|^2$
(`\eqref{eq:ConvQuadTerm}`) and asymptotic null-space contraction factor
$\lim_{j \to \infty} \|P_{\mathcal{N}}(x_{j+1} - x^*)\| / \|P_{\mathcal{N}}(x_j - x^*)\| = 1/2$
(`\eqref{eq:limitnull}`). -/
theorem nlKrylov_singular_local_convergence
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {Jf : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {Hf : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ]
      EuclideanSpace ℝ (Fin n)}
    {x_star φ : EuclideanSpace ℝ (Fin n)}
    (hass : IsSingularRootAssumptions f Jf Hf x_star φ)
    (sr : InnerSubroutine n) (k : ℕ) (c : ℝ) :
    let Jstar := Matrix.toEuclideanCLM (𝕜 := ℝ) (Jf x_star)
    let PN := nullProj Jstar hass.compl_ker_range
    let PX := rangeProj Jstar hass.compl_ker_range
    ∃ ρ > 0, ∃ γ > 0,
      ∀ x₀ ∈ singularCone x_star PN PX ρ γ,
        let x : ℕ → EuclideanSpace ℝ (Fin n) := fun j ↦ (nlKrylovRun f Jf sr k x₀ j).x
        (∀ j : ℕ, x j ∈ singularCone x_star PN PX ρ γ →
          ‖inexactNewtonResidual f Jf (x j) (x (j + 1))‖ ≤ c * ‖f (x j)‖ ^ 2) →
        (∀ j : ℕ, IsUnit (Jf (x j))) ∧
        (∀ j : ℕ, x j ∈ singularCone x_star PN PX ρ γ) ∧
        (∃ K_1 > 0, ∀ j : ℕ, ‖PX (x (j + 1) - x_star)‖ ≤ K_1 * ‖x j - x_star‖ ^ 2) ∧
        Filter.Tendsto x Filter.atTop (nhds x_star) ∧
        Filter.Tendsto
          (fun j ↦ ‖PN (x (j + 1) - x_star)‖ / ‖PN (x j - x_star)‖)
          Filter.atTop (nhds (1 / 2)) := by
  dsimp only
  obtain ⟨ρ, hρ, γ, hγ, hconv⟩ := singular_inexact_newton_convergence hass c
  exact ⟨ρ, hρ, γ, hγ, fun x₀ hx₀ ht ↦ hconv _ hx₀ ht⟩

end SingularConvergenceInduction

end Papers.arxiv_2511_14713
