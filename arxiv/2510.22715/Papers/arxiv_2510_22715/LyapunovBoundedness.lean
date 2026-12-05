/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Radu Ioan Bot, Jalal Fadili, Dang-Khoa
   Nguyen, "The Iterates of Nesterov's Accelerated Algorithm Converge in The Critical Regimes",
   arXiv:2510.22715, https://arxiv.org/abs/2510.22715. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.Smoothness
public import Mathlib.Analysis.LocallyConvex.WeakSpace
public import Papers.arxiv_2510_22715.MomentumWeights

import Mathlib.Analysis.InnerProductSpace.Convex
import TauCeti.Analysis.Convex.Uniform.Basic
import TauCeti.Analysis.Normed.Module.DoubleDual
import TauCeti.Analysis.Normed.Module.WeakSpace.SeqCompact

/-!
# Lyapunov Energy Decay, Boundedness, and Weak Cluster Points

This module formalizes the optimization setting, Algorithm 1 iterates, auxiliary anchor
sequences, ergodic averaging representation, Lyapunov energy monotonicity and $O(1/k^2)$ value
rate, boundedness of iterates, velocity decay, and weak cluster-point optimality for Nesterov's
accelerated gradient method in the critical regimes on a real Hilbert space.

## Main declarations

* `Papers.arxiv_2510_22715.optVal`, `Papers.arxiv_2510_22715.optVal_eq_of_isMinOn`,
  `Papers.arxiv_2510_22715.optVal_le_of_isMinOn`,
  `Papers.arxiv_2510_22715.isMinOn_univ_iff_eq_optVal`: global infimal value $f_\star$ and its
  minimizer characterizations.
* `Papers.arxiv_2510_22715.hasLipschitzGrad_gradient_iff`: equivalence between
  `TauCeti.HasLipschitzGrad L f (∇ f)` and differentiability of `f` with $L$-Lipschitz `∇ f`.
* `Papers.arxiv_2510_22715.accelIter`, `Papers.arxiv_2510_22715.extrapIter`,
  `Papers.arxiv_2510_22715.accelIter_eq_self_init_of_one_le`: Algorithm 1 inertial gradient
  iterates $(x_k, y_k)$ and independence from $x_0$ for $k \ge 1$ when $\alpha_1 = 0$.
* `Papers.arxiv_2510_22715.anchorSeq`, `Papers.arxiv_2510_22715.shiftedAnchorSeq`,
  `Papers.arxiv_2510_22715.ergodic_eq_inv_cumWeight_smul`,
  `Papers.arxiv_2510_22715.ergodic_eq_sum_ergodicWeight`,
  `Papers.arxiv_2510_22715.accelIter_eq_ergodic_average`: auxiliary sequences $z_k$, $u_k$ and
  the ergodic convex-combination representation of iterates.
* `Papers.arxiv_2510_22715.stepEnergy`, `Papers.arxiv_2510_22715.lyapunovEnergy`,
  `Papers.arxiv_2510_22715.unscaledStepEnergy`,
  `Papers.arxiv_2510_22715.unscaledLyapunovEnergy`,
  `Papers.arxiv_2510_22715.antitoneOn_stepEnergy`,
  `Papers.arxiv_2510_22715.antitoneOn_lyapunovEnergy`,
  `Papers.arxiv_2510_22715.sub_optVal_le_lyapunovEnergy_div`,
  `Papers.arxiv_2510_22715.tendsto_apply_accelIter_optVal`: step-size-weighted energies,
  monotonicity and convergence of $W_{\lambda,k}$ and $\mathcal{E}_{\lambda,z,k}$, and the
  $O(1/k^2)$ objective rate.
* `Papers.arxiv_2510_22715.isBounded_range_accelIter`,
  `Papers.arxiv_2510_22715.norm_accelIter_sub_pred_le_div_of_two_le`,
  `Papers.arxiv_2510_22715.norm_accelIter_sub_pred_le_div_all`,
  `Papers.arxiv_2510_22715.tendsto_accelIter_sub_pred_zero`,
  `Papers.arxiv_2510_22715.isMinOn_of_weak_subseq_tendsto_accelIter`,
  `Papers.arxiv_2510_22715.exists_weak_subseq_tendsto_accelIter`: boundedness of iterates,
  velocity decay, existence of weak cluster points, and minimizer membership of weak cluster
  points.
* `Papers.arxiv_2510_22715.exists_unscaledStepEnergy_not_antitone`,
  `Papers.arxiv_2510_22715.exists_unscaledLyapunovEnergy_not_antitone_and_rate_false`,
  `Papers.arxiv_2510_22715.exists_velocity_bound_false_at_one`: explicit counterexamples
  verifying statement discrepancies in the source formulas.

## Source correspondence

Read against `arXiv:2510.22715` (`nesterovcriticalregimes20251030.tex`):

* `\eqref{eq:minP}` (Section 1.1, lines 60–65): `optVal`, `optVal_eq_of_isMinOn`,
  `optVal_le_of_isMinOn`, `isMinOn_univ_iff_eq_optVal`, `hasLipschitzGrad_gradient_iff`.
* `\label{algo:FISTA}` (Section 1.2, lines 84–99): `accelIter`, `extrapIter`, `accelIter_zero`,
  `accelIter_one`, `extrapIter_succ`, `accelIter_add_two`, `accelIter_succ_of_one_le`,
  `accelIter_eq_self_init_of_one_le`, `extrapIter_eq_self_init_of_one_le`.
* `\eqref{defi:z}`, `\eqref{defi:z:dt}`, `\eqref{defi:u}`, `\eqref{defi:x}`, and Remark 2
  (Section 2.2, lines 167–266): `anchorSeq`, `anchorSeq_one_of_eq_one`,
  `anchorSeq_eq_sub_one_smul_add`, `anchorSeq_eq_smul_sub_sub_one_smul`,
  `eq_one_sub_inv_smul_add_inv_smul_anchorSeq`, `shiftedAnchorSeq`, `shiftedAnchorSeq_of_one_le`,
  `shiftedAnchorSeq_zero_theta`, `ergodic_eq_inv_cumWeight_smul`,
  `ergodic_eq_inv_sum_extWeight_smul`, `ergodic_eq_sum_ergodicWeight`,
  `accelIter_eq_ergodic_average`.
* `\eqref{defi:W}`, `\eqref{defi:E}`, `\label{prop:E}` (Section 2.2, lines 268–297):
  `stepEnergy`, `lyapunovEnergy`, `unscaledStepEnergy`, `unscaledLyapunovEnergy`,
  `stepEnergy_succ_le`, `lyapunovEnergy_succ_add_le`, `antitoneOn_lyapunovEnergy_of_isSubquadratic`,
  `exists_tendsto_lyapunovEnergy_of_isSubquadratic`, `antitoneOn_stepEnergy`,
  `exists_tendsto_stepEnergy`, `antitoneOn_lyapunovEnergy`, `exists_tendsto_lyapunovEnergy`,
  `antitoneOn_unscaledStepEnergy`, `exists_tendsto_unscaledStepEnergy`,
  `antitoneOn_unscaledLyapunovEnergy`, `exists_tendsto_unscaledLyapunovEnergy`,
  `sub_optVal_le_lyapunovEnergy_div`, `tendsto_apply_accelIter_optVal`.
* `\label{prop:bound}`, `\eqref{bound:vel}`,
  `\label{prop:bound:clus}` (Section 2.2, lines 300–347): `norm_anchorSeq_sub_le`,
  `norm_accelIter_sub_pred_le`, `norm_shiftedAnchorSeq_sub_le`, `norm_accelIter_sub_le_of_one_le`,
  `isBounded_range_accelIter`, `norm_accelIter_sub_pred_le_div_of_two_le`,
  `norm_accelIter_sub_pred_le_div_of_eq_init`, `norm_accelIter_sub_pred_le_div_all`,
  `tendsto_accelIter_sub_pred_zero`, `isMinOn_of_tendsto_optVal_of_mapClusterPt_toWeakSpace`,
  `isMinOn_of_mapClusterPt_toWeakSpace_accelIter`, `isMinOn_of_weak_subseq_tendsto_accelIter`,
  `exists_weak_subseq_tendsto_accelIter`.

## Formalization Notes

Two discrepancies between the literal statements in `nesterovcriticalregimes20251030.tex` and the
theorems proved here are verified by explicit counterexamples:

1. **Omitted step-size factor $\lambda$ in `\eqref{defi:W}`–`\eqref{defi:E}` and
   `\label{prop:E}`:** The unscaled energies $W_k = f(x_k) - f_\star + \frac{1}{2}\|x_k -
   x_{k-1}\|^2$ and $\mathcal{E}_{z,k} = t_k^2 (f(x_k) - f_\star) + \frac{1}{2}\|z_k - z\|^2$
   written in the source omit the step size $\lambda$ on $f(x_k) - f_\star$. When $\lambda \ne 1$,
   neither sequence need be nonincreasing and $\mathcal{E}_{z,1}/t_k^2$ need not upper-bound
   $f(x_k) - f_\star$ (`exists_unscaledStepEnergy_not_antitone`,
   `exists_unscaledLyapunovEnergy_not_antitone_and_rate_false`). Including the factor $\lambda$ as
   in `stepEnergy` and `lyapunovEnergy` restores every claim of Proposition 1 for all
   $0 < \lambda \le 1 / L_{\nabla f}$, and reduces to the literal formulas at $\lambda = 1$.
2. **Initial index $k = 1$ in `\eqref{bound:vel}` of `\label{prop:bound:vel}`:** For arbitrary
   initial points $x_0 \ne x_1$, the velocity bound
   $\|x_k - x_{k-1}\| \le \sqrt{2}(2\sqrt{\mathcal{E}_{\lambda,z,1}} +
   \theta\sqrt{W_{\lambda,1}})/t_k$ can fail at $k = 1$ (`exists_velocity_bound_false_at_one`),
   because its derivation uses the $k \ge 1$ bound on $\|x_{k-1} - z\|$ which does not cover
   $x_0$ when $x_0 \ne x_1$. The bound holds verbatim for all $k \ge 2$
   (`norm_accelIter_sub_pred_le_div_of_two_le`), for all $k \ge 1$ when $x_0 = x_1$
   (`norm_accelIter_sub_pred_le_div_of_eq_init`), and for all $k \ge 1$ when $\theta\sqrt{W}$ is
   replaced by $\sqrt{W}$ (`norm_accelIter_sub_pred_le_div_all`).
-/

@[expose] public section

noncomputable section

open scoped Gradient RealInnerProductSpace

namespace Papers.arxiv_2510_22715

/-! ### Optimal value, smoothness bridge, and Algorithm 1 -/

section OptVal

variable {H : Type*}

/-- Global infimal value `optVal f = sInf (Set.range f)` of an objective `f : H → ℝ`. -/
def optVal (f : H → ℝ) : ℝ := sInf (Set.range f)

/-- Defining formula for `Papers.arxiv_2510_22715.optVal`. -/
theorem optVal_def (f : H → ℝ) : optVal f = sInf (Set.range f) := rfl

/-- At any global minimizer `z` of `f` on `Set.univ`, `optVal f = f z`. -/
theorem optVal_eq_of_isMinOn {f : H → ℝ} {z : H} (hz : IsMinOn f Set.univ z) :
    optVal f = f z := by
  rw [optVal_def]
  refine le_antisymm ?_ (le_csInf ⟨f z, Set.mem_range_self z⟩ ?_)
  · refine csInf_le ⟨f z, ?_⟩ (Set.mem_range_self z)
    rintro _ ⟨x, rfl⟩
    exact hz (Set.mem_univ x)
  · rintro _ ⟨x, rfl⟩
    exact hz (Set.mem_univ x)

/-- Any global minimizer `z` witnesses `optVal f ≤ f x` for every `x : H`. -/
theorem optVal_le_of_isMinOn {f : H → ℝ} {z : H} (hz : IsMinOn f Set.univ z) (x : H) :
    optVal f ≤ f x :=
  (optVal_eq_of_isMinOn hz).symm ▸ hz (Set.mem_univ x)

/-- When `f` admits at least one global minimizer, `x` is a global minimizer iff
`f x = optVal f`. -/
theorem isMinOn_univ_iff_eq_optVal {f : H → ℝ} (hargmin : {z : H | IsMinOn f Set.univ z}.Nonempty)
    {x : H} : IsMinOn f Set.univ x ↔ f x = optVal f := by
  obtain ⟨z, hz⟩ := hargmin
  refine ⟨fun hx ↦ (optVal_eq_of_isMinOn hx).symm, fun hx y _ ↦ ?_⟩
  rw [hx]
  exact optVal_le_of_isMinOn hz y

end OptVal

section Algorithm

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

private lemma toDual_eq_innerSL (v : H) : InnerProductSpace.toDual ℝ H v = innerSL ℝ v :=
  ContinuousLinearMap.ext fun _ ↦ rfl

/-- Equivalence between `TauCeti.HasLipschitzGrad L f (∇ f)` and global differentiability of `f`
with `0 ≤ L` and `L`-Lipschitz gradient `∇ f`. -/
theorem hasLipschitzGrad_gradient_iff {L : ℝ} {f : H → ℝ} :
    TauCeti.HasLipschitzGrad L f (∇ f) ↔
      0 ≤ L ∧ Differentiable ℝ f ∧ ∀ x y : H, ‖∇ f x - ∇ f y‖ ≤ L * ‖x - y‖ := by
  rw [TauCeti.hasLipschitzGrad_iff]
  refine ⟨fun ⟨hL, hderiv, hlip⟩ ↦ ⟨hL, fun x ↦ (hderiv x).differentiableAt, hlip⟩, ?_⟩
  rintro ⟨hL, hdiff, hlip⟩
  refine ⟨hL, fun x ↦ ?_, hlip⟩
  simpa only [toDual_eq_innerSL] using (hdiff x).hasGradientAt.hasFDerivAt

/-- Primal iterate sequence `(x_k)` generated by Algorithm 1 with extrapolation sequence `α`,
step size `lam`, and initial points `x₀, x₁ : H`. -/
def accelIter (f : H → ℝ) (α : ℕ → ℝ) (lam : ℝ) (x₀ x₁ : H) : ℕ → H
  | 0 => x₀
  | 1 => x₁
  | m + 2 =>
    let xPrev := accelIter f α lam x₀ x₁ m
    let xCurr := accelIter f α lam x₀ x₁ (m + 1)
    let yCurr := xCurr + α (m + 1) • (xCurr - xPrev)
    yCurr - lam • ∇ f yCurr

/-- Initial iterate `accelIter f α lam x₀ x₁ 0 = x₀`. -/
@[simp, grind =] theorem accelIter_zero (f : H → ℝ) (α : ℕ → ℝ) (lam : ℝ) (x₀ x₁ : H) :
    accelIter f α lam x₀ x₁ 0 = x₀ := rfl

/-- First iterate `accelIter f α lam x₀ x₁ 1 = x₁`. -/
@[simp, grind =] theorem accelIter_one (f : H → ℝ) (α : ℕ → ℝ) (lam : ℝ) (x₀ x₁ : H) :
    accelIter f α lam x₀ x₁ 1 = x₁ := rfl

/-- Recursive characterization of `Papers.arxiv_2510_22715.accelIter`. -/
theorem accelIter_def (f : H → ℝ) (α : ℕ → ℝ) (lam : ℝ) (x₀ x₁ : H) (k : ℕ) :
    accelIter f α lam x₀ x₁ k =
      match k with
      | 0 => x₀
      | 1 => x₁
      | m + 2 =>
        let xPrev := accelIter f α lam x₀ x₁ m
        let xCurr := accelIter f α lam x₀ x₁ (m + 1)
        let yCurr := xCurr + α (m + 1) • (xCurr - xPrev)
        yCurr - lam • ∇ f yCurr := by
  cases k with
  | zero => rfl
  | succ m => cases m <;> rfl

/-- Extrapolated point `y_k = x_k + α k • (x_k - x (k - 1))` associated with `accelIter`. -/
def extrapIter (f : H → ℝ) (α : ℕ → ℝ) (lam : ℝ) (x₀ x₁ : H) (k : ℕ) : H :=
  accelIter f α lam x₀ x₁ k +
    α k • (accelIter f α lam x₀ x₁ k - accelIter f α lam x₀ x₁ (k - 1))

/-- Defining formula for `Papers.arxiv_2510_22715.extrapIter`. -/
theorem extrapIter_def (f : H → ℝ) (α : ℕ → ℝ) (lam : ℝ) (x₀ x₁ : H) (k : ℕ) :
    extrapIter f α lam x₀ x₁ k =
      accelIter f α lam x₀ x₁ k +
        α k • (accelIter f α lam x₀ x₁ k - accelIter f α lam x₀ x₁ (k - 1)) := rfl

/-- Successor formula for `extrapIter` at index `m + 1`. -/
theorem extrapIter_succ (f : H → ℝ) (α : ℕ → ℝ) (lam : ℝ) (x₀ x₁ : H) (m : ℕ) :
    extrapIter f α lam x₀ x₁ (m + 1) =
      accelIter f α lam x₀ x₁ (m + 1) +
        α (m + 1) • (accelIter f α lam x₀ x₁ (m + 1) - accelIter f α lam x₀ x₁ m) := rfl

/-- Gradient step
`accelIter ... (m + 2) = extrapIter ... (m + 1) - lam • ∇ f (extrapIter ... (m + 1))`. -/
@[simp] theorem accelIter_add_two (f : H → ℝ) (α : ℕ → ℝ) (lam : ℝ) (x₀ x₁ : H) (m : ℕ) :
    accelIter f α lam x₀ x₁ (m + 2) =
      extrapIter f α lam x₀ x₁ (m + 1) - lam • ∇ f (extrapIter f α lam x₀ x₁ (m + 1)) := rfl

/-- Gradient step `accelIter ... (k + 1) = extrapIter ... k - lam • ∇ f (extrapIter ... k)` for
every `k ≥ 1`. -/
theorem accelIter_succ_of_one_le {f : H → ℝ} {α : ℕ → ℝ} {lam : ℝ} {x₀ x₁ : H} {k : ℕ}
    (hk : 1 ≤ k) :
    accelIter f α lam x₀ x₁ (k + 1) =
      extrapIter f α lam x₀ x₁ k - lam • ∇ f (extrapIter f α lam x₀ x₁ k) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  exact accelIter_add_two f α lam x₀ x₁ m

/-- When `α 1 = 0`, the iterates `accelIter f α lam x₀ x₁ k` for `k ≥ 1` are independent of `x₀`
and coincide with those initialized at `(x₁, x₁)`. -/
theorem accelIter_eq_self_init_of_one_le {f : H → ℝ} {α : ℕ → ℝ} (hα1 : α 1 = 0) {lam : ℝ}
    {x₀ x₁ : H} {k : ℕ} (hk : 1 ≤ k) :
    accelIter f α lam x₀ x₁ k = accelIter f α lam x₁ x₁ k := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    rcases eq_or_lt_of_le hk with rfl | hk1
    · rfl
    · obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩
      cases m with
      | zero =>
        simp only [Nat.zero_add, accelIter_add_two, extrapIter_succ, accelIter_one, hα1,
          zero_smul, add_zero]
      | succ n =>
        have ih1 := ih (n + 1) (by omega) (by omega)
        have ih2 := ih (n + 2) (by omega) (by omega)
        rw [accelIter_add_two, accelIter_add_two, extrapIter_succ, extrapIter_succ, ih1, ih2]

/-- When `α 1 = 0`, the extrapolated points `extrapIter f α lam x₀ x₁ k` for `k ≥ 1` are
independent of `x₀` and coincide with those initialized at `(x₁, x₁)`. -/
theorem extrapIter_eq_self_init_of_one_le {f : H → ℝ} {α : ℕ → ℝ} (hα1 : α 1 = 0) {lam : ℝ}
    {x₀ x₁ : H} {k : ℕ} (hk : 1 ≤ k) :
    extrapIter f α lam x₀ x₁ k = extrapIter f α lam x₁ x₁ k := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  cases m with
  | zero =>
    simp only [Nat.zero_add, extrapIter_succ, accelIter_one, hα1, zero_smul, add_zero]
  | succ n =>
    rw [extrapIter_succ, extrapIter_succ,
      accelIter_eq_self_init_of_one_le hα1 (by omega : 1 ≤ n + 2),
      accelIter_eq_self_init_of_one_le hα1 (by omega : 1 ≤ n + 1)]

end Algorithm

/-! ### Auxiliary sequences and ergodic representation -/

section Ergodic

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Auxiliary anchor sequence `z_k = t_k • (x_k - x_{k-1}) + x_{k-1}`. -/
def anchorSeq (t : ℕ → ℝ) (x : ℕ → E) (k : ℕ) : E :=
  t k • (x k - x (k - 1)) + x (k - 1)

/-- Defining formula for `Papers.arxiv_2510_22715.anchorSeq`. -/
theorem anchorSeq_def (t : ℕ → ℝ) (x : ℕ → E) (k : ℕ) :
    anchorSeq t x k = t k • (x k - x (k - 1)) + x (k - 1) := rfl

/-- When `t 1 = 1`, `anchorSeq t x 1 = x 1`. -/
theorem anchorSeq_one_of_eq_one {t : ℕ → ℝ} (ht1 : t 1 = 1) (x : ℕ → E) :
    anchorSeq t x 1 = x 1 := by
  rw [anchorSeq_def, ht1, one_smul, Nat.sub_self, sub_add_cancel]

/-- Alternative difference form `anchorSeq t x k = (t k - 1) • (x k - x (k - 1)) + x k`. -/
theorem anchorSeq_eq_sub_one_smul_add (t : ℕ → ℝ) (x : ℕ → E) (k : ℕ) :
    anchorSeq t x k = (t k - 1) • (x k - x (k - 1)) + x k := by
  rw [anchorSeq_def]
  module

/-- Alternative linear combination form `anchorSeq t x k = t k • x k - (t k - 1) • x (k - 1)`. -/
theorem anchorSeq_eq_smul_sub_sub_one_smul (t : ℕ → ℝ) (x : ℕ → E) (k : ℕ) :
    anchorSeq t x k = t k • x k - (t k - 1) • x (k - 1) := by
  rw [anchorSeq_def]
  module

/-- Convex-combination rearrangement `x k = (1 - (t k)⁻¹) • x (k - 1) + (t k)⁻¹ • anchorSeq t x k`
whenever `t k ≠ 0`. -/
theorem eq_one_sub_inv_smul_add_inv_smul_anchorSeq {t : ℕ → ℝ} {k : ℕ} (htk : t k ≠ 0)
    (x : ℕ → E) :
    x k = (1 - (t k)⁻¹) • x (k - 1) + (t k)⁻¹ • anchorSeq t x k := by
  rw [anchorSeq_def, smul_add, smul_smul, inv_mul_cancel₀ htk, one_smul, sub_smul, one_smul]
  abel

/-- Shifted auxiliary sequence `u_0 = x_0` and `u_k = z_k + θ • (x_k - x_{k-1})` for `k ≥ 1`. -/
def shiftedAnchorSeq (θ : ℝ) (t : ℕ → ℝ) (x : ℕ → E) : ℕ → E
  | 0 => x 0
  | k + 1 => anchorSeq t x (k + 1) + θ • (x (k + 1) - x k)

/-- Initial shifted anchor `shiftedAnchorSeq θ t x 0 = x 0`. -/
@[simp, grind =] theorem shiftedAnchorSeq_zero (θ : ℝ) (t : ℕ → ℝ) (x : ℕ → E) :
    shiftedAnchorSeq θ t x 0 = x 0 := rfl

/-- Successor formula `shiftedAnchorSeq θ t x (k + 1) = z_{k+1} + θ • (x_{k+1} - x_k)`. -/
@[simp, grind =] theorem shiftedAnchorSeq_succ (θ : ℝ) (t : ℕ → ℝ) (x : ℕ → E) (k : ℕ) :
    shiftedAnchorSeq θ t x (k + 1) = anchorSeq t x (k + 1) + θ • (x (k + 1) - x k) := rfl

/-- Recursive characterization of `Papers.arxiv_2510_22715.shiftedAnchorSeq`. -/
theorem shiftedAnchorSeq_def (θ : ℝ) (t : ℕ → ℝ) (x : ℕ → E) (k : ℕ) :
    shiftedAnchorSeq θ t x k =
      Nat.casesOn k (x 0) (fun m ↦ anchorSeq t x (m + 1) + θ • (x (m + 1) - x m)) := by
  cases k <;> rfl

/-- Positive-index formula `shiftedAnchorSeq θ t x k = anchorSeq t x k + θ • (x k - x (k - 1))`
for `k ≥ 1`. -/
theorem shiftedAnchorSeq_of_one_le (θ : ℝ) (t : ℕ → ℝ) (x : ℕ → E) {k : ℕ} (hk : 1 ≤ k) :
    shiftedAnchorSeq θ t x k = anchorSeq t x k + θ • (x k - x (k - 1)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  rfl

/-- In the classical Nesterov case `θ = 0`, `shiftedAnchorSeq 0 t x k = anchorSeq t x k` for every
`k ≥ 1`. -/
theorem shiftedAnchorSeq_zero_theta (t : ℕ → ℝ) (x : ℕ → E) {k : ℕ} (hk : 1 ≤ k) :
    shiftedAnchorSeq 0 t x k = anchorSeq t x k := by
  rw [shiftedAnchorSeq_of_one_le 0 t x hk, zero_smul, add_zero]

private lemma cumWeight_smul_sub {θ : ℝ} {t : ℕ → ℝ} (ht : IsCriticalWeightSeq θ t)
    (x : ℕ → E) {m : ℕ} (hm : 1 ≤ m) :
    t (m + 1) • shiftedAnchorSeq θ t x (m + 1) =
      cumWeight θ t (m + 1) • x (m + 1) - cumWeight θ t m • x m := by
  rw [shiftedAnchorSeq_succ, anchorSeq_eq_smul_sub_sub_one_smul, Nat.add_sub_cancel,
    cumWeight_def, cumWeight_def]
  have hsq := ht.sq_sub_sq hm
  have hcoef : t (m + 1) * (t (m + 1) - 1 + θ) = t m ^ 2 + θ * t m := by linarith
  calc
    t (m + 1) • (t (m + 1) • x (m + 1) - (t (m + 1) - 1) • x m + θ • (x (m + 1) - x m))
        = (t (m + 1) ^ 2 + θ * t (m + 1)) • x (m + 1) -
            (t (m + 1) * (t (m + 1) - 1 + θ)) • x m := by
          simp only [smul_add, smul_sub, smul_smul, ← sq]
          module
    _ = (t (m + 1) ^ 2 + θ * t (m + 1)) • x (m + 1) - (t m ^ 2 + θ * t m) • x m := by
          rw [hcoef]

private lemma cumWeight_smul_eq_sum {θ : ℝ} {t : ℕ → ℝ} (ht : IsCriticalWeightSeq θ t)
    (x : ℕ → E) {k : ℕ} (hk : 1 ≤ k) :
    cumWeight θ t k • x k = θ • x 0 + ∑ i ∈ Finset.Icc 1 k, t i • shiftedAnchorSeq θ t x i := by
  induction k with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero =>
      rw [ht.cumWeight_one, Finset.Icc_self, Finset.sum_singleton, ht.one_eq, one_smul,
        shiftedAnchorSeq_succ, anchorSeq_one_of_eq_one ht.one_eq]
      module
    | succ n =>
      have hm1 : 1 ≤ n + 1 := Nat.succ_le_succ (Nat.zero_le n)
      rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ n + 2), ← add_assoc, ← ih hm1,
        cumWeight_smul_sub ht x hm1, add_sub_cancel]

/-- Ergodic representation of any sequence `x : ℕ → E` via cumulative weights:
`x k = (cumWeight θ t k)⁻¹ • (θ • x 0 + ∑ i ∈ Finset.Icc 1 k, t i • shiftedAnchorSeq θ t x i)`
for every `k ≥ 1`. -/
theorem ergodic_eq_inv_cumWeight_smul {θ : ℝ} {t : ℕ → ℝ} (ht : IsCriticalWeightSeq θ t)
    (x : ℕ → E) {k : ℕ} (hk : 1 ≤ k) :
    x k = (cumWeight θ t k)⁻¹ •
      (θ • x 0 + ∑ i ∈ Finset.Icc 1 k, t i • shiftedAnchorSeq θ t x i) := by
  rw [← cumWeight_smul_eq_sum ht x hk, inv_smul_smul₀ (ht.cumWeight_pos hk).ne']

omit [Module ℝ E] in
private lemma sum_range_succ_eq_add_sum_Icc (g : ℕ → E) {k : ℕ} (hk : 1 ≤ k) :
    ∑ i ∈ Finset.range (k + 1), g i = g 0 + ∑ i ∈ Finset.Icc 1 k, g i := by
  induction k with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero => simp [Finset.sum_range_succ]
    | succ n =>
      have hm1 : 1 ≤ n + 1 := Nat.succ_le_succ (Nat.zero_le n)
      rw [Finset.sum_range_succ, ih hm1, Finset.sum_Icc_succ_top (by omega : 1 ≤ n + 2), add_assoc]

/-- Zero-indexed ergodic average representation of any sequence `x : ℕ → E` via extended weights
`extWeight θ t` for every `k ≥ 1`. -/
theorem ergodic_eq_inv_sum_extWeight_smul {θ : ℝ} {t : ℕ → ℝ} (ht : IsCriticalWeightSeq θ t)
    (x : ℕ → E) {k : ℕ} (hk : 1 ≤ k) :
    x k = (∑ i ∈ Finset.range (k + 1), extWeight θ t i)⁻¹ •
      ∑ i ∈ Finset.range (k + 1), extWeight θ t i • shiftedAnchorSeq θ t x i := by
  rw [← ht.cumWeight_eq_sum_extWeight hk,
    sum_range_succ_eq_add_sum_Icc (fun i ↦ extWeight θ t i • shiftedAnchorSeq θ t x i) hk,
    extWeight_zero, shiftedAnchorSeq_zero]
  have hsum : ∑ i ∈ Finset.Icc 1 k, extWeight θ t i • shiftedAnchorSeq θ t x i =
      ∑ i ∈ Finset.Icc 1 k, t i • shiftedAnchorSeq θ t x i := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [Finset.mem_Icc] at hi
    rw [extWeight_of_one_le hi.1]
  rw [hsum]
  exact ergodic_eq_inv_cumWeight_smul ht x hk

/-- Convex-combination form of the ergodic representation (`Remark 2(ii)`):
`x k = ∑ i ∈ Finset.range (k + 1), ergodicWeight θ t k i • shiftedAnchorSeq θ t x i` for `k ≥ 1`. -/
theorem ergodic_eq_sum_ergodicWeight {θ : ℝ} {t : ℕ → ℝ} (ht : IsCriticalWeightSeq θ t)
    (x : ℕ → E) {k : ℕ} (hk : 1 ≤ k) :
    x k = ∑ i ∈ Finset.range (k + 1), ergodicWeight θ t k i • shiftedAnchorSeq θ t x i := by
  calc
    x k = (cumWeight θ t k)⁻¹ •
          ∑ i ∈ Finset.range (k + 1), extWeight θ t i • shiftedAnchorSeq θ t x i := by
          rw [ht.cumWeight_eq_sum_extWeight hk]
          exact ergodic_eq_inv_sum_extWeight_smul ht x hk
    _ = ∑ i ∈ Finset.range (k + 1),
          ((cumWeight θ t k)⁻¹ * extWeight θ t i) • shiftedAnchorSeq θ t x i := by
          rw [Finset.smul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [smul_smul]
    _ = ∑ i ∈ Finset.range (k + 1), ergodicWeight θ t k i • shiftedAnchorSeq θ t x i := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [ergodicWeight_def, div_eq_inv_mul, mul_comm]

end Ergodic

section AlgoErgodic

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Ergodic representation for the iterates of Algorithm 1 in the critical regimes (`k ≥ 1`). -/
theorem accelIter_eq_ergodic_average {f : H → ℝ} {θ : ℝ} {t : ℕ → ℝ}
    (ht : IsCriticalWeightSeq θ t) (lam : ℝ) (x₀ x₁ : H) {k : ℕ} (hk : 1 ≤ k) :
    accelIter f (momentumParam t) lam x₀ x₁ k =
      (cumWeight θ t k)⁻¹ • (θ • accelIter f (momentumParam t) lam x₀ x₁ 0 +
        ∑ i ∈ Finset.Icc 1 k,
          t i • shiftedAnchorSeq θ t (accelIter f (momentumParam t) lam x₀ x₁) i) ∧
      accelIter f (momentumParam t) lam x₀ x₁ k =
        (∑ i ∈ Finset.range (k + 1), extWeight θ t i)⁻¹ •
          ∑ i ∈ Finset.range (k + 1),
            extWeight θ t i •
              shiftedAnchorSeq θ t (accelIter f (momentumParam t) lam x₀ x₁) i :=
  ⟨ergodic_eq_inv_cumWeight_smul ht _ hk, ergodic_eq_inv_sum_extWeight_smul ht _ hk⟩

end AlgoErgodic

/-! ### Step energy, Lyapunov energy, monotonicity, and O(1/k²) rate -/

section EnergyDefs

variable {H : Type*} [NormedAddCommGroup H]

/-- Step-size-weighted mechanical energy
`W_{λ,k} = lam * (f (x k) - optVal f) + (1 / 2) * ‖x k - x (k - 1)‖ ^ 2`. -/
def stepEnergy (f : H → ℝ) (lam : ℝ) (x : ℕ → H) (k : ℕ) : ℝ :=
  lam * (f (x k) - optVal f) + (1 / 2) * ‖x k - x (k - 1)‖ ^ 2

/-- Defining formula for `Papers.arxiv_2510_22715.stepEnergy`. -/
theorem stepEnergy_def (f : H → ℝ) (lam : ℝ) (x : ℕ → H) (k : ℕ) :
    stepEnergy f lam x k = lam * (f (x k) - optVal f) + (1 / 2) * ‖x k - x (k - 1)‖ ^ 2 := rfl

/-- Literal unscaled mechanical energy `f (x k) - optVal f + (1 / 2) * ‖x k - x (k - 1)‖ ^ 2`. -/
def unscaledStepEnergy (f : H → ℝ) (x : ℕ → H) (k : ℕ) : ℝ :=
  f (x k) - optVal f + (1 / 2) * ‖x k - x (k - 1)‖ ^ 2

/-- Defining formula for `Papers.arxiv_2510_22715.unscaledStepEnergy`. -/
theorem unscaledStepEnergy_def (f : H → ℝ) (x : ℕ → H) (k : ℕ) :
    unscaledStepEnergy f x k = f (x k) - optVal f + (1 / 2) * ‖x k - x (k - 1)‖ ^ 2 := rfl

/-- At unit step size `lam = 1`, `stepEnergy` reduces to `unscaledStepEnergy`. -/
@[simp] theorem stepEnergy_one (f : H → ℝ) (x : ℕ → H) (k : ℕ) :
    stepEnergy f 1 x k = unscaledStepEnergy f x k := by
  rw [stepEnergy_def, unscaledStepEnergy_def, one_mul]

/-- Nonnegativity of `stepEnergy` when `f` attains its infimum and `0 ≤ lam`. -/
theorem stepEnergy_nonneg {f : H → ℝ} {lam : ℝ} (hlam : 0 ≤ lam) {z : H}
    (hz : IsMinOn f Set.univ z) (x : ℕ → H) (k : ℕ) : 0 ≤ stepEnergy f lam x k := by
  rw [stepEnergy_def]
  have hsub : 0 ≤ f (x k) - optVal f := sub_nonneg.2 (optVal_le_of_isMinOn hz (x k))
  positivity

variable [Module ℝ H]

/-- Step-size-weighted Lyapunov energy
`E_{λ,z,k} = lam * t k ^ 2 * (f (x k) - optVal f) + (1 / 2) * ‖anchorSeq t x k - z‖ ^ 2`. -/
def lyapunovEnergy (f : H → ℝ) (lam : ℝ) (t : ℕ → ℝ) (x : ℕ → H) (z : H) (k : ℕ) : ℝ :=
  lam * t k ^ 2 * (f (x k) - optVal f) + (1 / 2) * ‖anchorSeq t x k - z‖ ^ 2

/-- Defining formula for `Papers.arxiv_2510_22715.lyapunovEnergy`. -/
theorem lyapunovEnergy_def (f : H → ℝ) (lam : ℝ) (t : ℕ → ℝ) (x : ℕ → H) (z : H) (k : ℕ) :
    lyapunovEnergy f lam t x z k =
      lam * t k ^ 2 * (f (x k) - optVal f) + (1 / 2) * ‖anchorSeq t x k - z‖ ^ 2 := rfl

/-- Literal unscaled Lyapunov energy
`t k ^ 2 * (f (x k) - optVal f) + (1 / 2) * ‖anchorSeq t x k - z‖ ^ 2`. -/
def unscaledLyapunovEnergy (f : H → ℝ) (t : ℕ → ℝ) (x : ℕ → H) (z : H) (k : ℕ) : ℝ :=
  t k ^ 2 * (f (x k) - optVal f) + (1 / 2) * ‖anchorSeq t x k - z‖ ^ 2

/-- Defining formula for `Papers.arxiv_2510_22715.unscaledLyapunovEnergy`. -/
theorem unscaledLyapunovEnergy_def (f : H → ℝ) (t : ℕ → ℝ) (x : ℕ → H) (z : H) (k : ℕ) :
    unscaledLyapunovEnergy f t x z k =
      t k ^ 2 * (f (x k) - optVal f) + (1 / 2) * ‖anchorSeq t x k - z‖ ^ 2 := rfl

/-- At unit step size `lam = 1`, `lyapunovEnergy` reduces to `unscaledLyapunovEnergy`. -/
@[simp] theorem lyapunovEnergy_one (f : H → ℝ) (t : ℕ → ℝ) (x : ℕ → H) (z : H) (k : ℕ) :
    lyapunovEnergy f 1 t x z k = unscaledLyapunovEnergy f t x z k := by
  rw [lyapunovEnergy_def, unscaledLyapunovEnergy_def, one_mul]

/-- Nonnegativity of `lyapunovEnergy` when `z` is a global minimizer and `0 ≤ lam`. -/
theorem lyapunovEnergy_nonneg {f : H → ℝ} {lam : ℝ} (hlam : 0 ≤ lam) {z : H}
    (hz : IsMinOn f Set.univ z) (t : ℕ → ℝ) (x : ℕ → H) (k : ℕ) :
    0 ≤ lyapunovEnergy f lam t x z k := by
  rw [lyapunovEnergy_def]
  have hsub : 0 ≤ f (x k) - optVal f := sub_nonneg.2 (optVal_le_of_isMinOn hz (x k))
  positivity

end EnergyDefs

section EnergyDecay

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

private lemma gradStep_three_point_le {L lam : ℝ} {f : H → ℝ}
    (hf_conv : ConvexOn ℝ Set.univ f) (hf_smooth : TauCeti.HasLipschitzGrad L f (∇ f))
    (hL : 0 < L) (hlam₀ : 0 < lam) (hlam₁ : lam ≤ 1 / L) (y z : H) :
    2 * lam * (f (y - lam • ∇ f y) - f z) ≤ ‖y - z‖ ^ 2 - ‖(y - lam • ∇ f y) - z‖ ^ 2 := by
  set xPlus := y - lam • ∇ f y
  have hsm := hf_smooth.apply_le_add_inner_add_div_norm_sq y xPlus
  have hcv := hf_conv.add_inner_le_of_hasFDerivAt (hf_smooth.hasFDerivAt y) z
  have hdiff_y : xPlus - y = -lam • ∇ f y := by
    simp only [xPlus, sub_sub_cancel_left, neg_smul]
  have hinner_step : ⟪∇ f y, xPlus - y⟫ = -lam * ‖∇ f y‖ ^ 2 := by
    rw [hdiff_y, inner_smul_right, real_inner_self_eq_norm_sq]
  have hnorm_step : ‖xPlus - y‖ ^ 2 = lam ^ 2 * ‖∇ f y‖ ^ 2 := by
    rw [hdiff_y, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_nonneg hlam₀.le, mul_pow]
  have hinner_conv : ⟪∇ f y, z - y⟫ = -⟪∇ f y, y - z⟫ := by
    rw [← inner_neg_right, neg_sub]
  rw [hinner_step, hnorm_step] at hsm
  rw [hinner_conv] at hcv
  have hexp : ‖xPlus - z‖ ^ 2 =
      ‖y - z‖ ^ 2 - 2 * lam * ⟪∇ f y, y - z⟫ + lam ^ 2 * ‖∇ f y‖ ^ 2 := by
    have hsplit : xPlus - z = (y - z) - lam • ∇ f y := by
      simp only [xPlus]
      abel
    rw [hsplit, norm_sub_sq_real, inner_smul_right, real_inner_comm (y - z) (∇ f y),
      norm_smul, Real.norm_of_nonneg hlam₀.le, mul_pow]
    ring
  have hsub : f xPlus - f z ≤
      ⟪∇ f y, y - z⟫ - lam * ‖∇ f y‖ ^ 2 + L / 2 * (lam ^ 2 * ‖∇ f y‖ ^ 2) := by
    linarith [hsm, hcv]
  have hmul : 2 * lam * (f xPlus - f z) ≤
      2 * lam * ⟪∇ f y, y - z⟫ - (2 * lam ^ 2 - L * lam ^ 3) * ‖∇ f y‖ ^ 2 := by
    have h1 := mul_le_mul_of_nonneg_left hsub (by positivity : (0 : ℝ) ≤ 2 * lam)
    linarith [h1]
  have hLlam : L * lam ≤ 1 := by
    have h := (le_div_iff₀ hL).1 hlam₁
    linarith
  have hslack : 0 ≤ lam ^ 2 * (1 - L * lam) * ‖∇ f y‖ ^ 2 := by
    have h1 : 0 ≤ 1 - L * lam := sub_nonneg.2 hLlam
    positivity
  linarith [hmul, hexp, hslack]

private lemma antitoneOn_Ici_of_succ_le {φ : ℕ → ℝ} (hstep : ∀ k : ℕ, 1 ≤ k → φ (k + 1) ≤ φ k) :
    AntitoneOn φ (Set.Ici 1) := by
  intro m hm n _ hmn
  rw [Set.mem_Ici] at hm
  induction n with
  | zero => omega
  | succ k ih =>
    rcases eq_or_lt_of_le hmn with rfl | hmk
    · rfl
    · have hk : 1 ≤ k := by omega
      exact (hstep k hk).trans (ih hk (Nat.le_of_lt_succ hmk))

private lemma exists_tendsto_of_antitoneOn_Ici_of_nonneg {φ : ℕ → ℝ}
    (hanti : AntitoneOn φ (Set.Ici 1)) (hnonneg : ∀ k : ℕ, 1 ≤ k → 0 ≤ φ k) :
    ∃ EStar : ℝ, 0 ≤ EStar ∧ Filter.Tendsto φ Filter.atTop (nhds EStar) := by
  let ψ : ℕ → ℝ := fun n ↦ φ (n + 1)
  have hψ_anti : Antitone ψ := fun m n hmn ↦
    hanti (Set.mem_Ici.2 (Nat.succ_le_succ (Nat.zero_le m)))
      (Set.mem_Ici.2 (Nat.succ_le_succ (Nat.zero_le n))) (Nat.succ_le_succ hmn)
  have hψ_bdd : BddBelow (Set.range ψ) :=
    ⟨0, Set.forall_mem_range.2 fun n ↦ hnonneg (n + 1) (Nat.succ_le_succ (Nat.zero_le n))⟩
  refine ⟨⨅ n, ψ n, le_ciInf fun n ↦ hnonneg (n + 1) (Nat.succ_le_succ (Nat.zero_le n)), ?_⟩
  exact (Filter.tendsto_add_atTop_iff_nat 1).1 (tendsto_atTop_ciInf hψ_anti hψ_bdd)

/-- One-step descent of `stepEnergy` along `accelIter` for any extrapolation parameter satisfying
`|α k| ≤ 1` (`1 ≤ k`). -/
theorem stepEnergy_succ_le {L : ℝ} {f : H → ℝ} {α : ℕ → ℝ} {lam : ℝ}
    (hf_conv : ConvexOn ℝ Set.univ f) (hf_smooth : TauCeti.HasLipschitzGrad L f (∇ f))
    (hL : 0 < L) (hlam₀ : 0 < lam) (hlam₁ : lam ≤ 1 / L)
    (x₀ x₁ : H) {k : ℕ} (hk : 1 ≤ k) (hα : |α k| ≤ 1) :
    stepEnergy f lam (accelIter f α lam x₀ x₁) (k + 1) ≤
      stepEnergy f lam (accelIter f α lam x₀ x₁) k := by
  set x := accelIter f α lam x₀ x₁
  set y := extrapIter f α lam x₀ x₁
  have htp := gradStep_three_point_le hf_conv hf_smooth hL hlam₀ hlam₁ (y k) (x k)
  rw [← accelIter_succ_of_one_le hk] at htp
  have hyk : y k - x k = α k • (x k - x (k - 1)) := by
    dsimp only [y, x]
    rw [extrapIter_def, add_sub_cancel_left]
  have hnorm_y : ‖y k - x k‖ ^ 2 ≤ ‖x k - x (k - 1)‖ ^ 2 := by
    rw [hyk, norm_smul, Real.norm_eq_abs, mul_pow]
    have hsq : |α k| ^ 2 ≤ 1 := by
      have : |α k| ^ 2 ≤ 1 ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hα 2
      linarith
    calc
      |α k| ^ 2 * ‖x k - x (k - 1)‖ ^ 2 ≤ 1 * ‖x k - x (k - 1)‖ ^ 2 :=
        mul_le_mul_of_nonneg_right hsq (sq_nonneg _)
      _ = ‖x k - x (k - 1)‖ ^ 2 := one_mul _
  rw [stepEnergy_def, stepEnergy_def, Nat.add_sub_cancel]
  linarith

private lemma smul_extrapIter_eq_add_anchorSeq {f : H → ℝ} {t : ℕ → ℝ} (lam : ℝ)
    (x₀ x₁ : H) {k : ℕ} (htk1 : t (k + 1) ≠ 0) :
    t (k + 1) • extrapIter f (momentumParam t) lam x₀ x₁ k =
      (t (k + 1) - 1) • accelIter f (momentumParam t) lam x₀ x₁ k +
        anchorSeq t (accelIter f (momentumParam t) lam x₀ x₁) k := by
  rw [extrapIter_def, momentumParam_def, smul_add, smul_smul, mul_div_cancel₀ _ htk1,
    anchorSeq_eq_sub_one_smul_add]
  module

/-- One-step Lyapunov descent inequality for any subquadratic momentum weight sequence
`hs : IsSubquadraticWeightSeq t` (`1 ≤ k`). -/
theorem lyapunovEnergy_succ_add_le {L : ℝ} {f : H → ℝ} {t : ℕ → ℝ} {lam : ℝ}
    (hf_conv : ConvexOn ℝ Set.univ f) (hf_smooth : TauCeti.HasLipschitzGrad L f (∇ f))
    (hL : 0 < L) (hlam₀ : 0 < lam) (hlam₁ : lam ≤ 1 / L)
    (hs : IsSubquadraticWeightSeq t) {z : H} (hz : IsMinOn f Set.univ z) (x₀ x₁ : H)
    {k : ℕ} (hk : 1 ≤ k) :
    lyapunovEnergy f lam t (accelIter f (momentumParam t) lam x₀ x₁) z (k + 1) +
        lam * (t k ^ 2 - (t (k + 1) ^ 2 - t (k + 1))) *
          (f (accelIter f (momentumParam t) lam x₀ x₁ k) - optVal f) ≤
      lyapunovEnergy f lam t (accelIter f (momentumParam t) lam x₀ x₁) z k := by
  set x := accelIter f (momentumParam t) lam x₀ x₁
  set y := extrapIter f (momentumParam t) lam x₀ x₁
  have hk1 : 1 ≤ k + 1 := Nat.le_add_left 1 k
  have htk1_pos : 0 < t (k + 1) := hs.pos hk1
  have htk1_ne : t (k + 1) ≠ 0 := htk1_pos.ne'
  have hinv_le : (t (k + 1))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (hs.one_le hk1)
  have ha_nonneg : 0 ≤ 1 - (t (k + 1))⁻¹ := sub_nonneg.2 hinv_le
  have hb_nonneg : 0 ≤ (t (k + 1))⁻¹ := inv_nonneg.2 htk1_pos.le
  have hab : (1 - (t (k + 1))⁻¹) + (t (k + 1))⁻¹ = 1 := sub_add_cancel 1 _
  set w := (1 - (t (k + 1))⁻¹) • x k + (t (k + 1))⁻¹ • z
  have hfw : f w ≤ (1 - (t (k + 1))⁻¹) * f (x k) + (t (k + 1))⁻¹ * f z := by
    simpa only [smul_eq_mul] using hf_conv.2 (Set.mem_univ (x k)) (Set.mem_univ z)
      ha_nonneg hb_nonneg hab
  have hy_scale : y k - w = (t (k + 1))⁻¹ • (anchorSeq t x k - z) := by
    have hsmul : t (k + 1) • (y k - w) = anchorSeq t x k - z := by
      rw [smul_sub, smul_extrapIter_eq_add_anchorSeq lam x₀ x₁ htk1_ne]
      simp only [w, smul_add, smul_smul, mul_sub, mul_one, mul_inv_cancel₀ htk1_ne, one_smul]
      abel
    rw [← hsmul, inv_smul_smul₀ htk1_ne]
  have hx_scale : x (k + 1) - w = (t (k + 1))⁻¹ • (anchorSeq t x (k + 1) - z) := by
    have hsmul : t (k + 1) • (x (k + 1) - w) = anchorSeq t x (k + 1) - z := by
      rw [anchorSeq_eq_smul_sub_sub_one_smul, Nat.add_sub_cancel]
      simp only [w, smul_sub, smul_add, smul_smul, mul_sub, mul_one, mul_inv_cancel₀ htk1_ne,
        one_smul]
      abel
    rw [← hsmul, inv_smul_smul₀ htk1_ne]
  have htp := gradStep_three_point_le hf_conv hf_smooth hL hlam₀ hlam₁ (y k) w
  rw [← accelIter_succ_of_one_le hk, hy_scale, hx_scale, norm_smul, norm_smul,
    Real.norm_of_nonneg hb_nonneg, mul_pow, mul_pow] at htp
  have hmul_tp := mul_le_mul_of_nonneg_left htp (sq_nonneg (t (k + 1)))
  have hrhs_tp : t (k + 1) ^ 2 *
      ((t (k + 1))⁻¹ ^ 2 * ‖anchorSeq t x k - z‖ ^ 2 -
        (t (k + 1))⁻¹ ^ 2 * ‖anchorSeq t x (k + 1) - z‖ ^ 2) =
      ‖anchorSeq t x k - z‖ ^ 2 - ‖anchorSeq t x (k + 1) - z‖ ^ 2 := by
    field_simp [htk1_ne]
  rw [hrhs_tp] at hmul_tp
  have hfw_scaled : t (k + 1) ^ 2 * f w ≤
      (t (k + 1) ^ 2 - t (k + 1)) * f (x k) + t (k + 1) * f z := by
    have hm := mul_le_mul_of_nonneg_left hfw (sq_nonneg (t (k + 1)))
    have hid : t (k + 1) ^ 2 * ((1 - (t (k + 1))⁻¹) * f (x k) + (t (k + 1))⁻¹ * f z) =
        (t (k + 1) ^ 2 - t (k + 1)) * f (x k) + t (k + 1) * f z := by
      field_simp [htk1_ne]
    rwa [hid] at hm
  have hlin_f := mul_le_mul_of_nonneg_left hfw_scaled (by positivity : 0 ≤ 2 * lam)
  have hcomb : 2 * lam * (t (k + 1) ^ 2 * (f (x (k + 1)) - f z)) -
      2 * lam * ((t (k + 1) ^ 2 - t (k + 1)) * (f (x k) - f z)) ≤
      ‖anchorSeq t x k - z‖ ^ 2 - ‖anchorSeq t x (k + 1) - z‖ ^ 2 := by
    linarith [hmul_tp, hlin_f]
  rw [lyapunovEnergy_def, lyapunovEnergy_def, optVal_eq_of_isMinOn hz]
  linarith

/-- Monotonicity of `lyapunovEnergy` on `{k : ℕ | 1 ≤ k}` for any subquadratic momentum weight
sequence `hs : IsSubquadraticWeightSeq t`. -/
theorem antitoneOn_lyapunovEnergy_of_isSubquadratic {L : ℝ} {f : H → ℝ} {t : ℕ → ℝ} {lam : ℝ}
    (hf_conv : ConvexOn ℝ Set.univ f) (hf_smooth : TauCeti.HasLipschitzGrad L f (∇ f))
    (hL : 0 < L) (hlam₀ : 0 < lam) (hlam₁ : lam ≤ 1 / L)
    (hs : IsSubquadraticWeightSeq t) {z : H} (hz : IsMinOn f Set.univ z) (x₀ x₁ : H) :
    AntitoneOn (lyapunovEnergy f lam t (accelIter f (momentumParam t) lam x₀ x₁) z)
      (Set.Ici 1) := by
  refine antitoneOn_Ici_of_succ_le fun k hk ↦ ?_
  have hstep := lyapunovEnergy_succ_add_le hf_conv hf_smooth hL hlam₀ hlam₁ hs hz x₀ x₁ hk
  have hsub_nonneg : 0 ≤ f (accelIter f (momentumParam t) lam x₀ x₁ k) - optVal f :=
    sub_nonneg.2 (optVal_le_of_isMinOn hz _)
  have hslack : 0 ≤ t k ^ 2 - (t (k + 1) ^ 2 - t (k + 1)) := by
    linarith [hs.sq_sub_sq_le hk]
  have hdrop : 0 ≤ lam * (t k ^ 2 - (t (k + 1) ^ 2 - t (k + 1))) *
      (f (accelIter f (momentumParam t) lam x₀ x₁ k) - optVal f) := by
    positivity
  linarith

/-- Existence of a nonnegative limit of `lyapunovEnergy` for any subquadratic momentum weight
sequence `hs : IsSubquadraticWeightSeq t`. -/
theorem exists_tendsto_lyapunovEnergy_of_isSubquadratic {L : ℝ} {f : H → ℝ} {t : ℕ → ℝ} {lam : ℝ}
    (hf_conv : ConvexOn ℝ Set.univ f) (hf_smooth : TauCeti.HasLipschitzGrad L f (∇ f))
    (hL : 0 < L) (hlam₀ : 0 < lam) (hlam₁ : lam ≤ 1 / L)
    (hs : IsSubquadraticWeightSeq t) {z : H} (hz : IsMinOn f Set.univ z) (x₀ x₁ : H) :
    ∃ EStar : ℝ, 0 ≤ EStar ∧
      Filter.Tendsto (lyapunovEnergy f lam t (accelIter f (momentumParam t) lam x₀ x₁) z)
        Filter.atTop (nhds EStar) :=
  exists_tendsto_of_antitoneOn_Ici_of_nonneg
    (antitoneOn_lyapunovEnergy_of_isSubquadratic hf_conv hf_smooth hL hlam₀ hlam₁ hs hz x₀ x₁)
    fun k _ ↦ lyapunovEnergy_nonneg hlam₀.le hz t _ k

/-- **Proposition 1(i) (`stepEnergy`):** Along Algorithm 1 in the critical regimes, `stepEnergy`
is antitone on `{k : ℕ | 1 ≤ k}`. -/
theorem antitoneOn_stepEnergy {L θ : ℝ} {f : H → ℝ} {t : ℕ → ℝ} {lam : ℝ}
    (hf_conv : ConvexOn ℝ Set.univ f) (hf_smooth : TauCeti.HasLipschitzGrad L f (∇ f))
    (hL : 0 < L) (hlam₀ : 0 < lam) (hlam₁ : lam ≤ 1 / L)
    (ht : IsCriticalWeightSeq θ t) (x₀ x₁ : H) :
    AntitoneOn (stepEnergy f lam (accelIter f (momentumParam t) lam x₀ x₁)) (Set.Ici 1) := by
  refine antitoneOn_Ici_of_succ_le fun k hk ↦ ?_
  have hα_abs : |momentumParam t k| ≤ 1 := by
    rw [abs_of_nonneg (ht.momentumParam_nonneg hk)]
    exact (ht.momentumParam_lt_one hk).le
  exact stepEnergy_succ_le hf_conv hf_smooth hL hlam₀ hlam₁ x₀ x₁ hk hα_abs

/-- **Proposition 1(i) (`stepEnergy` limit):** Along Algorithm 1 in the critical regimes,
`stepEnergy` converges to a nonnegative finite limit. -/
theorem exists_tendsto_stepEnergy {L θ : ℝ} {f : H → ℝ} {t : ℕ → ℝ} {lam : ℝ}
    (hf_conv : ConvexOn ℝ Set.univ f) (hf_smooth : TauCeti.HasLipschitzGrad L f (∇ f))
    (hL : 0 < L) (hlam₀ : 0 < lam) (hlam₁ : lam ≤ 1 / L)
    (ht : IsCriticalWeightSeq θ t) {z : H} (hz : IsMinOn f Set.univ z) (x₀ x₁ : H) :
    ∃ WStar : ℝ, 0 ≤ WStar ∧
      Filter.Tendsto (stepEnergy f lam (accelIter f (momentumParam t) lam x₀ x₁))
        Filter.atTop (nhds WStar) :=
  exists_tendsto_of_antitoneOn_Ici_of_nonneg
    (antitoneOn_stepEnergy hf_conv hf_smooth hL hlam₀ hlam₁ ht x₀ x₁)
    fun k _ ↦ stepEnergy_nonneg hlam₀.le hz _ k

/-- **Proposition 1(i) (`lyapunovEnergy`):** Along Algorithm 1 in the critical regimes,
`lyapunovEnergy` is antitone on `{k : ℕ | 1 ≤ k}`. -/
theorem antitoneOn_lyapunovEnergy {L θ : ℝ} {f : H → ℝ} {t : ℕ → ℝ} {lam : ℝ}
    (hf_conv : ConvexOn ℝ Set.univ f) (hf_smooth : TauCeti.HasLipschitzGrad L f (∇ f))
    (hL : 0 < L) (hlam₀ : 0 < lam) (hlam₁ : lam ≤ 1 / L)
    (ht : IsCriticalWeightSeq θ t) {z : H} (hz : IsMinOn f Set.univ z) (x₀ x₁ : H) :
    AntitoneOn (lyapunovEnergy f lam t (accelIter f (momentumParam t) lam x₀ x₁) z) (Set.Ici 1) :=
  antitoneOn_lyapunovEnergy_of_isSubquadratic hf_conv hf_smooth hL hlam₀ hlam₁
    ht.isSubquadraticWeightSeq hz x₀ x₁

/-- **Proposition 1(i) (`lyapunovEnergy` limit):** Along Algorithm 1 in the critical regimes,
`lyapunovEnergy` converges to a nonnegative finite limit. -/
theorem exists_tendsto_lyapunovEnergy {L θ : ℝ} {f : H → ℝ} {t : ℕ → ℝ} {lam : ℝ}
    (hf_conv : ConvexOn ℝ Set.univ f) (hf_smooth : TauCeti.HasLipschitzGrad L f (∇ f))
    (hL : 0 < L) (hlam₀ : 0 < lam) (hlam₁ : lam ≤ 1 / L)
    (ht : IsCriticalWeightSeq θ t) {z : H} (hz : IsMinOn f Set.univ z) (x₀ x₁ : H) :
    ∃ EStar : ℝ, 0 ≤ EStar ∧
      Filter.Tendsto (lyapunovEnergy f lam t (accelIter f (momentumParam t) lam x₀ x₁) z)
        Filter.atTop (nhds EStar) :=
  exists_tendsto_lyapunovEnergy_of_isSubquadratic hf_conv hf_smooth hL hlam₀ hlam₁
    ht.isSubquadraticWeightSeq hz x₀ x₁

/-- Unit-step-size specialization (`lam = 1`, `L ≤ 1`): `unscaledStepEnergy` is antitone on
`{k : ℕ | 1 ≤ k}`. -/
theorem antitoneOn_unscaledStepEnergy {L θ : ℝ} {f : H → ℝ} {t : ℕ → ℝ}
    (hf_conv : ConvexOn ℝ Set.univ f) (hf_smooth : TauCeti.HasLipschitzGrad L f (∇ f))
    (hL : 0 < L) (hL1 : L ≤ 1) (ht : IsCriticalWeightSeq θ t) (x₀ x₁ : H) :
    AntitoneOn (unscaledStepEnergy f (accelIter f (momentumParam t) 1 x₀ x₁)) (Set.Ici 1) := by
  have heq : unscaledStepEnergy f (accelIter f (momentumParam t) 1 x₀ x₁) =
      stepEnergy f 1 (accelIter f (momentumParam t) 1 x₀ x₁) :=
    funext fun k ↦ (stepEnergy_one f _ k).symm
  rw [heq]
  exact antitoneOn_stepEnergy hf_conv hf_smooth hL one_pos (one_le_one_div hL hL1) ht x₀ x₁

/-- Unit-step-size specialization (`lam = 1`, `L ≤ 1`): `unscaledStepEnergy` converges to a
nonnegative finite limit. -/
theorem exists_tendsto_unscaledStepEnergy {L θ : ℝ} {f : H → ℝ} {t : ℕ → ℝ}
    (hf_conv : ConvexOn ℝ Set.univ f) (hf_smooth : TauCeti.HasLipschitzGrad L f (∇ f))
    (hL : 0 < L) (hL1 : L ≤ 1) (ht : IsCriticalWeightSeq θ t) {z : H}
    (hz : IsMinOn f Set.univ z) (x₀ x₁ : H) :
    ∃ WStar : ℝ, 0 ≤ WStar ∧
      Filter.Tendsto (unscaledStepEnergy f (accelIter f (momentumParam t) 1 x₀ x₁))
        Filter.atTop (nhds WStar) := by
  have heq : unscaledStepEnergy f (accelIter f (momentumParam t) 1 x₀ x₁) =
      stepEnergy f 1 (accelIter f (momentumParam t) 1 x₀ x₁) :=
    funext fun k ↦ (stepEnergy_one f _ k).symm
  rw [heq]
  exact exists_tendsto_stepEnergy hf_conv hf_smooth hL one_pos (one_le_one_div hL hL1) ht hz x₀ x₁

/-- Unit-step-size specialization (`lam = 1`, `L ≤ 1`): `unscaledLyapunovEnergy` is antitone on
`{k : ℕ | 1 ≤ k}`. -/
theorem antitoneOn_unscaledLyapunovEnergy {L θ : ℝ} {f : H → ℝ} {t : ℕ → ℝ}
    (hf_conv : ConvexOn ℝ Set.univ f) (hf_smooth : TauCeti.HasLipschitzGrad L f (∇ f))
    (hL : 0 < L) (hL1 : L ≤ 1) (ht : IsCriticalWeightSeq θ t) {z : H}
    (hz : IsMinOn f Set.univ z) (x₀ x₁ : H) :
    AntitoneOn (unscaledLyapunovEnergy f t (accelIter f (momentumParam t) 1 x₀ x₁) z)
      (Set.Ici 1) := by
  have heq : unscaledLyapunovEnergy f t (accelIter f (momentumParam t) 1 x₀ x₁) z =
      lyapunovEnergy f 1 t (accelIter f (momentumParam t) 1 x₀ x₁) z :=
    funext fun k ↦ (lyapunovEnergy_one f t _ z k).symm
  rw [heq]
  exact antitoneOn_lyapunovEnergy hf_conv hf_smooth hL one_pos (one_le_one_div hL hL1) ht hz x₀ x₁

/-- Unit-step-size specialization (`lam = 1`, `L ≤ 1`): `unscaledLyapunovEnergy` converges to a
nonnegative finite limit. -/
theorem exists_tendsto_unscaledLyapunovEnergy {L θ : ℝ} {f : H → ℝ} {t : ℕ → ℝ}
    (hf_conv : ConvexOn ℝ Set.univ f) (hf_smooth : TauCeti.HasLipschitzGrad L f (∇ f))
    (hL : 0 < L) (hL1 : L ≤ 1) (ht : IsCriticalWeightSeq θ t) {z : H}
    (hz : IsMinOn f Set.univ z) (x₀ x₁ : H) :
    ∃ EStar : ℝ, 0 ≤ EStar ∧
      Filter.Tendsto (unscaledLyapunovEnergy f t (accelIter f (momentumParam t) 1 x₀ x₁) z)
        Filter.atTop (nhds EStar) := by
  have heq : unscaledLyapunovEnergy f t (accelIter f (momentumParam t) 1 x₀ x₁) z =
      lyapunovEnergy f 1 t (accelIter f (momentumParam t) 1 x₀ x₁) z :=
    funext fun k ↦ (lyapunovEnergy_one f t _ z k).symm
  rw [heq]
  exact exists_tendsto_lyapunovEnergy hf_conv hf_smooth hL one_pos (one_le_one_div hL hL1)
    ht hz x₀ x₁

/-- **Proposition 1(ii) ($O(1/k^2)$ value convergence rate):** For every `k ≥ 1`,
`0 ≤ f (x k) - optVal f ≤ E 1 / (lam * t k ^ 2) ≤ 4 * E 1 / (lam * (1 - θ) ^ 2 * (k + 1) ^ 2)`. -/
theorem sub_optVal_le_lyapunovEnergy_div {L θ : ℝ} {f : H → ℝ} {t : ℕ → ℝ} {lam : ℝ}
    (hf_conv : ConvexOn ℝ Set.univ f) (hf_smooth : TauCeti.HasLipschitzGrad L f (∇ f))
    (hL : 0 < L) (hlam₀ : 0 < lam) (hlam₁ : lam ≤ 1 / L)
    (ht : IsCriticalWeightSeq θ t) {z : H} (hz : IsMinOn f Set.univ z) (x₀ x₁ : H)
    {k : ℕ} (hk : 1 ≤ k) :
    0 ≤ f (accelIter f (momentumParam t) lam x₀ x₁ k) - optVal f ∧
      f (accelIter f (momentumParam t) lam x₀ x₁ k) - optVal f ≤
        lyapunovEnergy f lam t (accelIter f (momentumParam t) lam x₀ x₁) z 1 /
          (lam * t k ^ 2) ∧
      lyapunovEnergy f lam t (accelIter f (momentumParam t) lam x₀ x₁) z 1 /
          (lam * t k ^ 2) ≤
        4 * lyapunovEnergy f lam t (accelIter f (momentumParam t) lam x₀ x₁) z 1 /
          (lam * (1 - θ) ^ 2 * ((k : ℝ) + 1) ^ 2) := by
  set x := accelIter f (momentumParam t) lam x₀ x₁
  have hsub : 0 ≤ f (x k) - optVal f := sub_nonneg.2 (optVal_le_of_isMinOn hz (x k))
  have hE_le : lyapunovEnergy f lam t x z k ≤ lyapunovEnergy f lam t x z 1 :=
    antitoneOn_lyapunovEnergy hf_conv hf_smooth hL hlam₀ hlam₁ ht hz x₀ x₁
      (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 hk) hk
  have hE1_nonneg : 0 ≤ lyapunovEnergy f lam t x z 1 := lyapunovEnergy_nonneg hlam₀.le hz t x 1
  have htk_pos : 0 < t k := ht.pos hk
  have hden_pos : 0 < lam * t k ^ 2 := by positivity
  have hrate1 : f (x k) - optVal f ≤ lyapunovEnergy f lam t x z 1 / (lam * t k ^ 2) := by
    rw [le_div_iff₀ hden_pos, mul_comm]
    have hEk : lam * t k ^ 2 * (f (x k) - optVal f) ≤ lyapunovEnergy f lam t x z k := by
      rw [lyapunovEnergy_def]
      linarith [sq_nonneg ‖anchorSeq t x k - z‖]
    exact hEk.trans hE_le
  have h1θ_pos : 0 < 1 - θ := ht.one_sub_pos
  have hk_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hlin_bd : (1 - θ) / 2 * ((k : ℝ) + 1) ≤ t k := ht.linear_lower_bound hk
  have hsq_bd : ((1 - θ) / 2 * ((k : ℝ) + 1)) ^ 2 ≤ t k ^ 2 :=
    pow_le_pow_left₀ (by positivity) hlin_bd 2
  have hden_le : lam * (1 - θ) ^ 2 * ((k : ℝ) + 1) ^ 2 / 4 ≤ lam * t k ^ 2 := by
    have h1 : lam * (((1 - θ) / 2 * ((k : ℝ) + 1)) ^ 2) ≤ lam * t k ^ 2 :=
      mul_le_mul_of_nonneg_left hsq_bd hlam₀.le
    linarith
  have hden2_pos : 0 < lam * (1 - θ) ^ 2 * ((k : ℝ) + 1) ^ 2 := by positivity
  have hrate2 : lyapunovEnergy f lam t x z 1 / (lam * t k ^ 2) ≤
      4 * lyapunovEnergy f lam t x z 1 / (lam * (1 - θ) ^ 2 * ((k : ℝ) + 1) ^ 2) := by
    have hdiv : lyapunovEnergy f lam t x z 1 / (lam * t k ^ 2) ≤
        lyapunovEnergy f lam t x z 1 / (lam * (1 - θ) ^ 2 * ((k : ℝ) + 1) ^ 2 / 4) :=
      div_le_div_of_nonneg_left hE1_nonneg (by positivity) hden_le
    refine hdiv.trans_eq ?_
    field_simp
  exact ⟨hsub, hrate1, hrate2⟩

/-- Objective convergence `f (x k) → optVal f` along Algorithm 1 in the critical regimes. -/
theorem tendsto_apply_accelIter_optVal {L θ : ℝ} {f : H → ℝ} {t : ℕ → ℝ} {lam : ℝ}
    (hf_conv : ConvexOn ℝ Set.univ f) (hf_smooth : TauCeti.HasLipschitzGrad L f (∇ f))
    (hL : 0 < L) (hargmin : {z : H | IsMinOn f Set.univ z}.Nonempty)
    (hlam₀ : 0 < lam) (hlam₁ : lam ≤ 1 / L) (ht : IsCriticalWeightSeq θ t) (x₀ x₁ : H) :
    Filter.Tendsto (fun k ↦ f (accelIter f (momentumParam t) lam x₀ x₁ k))
      Filter.atTop (nhds (optVal f)) := by
  obtain ⟨z, hz⟩ := hargmin
  set x := accelIter f (momentumParam t) lam x₀ x₁
  set C := 4 * lyapunovEnergy f lam t x z 1 / (lam * (1 - θ) ^ 2)
  have hupper : Filter.Tendsto (fun k : ℕ ↦ optVal f + C / ((k : ℝ) + 1) ^ 2)
      Filter.atTop (nhds (optVal f)) := by
    have hpow : Filter.Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1) ^ 2) Filter.atTop Filter.atTop := by
      have h1 : Filter.Tendsto (fun k : ℕ ↦ (k : ℝ) + 1) Filter.atTop Filter.atTop :=
        tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
      exact (Filter.tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp h1
    simpa only [add_zero] using
      tendsto_const_nhds.add (tendsto_const_nhds.div_atTop hpow)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper ?_ ?_
  · filter_upwards with k
    exact optVal_le_of_isMinOn hz (x k)
  · filter_upwards [Filter.eventually_ge_atTop 1] with k hk
    have hr := sub_optVal_le_lyapunovEnergy_div hf_conv hf_smooth hL hlam₀ hlam₁ ht hz x₀ x₁ hk
    have hle : f (x k) - optVal f ≤ C / ((k : ℝ) + 1) ^ 2 := by
      refine (hr.2.1.trans hr.2.2).trans_eq ?_
      dsimp only [C, x]
      have h1θ : 1 - θ ≠ 0 := ht.one_sub_pos.ne'
      have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
      field_simp [hlam₀.ne', h1θ, hk1]
    linarith

end EnergyDecay

section EnergyCounterexamples

private lemma convexOn_mul_sq (c : ℝ) (hc : 0 ≤ c) :
    ConvexOn ℝ Set.univ (fun x : ℝ ↦ c * x ^ 2) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul]
  have hsq : (a * x + b * y) ^ 2 ≤ a * x ^ 2 + b * y ^ 2 := by
    nlinarith [sq_nonneg (x - y), mul_nonneg ha hb]
  nlinarith

private lemma hasDerivAt_mul_sq (c x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ c * y ^ 2) (2 * c * x) x := by
  have h1 : HasDerivAt (fun y : ℝ ↦ y * y) (1 * x + x * 1) x :=
    (hasDerivAt_id x).mul (hasDerivAt_id x)
  have h2 : HasDerivAt (fun y : ℝ ↦ c * (y * y)) (c * (1 * x + x * 1)) x := h1.const_mul c
  convert h2 using 1
  · ext y
    ring
  · ring

private lemma gradient_mul_sq (c x : ℝ) : ∇ (fun y : ℝ ↦ c * y ^ 2) x = 2 * c * x :=
  (hasDerivAt_mul_sq c x).hasGradientAt'.gradient

private lemma hasLipschitzGrad_mul_sq (c : ℝ) (hc : 0 ≤ c) :
    TauCeti.HasLipschitzGrad (2 * c) (fun x : ℝ ↦ c * x ^ 2)
      (∇ (fun x : ℝ ↦ c * x ^ 2)) := by
  rw [hasLipschitzGrad_gradient_iff]
  refine ⟨by positivity, fun x ↦ (hasDerivAt_mul_sq c x).differentiableAt, fun x y ↦ ?_⟩
  rw [gradient_mul_sq, gradient_mul_sq, Real.norm_eq_abs, Real.norm_eq_abs, ← mul_sub, abs_mul,
    abs_of_nonneg (by positivity)]

private lemma isMinOn_mul_sq_zero (c : ℝ) (hc : 0 ≤ c) :
    IsMinOn (fun x : ℝ ↦ c * x ^ 2) Set.univ 0 := fun x _ ↦ by
  simpa using mul_nonneg hc (sq_nonneg x)

/-- Counterexample witnessing that `unscaledStepEnergy` can strictly increase when `lam ≠ 1`:
on `H = ℝ`, `f x = (1 / 8) * x ^ 2` (`L = 1 / 4`), `lam = 4`, `θ = 0`, `t = nesterovWeightSeq`,
`x₀ = 1`, `x₁ = 2` satisfy every standing assumption while `W₁ = 1 < 2 = W₂`. -/
theorem exists_unscaledStepEnergy_not_antitone :
    ∃ (f : ℝ → ℝ) (L lam θ : ℝ) (t : ℕ → ℝ) (x₀ x₁ : ℝ),
      ConvexOn ℝ Set.univ f ∧ TauCeti.HasLipschitzGrad L f (∇ f) ∧ 0 < L ∧
        IsMinOn f Set.univ 0 ∧ 0 < lam ∧ lam ≤ 1 / L ∧ IsCriticalWeightSeq θ t ∧
        unscaledStepEnergy f (accelIter f (momentumParam t) lam x₀ x₁) 1 <
          unscaledStepEnergy f (accelIter f (momentumParam t) lam x₀ x₁) 2 := by
  let f : ℝ → ℝ := fun x ↦ (1 / 8) * x ^ 2
  have hf_conv : ConvexOn ℝ Set.univ f := convexOn_mul_sq (1 / 8) (by norm_num)
  have hf_smooth : TauCeti.HasLipschitzGrad (1 / 4) f (∇ f) := by
    convert hasLipschitzGrad_mul_sq (1 / 8) (by norm_num) using 1
    norm_num
  have hmin : IsMinOn f Set.univ 0 := isMinOn_mul_sq_zero (1 / 8) (by norm_num)
  have hopt : optVal f = 0 := by rw [optVal_eq_of_isMinOn hmin]; norm_num [f]
  refine ⟨f, 1 / 4, 4, 0, nesterovWeightSeq, 1, 2, hf_conv, hf_smooth, by norm_num, hmin,
    by norm_num, by norm_num, isCriticalWeightSeq_nesterovWeightSeq, ?_⟩
  set x := accelIter f (momentumParam nesterovWeightSeq) 4 1 2
  have hx0 : x 0 = 1 := accelIter_zero _ _ _ _ _
  have hx1 : x 1 = 2 := accelIter_one _ _ _ _ _
  have hα1 : momentumParam nesterovWeightSeq 1 = 0 :=
    isCriticalWeightSeq_nesterovWeightSeq.momentumParam_one
  have hx2 : x 2 = 0 := by
    dsimp only [x]
    rw [accelIter_add_two, extrapIter_succ, accelIter_one, hα1, zero_smul, add_zero,
      gradient_mul_sq]
    norm_num
  rw [unscaledStepEnergy_def, unscaledStepEnergy_def]
  simp only [Nat.sub_self, Nat.reduceSub]
  rw [hopt, hx0, hx1, hx2]
  norm_num [f]

/-- Counterexample showing both claims of Proposition 1 can fail for `unscaledLyapunovEnergy`
when `lam ≠ 1`: on `H = ℝ`, `f x = x ^ 2` (`L = 2`), `lam = 1 / 20`, `θ = 1 / 2`,
`t = chambolleDossalSeq 3`, `x₀ = 0`, `x₁ = 1`, `z = 0` satisfy every standing assumption while
`E₁ < E₂` and `E₁ / t₂² < f x₂ - optVal f`. -/
theorem exists_unscaledLyapunovEnergy_not_antitone_and_rate_false :
    ∃ (f : ℝ → ℝ) (L lam θ : ℝ) (t : ℕ → ℝ) (x₀ x₁ : ℝ),
      ConvexOn ℝ Set.univ f ∧ TauCeti.HasLipschitzGrad L f (∇ f) ∧ 0 < L ∧
        IsMinOn f Set.univ 0 ∧ 0 < lam ∧ lam ≤ 1 / L ∧ IsCriticalWeightSeq θ t ∧
        unscaledLyapunovEnergy f t (accelIter f (momentumParam t) lam x₀ x₁) 0 1 <
          unscaledLyapunovEnergy f t (accelIter f (momentumParam t) lam x₀ x₁) 0 2 ∧
        unscaledLyapunovEnergy f t (accelIter f (momentumParam t) lam x₀ x₁) 0 1 / t 2 ^ 2 <
          f (accelIter f (momentumParam t) lam x₀ x₁ 2) - optVal f := by
  let f : ℝ → ℝ := fun x ↦ 1 * x ^ 2
  have hf_conv : ConvexOn ℝ Set.univ f := convexOn_mul_sq 1 zero_le_one
  have hf_smooth : TauCeti.HasLipschitzGrad 2 f (∇ f) := by
    convert hasLipschitzGrad_mul_sq 1 zero_le_one using 1
    norm_num
  have hmin : IsMinOn f Set.univ 0 := isMinOn_mul_sq_zero 1 zero_le_one
  have hopt : optVal f = 0 := by rw [optVal_eq_of_isMinOn hmin]; norm_num [f]
  refine ⟨f, 2, 1 / 20, 1 / 2, chambolleDossalSeq 3, 0, 1, hf_conv, hf_smooth, by norm_num, hmin,
    by norm_num, by norm_num, isCriticalWeightSeq_chambolleDossalSeq_three, ?_⟩
  set t := chambolleDossalSeq 3
  set x := accelIter f (momentumParam t) (1 / 20) 0 1
  have ht1 : t 1 = 1 := chambolleDossalSeq_one 3
  have ht2 : t 2 = 3 / 2 := by dsimp only [t]; rw [chambolleDossalSeq_three]; norm_num
  have hx1 : x 1 = 1 := accelIter_one _ _ _ _ _
  have hα1 : momentumParam t 1 = 0 :=
    isCriticalWeightSeq_chambolleDossalSeq_three.momentumParam_one
  have hx2 : x 2 = 9 / 10 := by
    dsimp only [x]
    rw [accelIter_add_two, extrapIter_succ, accelIter_one, hα1, zero_smul, add_zero,
      gradient_mul_sq]
    norm_num
  have hz1 : anchorSeq t x 1 = 1 := by rw [anchorSeq_one_of_eq_one ht1, hx1]
  have hz2 : anchorSeq t x 2 = 17 / 20 := by
    rw [anchorSeq_def]
    simp only [Nat.reduceSub]
    rw [ht2, hx1, hx2]
    norm_num
  rw [unscaledLyapunovEnergy_def, unscaledLyapunovEnergy_def, hopt, ht1, ht2, hx1, hx2, hz1, hz2]
  norm_num [f]

end EnergyCounterexamples

/-! ### Boundedness of iterates, velocity decay, and weak cluster points -/

section Boundedness

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Boundedness of the anchor sequence `‖anchorSeq t x k - z‖ ≤ √(2 * E_{λ,z,1})` for `k ≥ 1`. -/
theorem norm_anchorSeq_sub_le {L θ : ℝ} {f : H → ℝ} {t : ℕ → ℝ} {lam : ℝ}
    (hf_conv : ConvexOn ℝ Set.univ f) (hf_smooth : TauCeti.HasLipschitzGrad L f (∇ f))
    (hL : 0 < L) (hlam₀ : 0 < lam) (hlam₁ : lam ≤ 1 / L)
    (ht : IsCriticalWeightSeq θ t) {z : H} (hz : IsMinOn f Set.univ z) (x₀ x₁ : H)
    {k : ℕ} (hk : 1 ≤ k) :
    ‖anchorSeq t (accelIter f (momentumParam t) lam x₀ x₁) k - z‖ ≤
      Real.sqrt (2 * lyapunovEnergy f lam t (accelIter f (momentumParam t) lam x₀ x₁) z 1) := by
  set x := accelIter f (momentumParam t) lam x₀ x₁
  have hE : lyapunovEnergy f lam t x z k ≤ lyapunovEnergy f lam t x z 1 :=
    antitoneOn_lyapunovEnergy hf_conv hf_smooth hL hlam₀ hlam₁ ht hz x₀ x₁
      (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 hk) hk
  have hsub : 0 ≤ f (x k) - optVal f := sub_nonneg.2 (optVal_le_of_isMinOn hz (x k))
  have hterm : 0 ≤ lam * t k ^ 2 * (f (x k) - optVal f) := by positivity
  have hsq : ‖anchorSeq t x k - z‖ ^ 2 ≤ 2 * lyapunovEnergy f lam t x z 1 := by
    rw [lyapunovEnergy_def] at hE
    linarith
  exact Real.le_sqrt_of_sq_le hsq

/-- Boundedness of discrete velocity `‖x k - x (k - 1)‖ ≤ √(2 * W_{λ,1})` for `k ≥ 1`. -/
theorem norm_accelIter_sub_pred_le {L θ : ℝ} {f : H → ℝ} {t : ℕ → ℝ} {lam : ℝ}
    (hf_conv : ConvexOn ℝ Set.univ f) (hf_smooth : TauCeti.HasLipschitzGrad L f (∇ f))
    (hL : 0 < L) (hlam₀ : 0 < lam) (hlam₁ : lam ≤ 1 / L)
    (ht : IsCriticalWeightSeq θ t) {z : H} (hz : IsMinOn f Set.univ z) (x₀ x₁ : H)
    {k : ℕ} (hk : 1 ≤ k) :
    ‖accelIter f (momentumParam t) lam x₀ x₁ k -
        accelIter f (momentumParam t) lam x₀ x₁ (k - 1)‖ ≤
      Real.sqrt (2 * stepEnergy f lam (accelIter f (momentumParam t) lam x₀ x₁) 1) := by
  set x := accelIter f (momentumParam t) lam x₀ x₁
  have hW : stepEnergy f lam x k ≤ stepEnergy f lam x 1 :=
    antitoneOn_stepEnergy hf_conv hf_smooth hL hlam₀ hlam₁ ht x₀ x₁
      (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 hk) hk
  have hsub : 0 ≤ f (x k) - optVal f := sub_nonneg.2 (optVal_le_of_isMinOn hz (x k))
  have hterm : 0 ≤ lam * (f (x k) - optVal f) := by positivity
  have hsq : ‖x k - x (k - 1)‖ ^ 2 ≤ 2 * stepEnergy f lam x 1 := by
    rw [stepEnergy_def] at hW
    linarith
  exact Real.le_sqrt_of_sq_le hsq

/-- Uniform bound on the shifted auxiliary sequence
`‖u_k - z‖ ≤ √(2 * E_{λ,z,1}) + θ * √(2 * W_{λ,1})` for `k ≥ 1`. -/
theorem norm_shiftedAnchorSeq_sub_le {L θ : ℝ} {f : H → ℝ} {t : ℕ → ℝ} {lam : ℝ}
    (hf_conv : ConvexOn ℝ Set.univ f) (hf_smooth : TauCeti.HasLipschitzGrad L f (∇ f))
    (hL : 0 < L) (hlam₀ : 0 < lam) (hlam₁ : lam ≤ 1 / L)
    (ht : IsCriticalWeightSeq θ t) {z : H} (hz : IsMinOn f Set.univ z) (x₀ x₁ : H)
    {k : ℕ} (hk : 1 ≤ k) :
    ‖shiftedAnchorSeq θ t (accelIter f (momentumParam t) lam x₀ x₁) k - z‖ ≤
      Real.sqrt (2 * lyapunovEnergy f lam t (accelIter f (momentumParam t) lam x₀ x₁) z 1) +
        θ * Real.sqrt (2 * stepEnergy f lam (accelIter f (momentumParam t) lam x₀ x₁) 1) := by
  set x := accelIter f (momentumParam t) lam x₀ x₁
  rw [shiftedAnchorSeq_of_one_le θ t x hk, add_sub_right_comm]
  calc
    ‖(anchorSeq t x k - z) + θ • (x k - x (k - 1))‖
        ≤ ‖anchorSeq t x k - z‖ + ‖θ • (x k - x (k - 1))‖ := norm_add_le _ _
    _ = ‖anchorSeq t x k - z‖ + θ * ‖x k - x (k - 1)‖ := by
          rw [norm_smul, Real.norm_of_nonneg ht.θ_nonneg]
    _ ≤ Real.sqrt (2 * lyapunovEnergy f lam t x z 1) + θ * Real.sqrt (2 * stepEnergy f lam x 1) :=
          add_le_add
            (norm_anchorSeq_sub_le hf_conv hf_smooth hL hlam₀ hlam₁ ht hz x₀ x₁ hk)
            (mul_le_mul_of_nonneg_left
              (norm_accelIter_sub_pred_le hf_conv hf_smooth hL hlam₀ hlam₁ ht hz x₀ x₁ hk)
              ht.θ_nonneg)

/-- Uniform bound `‖x k - z‖ ≤ √(2 * E_{λ,z,1}) + θ * √(2 * W_{λ,1})` for every `k ≥ 1`
(including when `x₀ ≠ x₁`, via independence of `x k` from `x₀` for `k ≥ 1`). -/
theorem norm_accelIter_sub_le_of_one_le {L θ : ℝ} {f : H → ℝ} {t : ℕ → ℝ} {lam : ℝ}
    (hf_conv : ConvexOn ℝ Set.univ f) (hf_smooth : TauCeti.HasLipschitzGrad L f (∇ f))
    (hL : 0 < L) (hlam₀ : 0 < lam) (hlam₁ : lam ≤ 1 / L)
    (ht : IsCriticalWeightSeq θ t) {z : H} (hz : IsMinOn f Set.univ z) (x₀ x₁ : H)
    {k : ℕ} (hk : 1 ≤ k) :
    ‖accelIter f (momentumParam t) lam x₀ x₁ k - z‖ ≤
      Real.sqrt (2 * lyapunovEnergy f lam t (accelIter f (momentumParam t) lam x₀ x₁) z 1) +
        θ * Real.sqrt (2 * stepEnergy f lam (accelIter f (momentumParam t) lam x₀ x₁) 1) := by
  set x := accelIter f (momentumParam t) lam x₀ x₁
  set x' := accelIter f (momentumParam t) lam x₁ x₁
  set C := Real.sqrt (2 * lyapunovEnergy f lam t x z 1) + θ * Real.sqrt (2 * stepEnergy f lam x 1)
  have hα1 : momentumParam t 1 = 0 := ht.momentumParam_one
  have hxk : x k = x' k := accelIter_eq_self_init_of_one_le hα1 hk
  have hE1_eq : lyapunovEnergy f lam t x' z 1 = lyapunovEnergy f lam t x z 1 := by
    dsimp only [x, x']
    rw [lyapunovEnergy_def, lyapunovEnergy_def, anchorSeq_one_of_eq_one ht.one_eq,
      anchorSeq_one_of_eq_one ht.one_eq, accelIter_one, accelIter_one]
  have hW1_le : stepEnergy f lam x' 1 ≤ stepEnergy f lam x 1 := by
    simp only [x, x', stepEnergy_def, Nat.sub_self, accelIter_one, accelIter_zero,
      sub_self, norm_zero]
    have hnorm : (0 : ℝ) ≤ (1 / 2) * ‖x₁ - x₀‖ ^ 2 := by positivity
    linarith
  have hu_bound : ∀ i : ℕ, ‖shiftedAnchorSeq θ t x' i - z‖ ≤ C := by
    intro i
    cases i with
    | zero =>
      dsimp only [x']
      rw [shiftedAnchorSeq_zero, accelIter_zero]
      have hx1_bd : ‖x₁ - z‖ ≤ Real.sqrt (2 * lyapunovEnergy f lam t x z 1) := by
        have h1 := norm_anchorSeq_sub_le hf_conv hf_smooth hL hlam₀ hlam₁ ht hz x₀ x₁ le_rfl
        rwa [anchorSeq_one_of_eq_one ht.one_eq, accelIter_one] at h1
      have hθW : 0 ≤ θ * Real.sqrt (2 * stepEnergy f lam x 1) :=
        mul_nonneg ht.θ_nonneg (Real.sqrt_nonneg _)
      exact hx1_bd.trans (le_add_of_nonneg_right hθW)
    | succ m =>
      have hi1 : 1 ≤ m + 1 := Nat.succ_le_succ (Nat.zero_le m)
      have hi_bd := norm_shiftedAnchorSeq_sub_le hf_conv hf_smooth hL hlam₀ hlam₁ ht hz x₁ x₁ hi1
      have hW_sqrt : Real.sqrt (2 * stepEnergy f lam x' 1) ≤
          Real.sqrt (2 * stepEnergy f lam x 1) :=
        Real.sqrt_le_sqrt (by linarith)
      have hθW_le : θ * Real.sqrt (2 * stepEnergy f lam x' 1) ≤
          θ * Real.sqrt (2 * stepEnergy f lam x 1) :=
        mul_le_mul_of_nonneg_left hW_sqrt ht.θ_nonneg
      change ‖shiftedAnchorSeq θ t x' (m + 1) - z‖ ≤
        Real.sqrt (2 * lyapunovEnergy f lam t x' z 1) + θ * Real.sqrt (2 * stepEnergy f lam x' 1)
          at hi_bd
      rw [hE1_eq] at hi_bd
      exact hi_bd.trans (add_le_add le_rfl hθW_le)
  have hdiff : x k - z =
      ∑ i ∈ Finset.range (k + 1), ergodicWeight θ t k i • (shiftedAnchorSeq θ t x' i - z) := by
    rw [hxk, ergodic_eq_sum_ergodicWeight ht x' hk]
    have hz_sum : z = ∑ i ∈ Finset.range (k + 1), ergodicWeight θ t k i • z := by
      rw [← Finset.sum_smul, ht.sum_ergodicWeight hk, one_smul]
    conv_lhs => rhs; rw [hz_sum]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [smul_sub]
  rw [hdiff]
  calc
    ‖∑ i ∈ Finset.range (k + 1), ergodicWeight θ t k i • (shiftedAnchorSeq θ t x' i - z)‖
        ≤ ∑ i ∈ Finset.range (k + 1),
            ‖ergodicWeight θ t k i • (shiftedAnchorSeq θ t x' i - z)‖ := norm_sum_le _ _
    _ = ∑ i ∈ Finset.range (k + 1),
          ergodicWeight θ t k i * ‖shiftedAnchorSeq θ t x' i - z‖ := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [norm_smul, Real.norm_of_nonneg (ht.ergodicWeight_nonneg hk i)]
    _ ≤ ∑ i ∈ Finset.range (k + 1), ergodicWeight θ t k i * C := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          exact mul_le_mul_of_nonneg_left (hu_bound i) (ht.ergodicWeight_nonneg hk i)
    _ = C := by rw [← Finset.sum_mul, ht.sum_ergodicWeight hk, one_mul]

/-- **Proposition 2(i):** The iterate sequence `(accelIter f (momentumParam t) lam x₀ x₁)` is
norm-bounded. -/
theorem isBounded_range_accelIter {L θ : ℝ} {f : H → ℝ} {t : ℕ → ℝ} {lam : ℝ}
    (hf_conv : ConvexOn ℝ Set.univ f) (hf_smooth : TauCeti.HasLipschitzGrad L f (∇ f))
    (hL : 0 < L) (hargmin : {z : H | IsMinOn f Set.univ z}.Nonempty)
    (hlam₀ : 0 < lam) (hlam₁ : lam ≤ 1 / L) (ht : IsCriticalWeightSeq θ t) (x₀ x₁ : H) :
    Bornology.IsBounded (Set.range (accelIter f (momentumParam t) lam x₀ x₁)) := by
  obtain ⟨z, hz⟩ := hargmin
  set x := accelIter f (momentumParam t) lam x₀ x₁
  set C := max ‖x₀ - z‖
    (Real.sqrt (2 * lyapunovEnergy f lam t x z 1) + θ * Real.sqrt (2 * stepEnergy f lam x 1))
  refine (Metric.isBounded_iff_subset_closedBall z).2 ⟨C, ?_⟩
  rintro _ ⟨k, rfl⟩
  rw [Metric.mem_closedBall, dist_eq_norm]
  cases k with
  | zero =>
    dsimp only [x]
    rw [accelIter_zero]
    exact le_max_left _ _
  | succ m =>
    exact (norm_accelIter_sub_le_of_one_le hf_conv hf_smooth hL hlam₀ hlam₁ ht hz x₀ x₁
      (Nat.succ_le_succ (Nat.zero_le m))).trans (le_max_right _ _)

omit [CompleteSpace H] in
private lemma velocity_bound_of_pred_bound {θ : ℝ} {t : ℕ → ℝ} (ht : IsCriticalWeightSeq θ t)
    {x : ℕ → H} {z : H} {E W : ℝ} {k : ℕ} (hk : 1 ≤ k)
    (hz_bd : ‖anchorSeq t x k - z‖ ≤ Real.sqrt (2 * E))
    (hpred_bd : ‖x (k - 1) - z‖ ≤ Real.sqrt (2 * E) + θ * Real.sqrt (2 * W)) :
    ‖x k - x (k - 1)‖ ≤ Real.sqrt 2 * (2 * Real.sqrt E + θ * Real.sqrt W) / t k := by
  have htk : 0 < t k := ht.pos hk
  have hsmul : t k • (x k - x (k - 1)) = (anchorSeq t x k - z) - (x (k - 1) - z) := by
    rw [anchorSeq_def]
    abel
  have hnorm : t k * ‖x k - x (k - 1)‖ ≤ 2 * Real.sqrt (2 * E) + θ * Real.sqrt (2 * W) := by
    calc
      t k * ‖x k - x (k - 1)‖ = ‖t k • (x k - x (k - 1))‖ := by
        rw [norm_smul, Real.norm_of_nonneg htk.le]
      _ = ‖(anchorSeq t x k - z) - (x (k - 1) - z)‖ := by rw [hsmul]
      _ ≤ ‖anchorSeq t x k - z‖ + ‖x (k - 1) - z‖ := norm_sub_le _ _
      _ ≤ Real.sqrt (2 * E) + (Real.sqrt (2 * E) + θ * Real.sqrt (2 * W)) :=
        add_le_add hz_bd hpred_bd
      _ = 2 * Real.sqrt (2 * E) + θ * Real.sqrt (2 * W) := by ring
  have hsqrt_eq : 2 * Real.sqrt (2 * E) + θ * Real.sqrt (2 * W) =
      Real.sqrt 2 * (2 * Real.sqrt E + θ * Real.sqrt W) := by
    rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
    ring
  rw [hsqrt_eq] at hnorm
  exact (le_div_iff₀ htk).2 (by linarith)

/-- **Proposition 2(ii) (`k ≥ 2`):** The discrete velocity bound `\eqref{bound:vel}` holds
verbatim for every `k ≥ 2` and arbitrary initial points `x₀, x₁ : H`. -/
theorem norm_accelIter_sub_pred_le_div_of_two_le {L θ : ℝ} {f : H → ℝ} {t : ℕ → ℝ} {lam : ℝ}
    (hf_conv : ConvexOn ℝ Set.univ f) (hf_smooth : TauCeti.HasLipschitzGrad L f (∇ f))
    (hL : 0 < L) (hlam₀ : 0 < lam) (hlam₁ : lam ≤ 1 / L)
    (ht : IsCriticalWeightSeq θ t) {z : H} (hz : IsMinOn f Set.univ z) (x₀ x₁ : H)
    {k : ℕ} (hk : 2 ≤ k) :
    ‖accelIter f (momentumParam t) lam x₀ x₁ k -
        accelIter f (momentumParam t) lam x₀ x₁ (k - 1)‖ ≤
      Real.sqrt 2 * (2 * Real.sqrt (lyapunovEnergy f lam t
          (accelIter f (momentumParam t) lam x₀ x₁) z 1) +
        θ * Real.sqrt (stepEnergy f lam (accelIter f (momentumParam t) lam x₀ x₁) 1)) / t k :=
  velocity_bound_of_pred_bound ht (by omega)
    (norm_anchorSeq_sub_le hf_conv hf_smooth hL hlam₀ hlam₁ ht hz x₀ x₁ (by omega))
    (norm_accelIter_sub_le_of_one_le hf_conv hf_smooth hL hlam₀ hlam₁ ht hz x₀ x₁ (by omega))

/-- **Proposition 2(ii) (`x₀ = x₁`):** When `x₀ = x₁`, the velocity bound `\eqref{bound:vel}` holds
for every `k ≥ 1`. -/
theorem norm_accelIter_sub_pred_le_div_of_eq_init {L θ : ℝ} {f : H → ℝ} {t : ℕ → ℝ} {lam : ℝ}
    (hf_conv : ConvexOn ℝ Set.univ f) (hf_smooth : TauCeti.HasLipschitzGrad L f (∇ f))
    (hL : 0 < L) (hlam₀ : 0 < lam) (hlam₁ : lam ≤ 1 / L)
    (ht : IsCriticalWeightSeq θ t) {z : H} (hz : IsMinOn f Set.univ z) (x₀ : H)
    {k : ℕ} (hk : 1 ≤ k) :
    ‖accelIter f (momentumParam t) lam x₀ x₀ k -
        accelIter f (momentumParam t) lam x₀ x₀ (k - 1)‖ ≤
      Real.sqrt 2 * (2 * Real.sqrt (lyapunovEnergy f lam t
          (accelIter f (momentumParam t) lam x₀ x₀) z 1) +
        θ * Real.sqrt (stepEnergy f lam (accelIter f (momentumParam t) lam x₀ x₀) 1)) / t k := by
  rcases eq_or_lt_of_le hk with rfl | hk1
  · rw [Nat.sub_self, accelIter_one, accelIter_zero, sub_self, norm_zero]
    have hE : 0 ≤ Real.sqrt (lyapunovEnergy f lam t
        (accelIter f (momentumParam t) lam x₀ x₀) z 1) := Real.sqrt_nonneg _
    have hW : 0 ≤ Real.sqrt (stepEnergy f lam
        (accelIter f (momentumParam t) lam x₀ x₀) 1) := Real.sqrt_nonneg _
    have hθ : 0 ≤ θ := ht.θ_nonneg
    have ht1 : 0 < t 1 := ht.pos le_rfl
    positivity
  · exact norm_accelIter_sub_pred_le_div_of_two_le hf_conv hf_smooth hL hlam₀ hlam₁ ht hz x₀ x₀
      hk1

/-- **Proposition 2(ii) (all `k ≥ 1`):** Replacing `θ * √W₁` by `√W₁` yields a velocity bound valid
for arbitrary `x₀, x₁ : H` and every `k ≥ 1`. -/
theorem norm_accelIter_sub_pred_le_div_all {L θ : ℝ} {f : H → ℝ} {t : ℕ → ℝ} {lam : ℝ}
    (hf_conv : ConvexOn ℝ Set.univ f) (hf_smooth : TauCeti.HasLipschitzGrad L f (∇ f))
    (hL : 0 < L) (hlam₀ : 0 < lam) (hlam₁ : lam ≤ 1 / L)
    (ht : IsCriticalWeightSeq θ t) {z : H} (hz : IsMinOn f Set.univ z) (x₀ x₁ : H)
    {k : ℕ} (hk : 1 ≤ k) :
    ‖accelIter f (momentumParam t) lam x₀ x₁ k -
        accelIter f (momentumParam t) lam x₀ x₁ (k - 1)‖ ≤
      Real.sqrt 2 * (2 * Real.sqrt (lyapunovEnergy f lam t
          (accelIter f (momentumParam t) lam x₀ x₁) z 1) +
        Real.sqrt (stepEnergy f lam (accelIter f (momentumParam t) lam x₀ x₁) 1)) / t k := by
  set x := accelIter f (momentumParam t) lam x₀ x₁
  rcases eq_or_lt_of_le hk with rfl | hk1
  · have hW1 := norm_accelIter_sub_pred_le hf_conv hf_smooth hL hlam₀ hlam₁ ht hz x₀ x₁ le_rfl
    rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)] at hW1
    rw [ht.one_eq, div_one]
    have hE_nonneg : 0 ≤ Real.sqrt (lyapunovEnergy f lam t x z 1) := Real.sqrt_nonneg _
    have h2_nonneg : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg _
    nlinarith
  · have h2 := norm_accelIter_sub_pred_le_div_of_two_le hf_conv hf_smooth hL hlam₀ hlam₁ ht hz
      x₀ x₁ hk1
    have hθW : θ * Real.sqrt (stepEnergy f lam x 1) ≤ Real.sqrt (stepEnergy f lam x 1) :=
      mul_le_of_le_one_left (Real.sqrt_nonneg _) ht.θ_lt_one.le
    have hnum : Real.sqrt 2 * (2 * Real.sqrt (lyapunovEnergy f lam t x z 1) +
          θ * Real.sqrt (stepEnergy f lam x 1)) ≤
        Real.sqrt 2 * (2 * Real.sqrt (lyapunovEnergy f lam t x z 1) +
          Real.sqrt (stepEnergy f lam x 1)) :=
      mul_le_mul_of_nonneg_left (add_le_add le_rfl hθW) (Real.sqrt_nonneg _)
    exact h2.trans (div_le_div_of_nonneg_right hnum (ht.pos hk).le)

/-- Velocity decay `x (k + 1) - x k → 0` as `k → +∞`. -/
theorem tendsto_accelIter_sub_pred_zero {L θ : ℝ} {f : H → ℝ} {t : ℕ → ℝ} {lam : ℝ}
    (hf_conv : ConvexOn ℝ Set.univ f) (hf_smooth : TauCeti.HasLipschitzGrad L f (∇ f))
    (hL : 0 < L) (hargmin : {z : H | IsMinOn f Set.univ z}.Nonempty)
    (hlam₀ : 0 < lam) (hlam₁ : lam ≤ 1 / L) (ht : IsCriticalWeightSeq θ t) (x₀ x₁ : H) :
    Filter.Tendsto
      (fun k ↦ accelIter f (momentumParam t) lam x₀ x₁ (k + 1) -
        accelIter f (momentumParam t) lam x₀ x₁ k)
      Filter.atTop (nhds 0) := by
  obtain ⟨z, hz⟩ := hargmin
  set x := accelIter f (momentumParam t) lam x₀ x₁
  set C := Real.sqrt 2 *
    (2 * Real.sqrt (lyapunovEnergy f lam t x z 1) + θ * Real.sqrt (stepEnergy f lam x 1))
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hupper : Filter.Tendsto (fun k : ℕ ↦ C / t (k + 1)) Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop (ht.tendsto_atTop.comp (Filter.tendsto_add_atTop_nat 1))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper ?_ ?_
  · filter_upwards with k
    exact norm_nonneg _
  · filter_upwards [Filter.eventually_ge_atTop 1] with k hk
    have hbd := norm_accelIter_sub_pred_le_div_of_two_le hf_conv hf_smooth hL hlam₀ hlam₁ ht hz
      x₀ x₁ (by omega : 2 ≤ k + 1)
    simpa only [Nat.add_sub_cancel] using hbd

/-- Counterexample witnessing that `\eqref{bound:vel}` can fail at `k = 1` when `x₀ ≠ x₁`:
on `H = ℝ`, `f x = (1 / 2) * x ^ 2` (`L = 1`), `lam = 1`, `θ = 0`, `t = nesterovWeightSeq`,
`x₀ = 1`, `x₁ = 0`, `z = 0` satisfy every standing assumption with unit step size `lam = 1` while
at `k = 1` both the unscaled and `lam`-weighted bounds evaluate to `0 < 1 = ‖x₁ - x₀‖`. -/
theorem exists_velocity_bound_false_at_one :
    ∃ (f : ℝ → ℝ) (L lam θ : ℝ) (t : ℕ → ℝ) (x₀ x₁ : ℝ),
      ConvexOn ℝ Set.univ f ∧ TauCeti.HasLipschitzGrad L f (∇ f) ∧ 0 < L ∧
        IsMinOn f Set.univ 0 ∧ lam = 1 ∧ 0 < lam ∧ lam ≤ 1 / L ∧ IsCriticalWeightSeq θ t ∧
        Real.sqrt 2 * (2 * Real.sqrt (unscaledLyapunovEnergy f t
            (accelIter f (momentumParam t) lam x₀ x₁) 0 1) +
          θ * Real.sqrt (unscaledStepEnergy f
            (accelIter f (momentumParam t) lam x₀ x₁) 1)) / t 1 <
          ‖accelIter f (momentumParam t) lam x₀ x₁ 1 -
            accelIter f (momentumParam t) lam x₀ x₁ 0‖ ∧
        Real.sqrt 2 * (2 * Real.sqrt (lyapunovEnergy f lam t
            (accelIter f (momentumParam t) lam x₀ x₁) 0 1) +
          θ * Real.sqrt (stepEnergy f lam
            (accelIter f (momentumParam t) lam x₀ x₁) 1)) / t 1 <
          ‖accelIter f (momentumParam t) lam x₀ x₁ 1 -
            accelIter f (momentumParam t) lam x₀ x₁ 0‖ := by
  let f : ℝ → ℝ := fun x ↦ (1 / 2) * x ^ 2
  have hf_conv : ConvexOn ℝ Set.univ f := convexOn_mul_sq (1 / 2) (by norm_num)
  have hf_smooth : TauCeti.HasLipschitzGrad 1 f (∇ f) := by
    convert hasLipschitzGrad_mul_sq (1 / 2) (by norm_num) using 1
    norm_num
  have hmin : IsMinOn f Set.univ 0 := isMinOn_mul_sq_zero (1 / 2) (by norm_num)
  have hopt : optVal f = 0 := by rw [optVal_eq_of_isMinOn hmin]; norm_num [f]
  set x := accelIter f (momentumParam nesterovWeightSeq) 1 1 0
  have hx0 : x 0 = 1 := accelIter_zero _ _ _ _ _
  have hx1 : x 1 = 0 := accelIter_one _ _ _ _ _
  have hz1 : anchorSeq nesterovWeightSeq x 1 = 0 := by
    rw [anchorSeq_one_of_eq_one nesterovWeightSeq_one, hx1]
  have hunscaled : Real.sqrt 2 * (2 * Real.sqrt (unscaledLyapunovEnergy f nesterovWeightSeq
        x 0 1) + 0 * Real.sqrt (unscaledStepEnergy f x 1)) / nesterovWeightSeq 1 <
      ‖x 1 - x 0‖ := by
    rw [unscaledLyapunovEnergy_def, hopt, nesterovWeightSeq_one, hx0, hx1, hz1]
    norm_num [f]
  refine ⟨f, 1, 1, 0, nesterovWeightSeq, 1, 0, hf_conv, hf_smooth, by norm_num, hmin, rfl,
    by norm_num, by norm_num, isCriticalWeightSeq_nesterovWeightSeq, hunscaled, ?_⟩
  rwa [lyapunovEnergy_one, stepEnergy_one]

end Boundedness

section ClusterPoints

/-- General weak-cluster optimality: if `f : H → ℝ` is convex, continuous, and attains its
infimum, and `f (x k) → optVal f`, then every weak cluster point of `x` is a global minimizer. -/
theorem isMinOn_of_tendsto_optVal_of_mapClusterPt_toWeakSpace {H : Type*}
    [NormedAddCommGroup H] [NormedSpace ℝ H] {f : H → ℝ}
    (hf_conv : ConvexOn ℝ Set.univ f) (hf_cont : Continuous f)
    (hargmin : {z : H | IsMinOn f Set.univ z}.Nonempty) {x : ℕ → H}
    (hx_lim : Filter.Tendsto (f ∘ x) Filter.atTop (nhds (optVal f))) {xBar : H}
    (hxBar : MapClusterPt (toWeakSpace ℝ H xBar) Filter.atTop (fun k ↦ toWeakSpace ℝ H (x k))) :
    IsMinOn f Set.univ xBar := by
  rw [isMinOn_univ_iff_eq_optVal hargmin]
  obtain ⟨z, hz⟩ := hargmin
  refine le_antisymm ?_ (optVal_le_of_isMinOn hz xBar)
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  let S : Set H := {u : H | f u ≤ optVal f + ε}
  have hS_conv : Convex ℝ S := by
    intro u hu v hv a b ha hb hab
    have hu' : f u ≤ optVal f + ε := hu
    have hv' : f v ≤ optVal f + ε := hv
    have hcv : f (a • u + b • v) ≤ a * f u + b * f v := by
      simpa only [smul_eq_mul] using hf_conv.2 (Set.mem_univ u) (Set.mem_univ v) ha hb hab
    calc
      f (a • u + b • v) ≤ a * f u + b * f v := hcv
      _ ≤ a * (optVal f + ε) + b * (optVal f + ε) := by gcongr
      _ = optVal f + ε := by rw [← add_mul, hab, one_mul]
  have hS_closed : IsClosed S := isClosed_le hf_cont continuous_const
  have hS_wclosed : IsClosed (toWeakSpace ℝ H '' S) := by
    rw [← hS_closed.closure_eq, hS_conv.toWeakSpace_closure ℝ]
    exact isClosed_closure
  have hev : ∀ᶠ k in Filter.atTop, toWeakSpace ℝ H (x k) ∈ toWeakSpace ℝ H '' S := by
    have hlt : ∀ᶠ k in Filter.atTop, f (x k) < optVal f + ε :=
      hx_lim.eventually (gt_mem_nhds (lt_add_of_pos_right _ hε))
    filter_upwards [hlt] with k hk
    exact Set.mem_image_of_mem _ hk.le
  have hxBar_mem : toWeakSpace ℝ H xBar ∈ toWeakSpace ℝ H '' S := by
    by_contra hnot
    have hnhds : (toWeakSpace ℝ H '' S)ᶜ ∈ nhds (toWeakSpace ℝ H xBar) :=
      hS_wclosed.isOpen_compl.mem_nhds hnot
    have hmap : toWeakSpace ℝ H '' S ∈ Filter.map (fun k ↦ toWeakSpace ℝ H (x k)) Filter.atTop :=
      Filter.eventually_map.2 hev
    have hemp : (∅ : Set (WeakSpace ℝ H)) ∈
        nhds (toWeakSpace ℝ H xBar) ⊓ Filter.map (fun k ↦ toWeakSpace ℝ H (x k)) Filter.atTop := by
      rw [← Set.compl_inter_self (toWeakSpace ℝ H '' S)]
      exact Filter.inter_mem (Filter.mem_inf_of_left hnhds) (Filter.mem_inf_of_right hmap)
    exact hxBar.neBot.ne (Filter.empty_mem_iff_bot.1 hemp)
  exact (toWeakSpace ℝ H).injective.mem_set_image.1 hxBar_mem

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- **Proposition 2(iii) (cluster-point form):** Every weak cluster point of Algorithm 1 in the
critical regimes is a global minimizer of `f`. -/
theorem isMinOn_of_mapClusterPt_toWeakSpace_accelIter {L θ : ℝ} {f : H → ℝ} {t : ℕ → ℝ}
    {lam : ℝ} (hf_conv : ConvexOn ℝ Set.univ f) (hf_smooth : TauCeti.HasLipschitzGrad L f (∇ f))
    (hL : 0 < L) (hargmin : {z : H | IsMinOn f Set.univ z}.Nonempty)
    (hlam₀ : 0 < lam) (hlam₁ : lam ≤ 1 / L) (ht : IsCriticalWeightSeq θ t) (x₀ x₁ : H)
    {xBar : H}
    (hxBar : MapClusterPt (toWeakSpace ℝ H xBar) Filter.atTop
      (fun k ↦ toWeakSpace ℝ H (accelIter f (momentumParam t) lam x₀ x₁ k))) :
    IsMinOn f Set.univ xBar :=
  isMinOn_of_tendsto_optVal_of_mapClusterPt_toWeakSpace hf_conv hf_smooth.continuous hargmin
    (tendsto_apply_accelIter_optVal hf_conv hf_smooth hL hargmin hlam₀ hlam₁ ht x₀ x₁) hxBar

/-- **Proposition 2(iii) (subsequential form):** Every weak subsequential limit of Algorithm 1 in
the critical regimes is a global minimizer of `f`. -/
theorem isMinOn_of_weak_subseq_tendsto_accelIter {L θ : ℝ} {f : H → ℝ} {t : ℕ → ℝ} {lam : ℝ}
    (hf_conv : ConvexOn ℝ Set.univ f) (hf_smooth : TauCeti.HasLipschitzGrad L f (∇ f))
    (hL : 0 < L) (hargmin : {z : H | IsMinOn f Set.univ z}.Nonempty)
    (hlam₀ : 0 < lam) (hlam₁ : lam ≤ 1 / L) (ht : IsCriticalWeightSeq θ t) (x₀ x₁ : H)
    {φ : ℕ → ℕ} (hφ : StrictMono φ) {xBar : H}
    (hlim : Filter.Tendsto
      (fun n ↦ toWeakSpace ℝ H (accelIter f (momentumParam t) lam x₀ x₁ (φ n)))
      Filter.atTop (nhds (toWeakSpace ℝ H xBar))) :
    IsMinOn f Set.univ xBar := by
  have hcluster : MapClusterPt (toWeakSpace ℝ H xBar) Filter.atTop
      (fun k ↦ toWeakSpace ℝ H (accelIter f (momentumParam t) lam x₀ x₁ k)) :=
    Filter.neBot_of_le (le_inf hlim (Filter.map_mono hφ.tendsto_atTop))
  exact isMinOn_of_mapClusterPt_toWeakSpace_accelIter hf_conv hf_smooth hL hargmin hlam₀ hlam₁ ht
    x₀ x₁ hcluster

/-- Existence of a weakly convergent subsequence of Algorithm 1 in the critical regimes. -/
theorem exists_weak_subseq_tendsto_accelIter {L θ : ℝ} {f : H → ℝ} {t : ℕ → ℝ} {lam : ℝ}
    (hf_conv : ConvexOn ℝ Set.univ f) (hf_smooth : TauCeti.HasLipschitzGrad L f (∇ f))
    (hL : 0 < L) (hargmin : {z : H | IsMinOn f Set.univ z}.Nonempty)
    (hlam₀ : 0 < lam) (hlam₁ : lam ≤ 1 / L) (ht : IsCriticalWeightSeq θ t) (x₀ x₁ : H) :
    ∃ xBar : H, ∃ φ : ℕ → ℕ, StrictMono φ ∧
      Filter.Tendsto
        (fun n ↦ toWeakSpace ℝ H (accelIter f (momentumParam t) lam x₀ x₁ (φ n)))
        Filter.atTop (nhds (toWeakSpace ℝ H xBar)) := by
  have hbdd := isBounded_range_accelIter hf_conv hf_smooth hL hargmin hlam₀ hlam₁ ht x₀ x₁
  have hrefl : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ H) :=
    TauCeti.surjective_inclusionInDoubleDual_of_uniformConvexSpace
  have hcomp : IsCompact (closure (toWeakSpace ℝ H ''
      Set.range (accelIter f (momentumParam t) lam x₀ x₁))) :=
    TauCeti.isCompact_closure_toWeakSpace_of_isBounded hrefl hbdd
  exact TauCeti.tendsto_subseq_toWeakSpace_of_isCompact_closure hcomp fun n ↦
    Set.mem_range_self n

end ClusterPoints

end Papers.arxiv_2510_22715
