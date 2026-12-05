module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Samuel Auroy, Pavlos Protopapas, "One-Shot
   Transfer Learning for Nonlinear PDEs with Perturbative PINNs", arXiv:2511.11137 (v1),
   https://arxiv.org/abs/2511.11137. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Nat.Choose.Multinomial

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Perturbative Expansion of Polynomial Nonlinear PDEs

This module formalizes the perturbative decomposition of scalar nonlinear partial differential
equations with polynomial perturbations into an iterative hierarchy of linear PDEs in Lean with
standard axioms.

## Main declarations

* `Papers.«arxiv-2511.11137».partialDeriv2D`: spatio-temporal partial derivative
  $\partial^{\alpha} u(x, t) = \partial_x^{\alpha_1} \partial_t^{\alpha_2} u(x, t)$, with $C^k$
  regularity (`contDiff_partialDeriv2D`), linearity (`partialDeriv2D_add`), and Clairaut
  mixed-partial symmetry (`partialDeriv2D_eq_time_space`).
* `Papers.«arxiv-2511.11137».LinearPDEOp`: linear differential operator
  $\mathcal{D} u = \sum_{|\alpha| \le n} a_\alpha(x, t) \partial^\alpha u$ of order at most $n$.
* `Papers.«arxiv-2511.11137».polyPerturbation` and
  `Papers.«arxiv-2511.11137».nonlinearPDEResidual`: degree-$m$ polynomial perturbation
  $P(u) = \sum_{l=0}^m P_l u^l$ and nonlinear PDE residual $\mathcal{D} u + \varepsilon P(u) - f$.
* `Papers.«arxiv-2511.11137».truncExpansion`, `Papers.«arxiv-2511.11137».pertForcing`, and
  `Papers.«arxiv-2511.11137».pertRemainderPoly`: truncated expansion
  $\sum_{i=0}^p \varepsilon^i u_i$, multinomial forcing hierarchy $f_j$, strict causality
  (`pertForcing_congr_lt`), truncation-order independence (`pertForcing_indep_of_truncOrder`),
  polynomial-in-$\varepsilon$ residual decomposition (`nonlinearPDEResidual_truncExpansion_eq`),
  equivalence between the linear hierarchy and $O(\varepsilon^{p+1})$ polynomial residual
  (`hierarchy_eq_at_iff_exists_poly_residual`), and explicit $O(|\varepsilon|^{p+1})$ error bound
  (`abs_nonlinearPDEResidual_truncExpansion_le`).
* `Papers.«arxiv-2511.11137».truncExpansion_initial_cond`,
  `Papers.«arxiv-2511.11137».truncExpansion_dirichlet_bc`, and
  `Papers.«arxiv-2511.11137».partialDeriv2D_truncExpansion_of_higher_zero`: preservation of
  inhomogeneous initial, Dirichlet, and derivative boundary conditions via $u_0$ and homogeneous
  higher-order conditions.
* `Papers.«arxiv-2511.11137».jetNonlinearPDEResidual` and
  `Papers.«arxiv-2511.11137».jetPertForcing`: extension to multivariate polynomial nonlinearities
  $Q(\partial^{\beta_0} u, \ldots, \partial^{\beta_{s-1}} u)$ depending on $u$ and its derivatives.

## Source correspondence

* Section 2, `\label{eq:fullproblem}` and `\label{eq:def}`: `LinearPDEOp`, `polyPerturbation`,
  `IsBoundedPerturbationSpec`, `IsAbsBoundedPerturbationSpec`, `nonlinearPDEResidual`.
* Section 2.1, `\label{expansion}`: `truncExpansion`, `pertMultiIndices`, `pertOrderIndices`,
  `pertForcing`, `pertForcing_congr_lt`, `nonlinearPDEResidual_truncExpansion_eq`,
  `hierarchy_eq_at_iff_exists_poly_residual`, `abs_nonlinearPDEResidual_truncExpansion_le`,
  `truncExpansion_initial_cond`, `truncExpansion_dirichlet_bc`,
  `partialDeriv2D_truncExpansion_of_higher_zero`.
* Section 4, `\label{Limitations}`: `jetNonlinearPDEResidual`, `jetPertForcing`,
  `jetPertRemainderPoly`, `jetPertForcing_congr_lt`, `jetNonlinearPDEResidual_truncExpansion_eq`.

## Formalization notes

* In Section 2.1 (`\label{expansion}`, Equations (4) and (6) of `arXiv:2511.11137v1`), the printed
  multinomial denominator writes $l! / (k_1! k_2! \cdots k_p!)$, omitting $k_0!$. When $k_0 \ge 2$
  this differs from the multinomial coefficient $l! / (k_0! k_1! \cdots k_p!)$; see
  `printedMultinomialCoeff_eq_mul_multinomial` and `erratum_multinomial_missing_k0_factorial`. All
  main definitions (`pertForcing`, `pertRemainderPoly`) use `Nat.multinomial Finset.univ k`.
-/

@[expose] public section

noncomputable section

open scoped ContDiff

namespace Papers.arxiv_2511_11137

/-! ### 1. Spatio-temporal partial derivatives and linear PDE operators -/

/-- Spatio-temporal partial derivative
$\partial^{\alpha} u(x, t) = \partial_x^{\alpha_1} \partial_t^{\alpha_2} u(x, t)$ of a real-valued
function of space $x$ and time $t$. -/
def partialDeriv2D (α : ℕ × ℕ) (u : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  iteratedDeriv α.1 (fun y ↦ iteratedDeriv α.2 (fun s ↦ u y s) t) x

theorem partialDeriv2D_def (α : ℕ × ℕ) (u : ℝ → ℝ → ℝ) :
    partialDeriv2D α u = fun x t ↦
      iteratedDeriv α.1 (fun y ↦ iteratedDeriv α.2 (fun s ↦ u y s) t) x := rfl

@[grind =] theorem partialDeriv2D_apply (α : ℕ × ℕ) (u : ℝ → ℝ → ℝ) (x t : ℝ) :
    partialDeriv2D α u x t =
      iteratedDeriv α.1 (fun y ↦ iteratedDeriv α.2 (fun s ↦ u y s) t) x := rfl

@[simp, grind =] theorem partialDeriv2D_zero (u : ℝ → ℝ → ℝ) (x t : ℝ) :
    partialDeriv2D 0 u x t = u x t := by simp [partialDeriv2D]

/-- Zeroth-order partial derivative $\partial^{(0, 0)} u(x, t) = u(x, t)$. -/
theorem partialDeriv2D_zero_zero (u : ℝ → ℝ → ℝ) (x t : ℝ) :
    partialDeriv2D (0, 0) u x t = u x t := by simp [partialDeriv2D]

/-- Pure spatial partial derivative $\partial_x^k u(x, t)$. -/
theorem partialDeriv2D_space (k : ℕ) (u : ℝ → ℝ → ℝ) (x t : ℝ) :
    partialDeriv2D (k, 0) u x t = iteratedDeriv k (fun y ↦ u y t) x := by simp [partialDeriv2D]

/-- Pure temporal partial derivative $\partial_t^m u(x, t)$. -/
theorem partialDeriv2D_time (m : ℕ) (u : ℝ → ℝ → ℝ) (x t : ℝ) :
    partialDeriv2D (0, m) u x t = iteratedDeriv m (fun s ↦ u x s) t := by simp [partialDeriv2D]

/-- First spatial partial derivative $\partial_x u(x, t)$. -/
theorem partialDeriv2D_one_zero (u : ℝ → ℝ → ℝ) (x t : ℝ) :
    partialDeriv2D (1, 0) u x t = deriv (fun y ↦ u y t) x := by simp [partialDeriv2D]

/-- Second spatial partial derivative $\partial_x^2 u(x, t)$. -/
theorem partialDeriv2D_two_zero (u : ℝ → ℝ → ℝ) (x t : ℝ) :
    partialDeriv2D (2, 0) u x t = deriv (deriv (fun y ↦ u y t)) x := by
  rw [partialDeriv2D_space, show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one]

/-- First temporal partial derivative $\partial_t u(x, t)$. -/
theorem partialDeriv2D_zero_one (u : ℝ → ℝ → ℝ) (x t : ℝ) :
    partialDeriv2D (0, 1) u x t = deriv (fun s ↦ u x s) t := by simp [partialDeriv2D]

/-- Second temporal partial derivative $\partial_t^2 u(x, t)$. -/
theorem partialDeriv2D_zero_two (u : ℝ → ℝ → ℝ) (x t : ℝ) :
    partialDeriv2D (0, 2) u x t = deriv (deriv (fun s ↦ u x s)) t := by
  rw [partialDeriv2D_time, show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one]

@[simp] theorem partialDeriv2D_const (α : ℕ × ℕ) (c x t : ℝ) :
    partialDeriv2D α (fun _ _ ↦ c) x t = if α = 0 then c else 0 := by
  rcases α with ⟨a | a, b | b⟩ <;> simp [partialDeriv2D, iteratedDeriv_const, Prod.ext_iff]

@[simp, grind =] theorem partialDeriv2D_zero_fun (α : ℕ × ℕ) (x t : ℝ) :
    partialDeriv2D α 0 x t = 0 := by change partialDeriv2D α (fun _ _ ↦ 0) x t = 0; simp

@[simp, grind =] theorem partialDeriv2D_const_smul (α : ℕ × ℕ) (c : ℝ) (u : ℝ → ℝ → ℝ) (x t : ℝ) :
    partialDeriv2D α (c • u) x t = c * partialDeriv2D α u x t := by
  simp [partialDeriv2D, Pi.smul_apply, smul_eq_mul]

@[simp] theorem partialDeriv2D_const_mul (α : ℕ × ℕ) (c : ℝ) (u : ℝ → ℝ → ℝ) (x t : ℝ) :
    partialDeriv2D α (fun y s ↦ c * u y s) x t = c * partialDeriv2D α u x t :=
  partialDeriv2D_const_smul α c u x t

@[simp, grind =] theorem partialDeriv2D_neg (α : ℕ × ℕ) (u : ℝ → ℝ → ℝ) (x t : ℝ) :
    partialDeriv2D α (-u) x t = -partialDeriv2D α u x t := by simp [partialDeriv2D]

@[simp] theorem partialDeriv2D_fun_neg (α : ℕ × ℕ) (u : ℝ → ℝ → ℝ) (x t : ℝ) :
    partialDeriv2D α (fun y s ↦ -u y s) x t = -partialDeriv2D α u x t :=
  partialDeriv2D_neg α u x t

private def partialX (u : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ := deriv (fun y ↦ u y t) x
private def partialT (u : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ := deriv (fun s ↦ u x s) t

private lemma hasDerivAt_sliceX {u : ℝ → ℝ → ℝ} {x t : ℝ}
    (hu : DifferentiableAt ℝ (Function.uncurry u) (x, t)) :
    HasDerivAt (fun y ↦ u y t) (fderiv ℝ (Function.uncurry u) (x, t) (1, 0)) x := by
  have hpath : HasDerivAt (fun y : ℝ ↦ (y, t)) (1, 0) x :=
    (hasDerivAt_id x).prodMk (hasDerivAt_const x t)
  exact hu.hasFDerivAt.comp_hasDerivAt x hpath

private lemma hasDerivAt_sliceT {u : ℝ → ℝ → ℝ} {x t : ℝ}
    (hu : DifferentiableAt ℝ (Function.uncurry u) (x, t)) :
    HasDerivAt (fun s ↦ u x s) (fderiv ℝ (Function.uncurry u) (x, t) (0, 1)) t := by
  have hpath : HasDerivAt (fun s : ℝ ↦ (x, s)) (0, 1) t :=
    (hasDerivAt_const t x).prodMk (hasDerivAt_id t)
  exact hu.hasFDerivAt.comp_hasDerivAt t hpath

private lemma uncurry_partialX_eq {u : ℝ → ℝ → ℝ} (hu : Differentiable ℝ (Function.uncurry u)) :
    Function.uncurry (partialX u) = fun p ↦ fderiv ℝ (Function.uncurry u) p (1, 0) := by
  ext ⟨x, t⟩; exact (hasDerivAt_sliceX (hu (x, t))).deriv

private lemma uncurry_partialT_eq {u : ℝ → ℝ → ℝ} (hu : Differentiable ℝ (Function.uncurry u)) :
    Function.uncurry (partialT u) = fun p ↦ fderiv ℝ (Function.uncurry u) p (0, 1) := by
  ext ⟨x, t⟩; exact (hasDerivAt_sliceT (hu (x, t))).deriv

private lemma contDiff_partialX {m n : ℕ∞ω} {u : ℝ → ℝ → ℝ}
    (hu : ContDiff ℝ n (Function.uncurry u)) (hmn : m + 1 ≤ n) :
    ContDiff ℝ m (Function.uncurry (partialX u)) := by
  rw [uncurry_partialX_eq ((hu.of_le ((le_add_self).trans hmn)).differentiable one_ne_zero)]
  exact (hu.fderiv_right hmn).clm_apply contDiff_const

private lemma contDiff_partialT {m n : ℕ∞ω} {u : ℝ → ℝ → ℝ}
    (hu : ContDiff ℝ n (Function.uncurry u)) (hmn : m + 1 ≤ n) :
    ContDiff ℝ m (Function.uncurry (partialT u)) := by
  rw [uncurry_partialT_eq ((hu.of_le ((le_add_self).trans hmn)).differentiable one_ne_zero)]
  exact (hu.fderiv_right hmn).clm_apply contDiff_const

private lemma partialX_partialT_comm {u : ℝ → ℝ → ℝ}
    (hu : ContDiff ℝ (2 : ℕ) (Function.uncurry u)) :
    partialX (partialT u) = partialT (partialX u) := by
  have hdiff : Differentiable ℝ (Function.uncurry u) := hu.differentiable (by norm_num)
  have hfderiv : Differentiable ℝ (fderiv ℝ (Function.uncurry u)) :=
    (hu.fderiv_right (m := (1 : ℕ)) (by norm_num)).differentiable one_ne_zero
  ext x t
  have hpathX : HasDerivAt (fun y : ℝ ↦ (y, t)) (1, 0) x :=
    (hasDerivAt_id x).prodMk (hasDerivAt_const x t)
  have hpathT : HasDerivAt (fun s : ℝ ↦ (x, s)) (0, 1) t :=
    (hasDerivAt_const t x).prodMk (hasDerivAt_id t)
  have hXT : partialX (partialT u) x t =
      fderiv ℝ (fderiv ℝ (Function.uncurry u)) (x, t) (1, 0) (0, 1) := by
    change deriv (fun y ↦ Function.uncurry (partialT u) (y, t)) x = _
    rw [uncurry_partialT_eq hdiff]
    exact (((ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))).hasFDerivAt.comp (x, t)
      (hfderiv (x, t)).hasFDerivAt).comp_hasDerivAt x hpathX).deriv
  have hTX : partialT (partialX u) x t =
      fderiv ℝ (fderiv ℝ (Function.uncurry u)) (x, t) (0, 1) (1, 0) := by
    change deriv (fun s ↦ Function.uncurry (partialX u) (x, s)) t = _
    rw [uncurry_partialX_eq hdiff]
    exact (((ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).hasFDerivAt.comp (x, t)
      (hfderiv (x, t)).hasFDerivAt).comp_hasDerivAt t hpathT).deriv
  rw [hXT, hTX]; exact (hu.contDiffAt.isSymmSndFDerivAt (by simp)).eq (1, 0) (0, 1)

private lemma spaceIter_eq (a : ℕ) (g : ℝ → ℝ → ℝ) (x t : ℝ) :
    iteratedDeriv a (fun y ↦ g y t) x = (partialX^[a] g) x t := by
  induction a generalizing g x with
  | zero => simp
  | succ a ih => rw [iteratedDeriv_succ', Function.iterate_succ_apply]; exact ih (partialX g) x

private lemma timeIter_eq (b : ℕ) (u : ℝ → ℝ → ℝ) (x t : ℝ) :
    iteratedDeriv b (fun s ↦ u x s) t = (partialT^[b] u) x t := by
  induction b generalizing u t with
  | zero => simp
  | succ b ih => rw [iteratedDeriv_succ', Function.iterate_succ_apply]; exact ih (partialT u) t

private lemma partialDeriv2D_eq_iterate (α : ℕ × ℕ) (u : ℝ → ℝ → ℝ) :
    partialDeriv2D α u = partialX^[α.1] (partialT^[α.2] u) := by
  ext x t; rw [partialDeriv2D_apply, show (fun y ↦ iteratedDeriv α.2 (fun s ↦ u y s) t) =
    fun y ↦ (partialT^[α.2] u) y t from funext fun y ↦ timeIter_eq α.2 u y t, spaceIter_eq]

private lemma contDiff_iterate_partialX {m n : ℕ∞ω} (a : ℕ) {u : ℝ → ℝ → ℝ}
    (hu : ContDiff ℝ n (Function.uncurry u)) (hmn : m + (a : ℕ∞ω) ≤ n) :
    ContDiff ℝ m (Function.uncurry (partialX^[a] u)) := by
  induction a generalizing u m n with
  | zero => simpa using hu.of_le (by simpa using hmn)
  | succ a ih =>
    rw [Function.iterate_succ_apply]
    refine ih (contDiff_partialX (m := m + (a : ℕ∞ω)) hu ?_) le_rfl
    have hcast : ((a + 1 : ℕ) : ℕ∞ω) = (a : ℕ∞ω) + 1 := by norm_cast
    rwa [hcast, ← add_assoc] at hmn

private lemma contDiff_iterate_partialT {m n : ℕ∞ω} (b : ℕ) {u : ℝ → ℝ → ℝ}
    (hu : ContDiff ℝ n (Function.uncurry u)) (hmn : m + (b : ℕ∞ω) ≤ n) :
    ContDiff ℝ m (Function.uncurry (partialT^[b] u)) := by
  induction b generalizing u m n with
  | zero => simpa using hu.of_le (by simpa using hmn)
  | succ b ih =>
    rw [Function.iterate_succ_apply]
    refine ih (contDiff_partialT (m := m + (b : ℕ∞ω)) hu ?_) le_rfl
    have hcast : ((b + 1 : ℕ) : ℕ∞ω) = (b : ℕ∞ω) + 1 := by norm_cast
    rwa [hcast, ← add_assoc] at hmn

/-- General smoothness of $\partial^\alpha u$: if $u$ is $C^n$ on $\mathbb{R}^2$ and
$m + |\alpha| \le n$ in $\mathbb{N}\cup\{\infty,\omega\}$, then $\partial^\alpha u$ is $C^m$. -/
theorem contDiff_partialDeriv2D_of_le {m n : ℕ∞ω} (α : ℕ × ℕ) {u : ℝ → ℝ → ℝ}
    (hu : ContDiff ℝ n (Function.uncurry u)) (hmn : m + ((α.1 + α.2 : ℕ) : ℕ∞ω) ≤ n) :
    ContDiff ℝ m (Function.uncurry (partialDeriv2D α u)) := by
  rw [partialDeriv2D_eq_iterate]
  refine contDiff_iterate_partialX α.1
    (contDiff_iterate_partialT (m := m + (α.1 : ℕ∞ω)) α.2 hu ?_) le_rfl
  have hcast : ((α.1 + α.2 : ℕ) : ℕ∞ω) = (α.1 : ℕ∞ω) + (α.2 : ℕ∞ω) := by norm_cast
  rwa [hcast, ← add_assoc] at hmn

/-- Finite-order regularity of $\partial^\alpha u$: if $u$ is $C^{k + |\alpha|}$ on
$\mathbb{R}^2$, then $\partial^\alpha u$ is $C^k$ on $\mathbb{R}^2$. -/
theorem contDiff_partialDeriv2D (k : ℕ) (α : ℕ × ℕ) {u : ℝ → ℝ → ℝ}
    (hu : ContDiff ℝ ((k + (α.1 + α.2) : ℕ)) (Function.uncurry u)) :
    ContDiff ℝ k (Function.uncurry (partialDeriv2D α u)) :=
  contDiff_partialDeriv2D_of_le α hu (by norm_cast)

/-- Smooth ($C^\infty$) preservation under $\partial^\alpha$. -/
theorem contDiff_partialDeriv2D_infty (α : ℕ × ℕ) {u : ℝ → ℝ → ℝ}
    (hu : ContDiff ℝ ∞ (Function.uncurry u)) :
    ContDiff ℝ ∞ (Function.uncurry (partialDeriv2D α u)) :=
  contDiff_partialDeriv2D_of_le α hu (by simp)

/-- Real-analytic ($C^\omega$) preservation under $\partial^\alpha$. -/
theorem contDiff_partialDeriv2D_top (α : ℕ × ℕ) {u : ℝ → ℝ → ℝ}
    (hu : ContDiff ℝ ⊤ (Function.uncurry u)) :
    ContDiff ℝ ⊤ (Function.uncurry (partialDeriv2D α u)) :=
  contDiff_partialDeriv2D_of_le α hu le_top

private lemma partialX_add {u v : ℝ → ℝ → ℝ}
    (hu : ContDiff ℝ (1 : ℕ) (Function.uncurry u)) (hv : ContDiff ℝ (1 : ℕ) (Function.uncurry v)) :
    partialX (u + v) = partialX u + partialX v := by
  ext x t
  have hdu := hasDerivAt_sliceX ((hu.differentiable one_ne_zero) (x, t))
  have hdv := hasDerivAt_sliceX ((hv.differentiable one_ne_zero) (x, t))
  change deriv ((fun y ↦ u y t) + fun y ↦ v y t) x =
    deriv (fun y ↦ u y t) x + deriv (fun y ↦ v y t) x
  rw [(hdu.add hdv).deriv, hdu.deriv, hdv.deriv]

private lemma partialT_add {u v : ℝ → ℝ → ℝ}
    (hu : ContDiff ℝ (1 : ℕ) (Function.uncurry u)) (hv : ContDiff ℝ (1 : ℕ) (Function.uncurry v)) :
    partialT (u + v) = partialT u + partialT v := by
  ext x t
  have hdu := hasDerivAt_sliceT ((hu.differentiable one_ne_zero) (x, t))
  have hdv := hasDerivAt_sliceT ((hv.differentiable one_ne_zero) (x, t))
  change deriv ((fun s ↦ u x s) + fun s ↦ v x s) t =
    deriv (fun s ↦ u x s) t + deriv (fun s ↦ v x s) t
  rw [(hdu.add hdv).deriv, hdu.deriv, hdv.deriv]

private lemma iterate_partialX_add (a : ℕ) {u v : ℝ → ℝ → ℝ}
    (hu : ContDiff ℝ a (Function.uncurry u)) (hv : ContDiff ℝ a (Function.uncurry v)) :
    partialX^[a] (u + v) = partialX^[a] u + partialX^[a] v := by
  induction a generalizing u v with
  | zero => rfl
  | succ a ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply,
      partialX_add (hu.of_le (by norm_cast; omega)) (hv.of_le (by norm_cast; omega))]
    exact ih (contDiff_partialX hu (by norm_cast)) (contDiff_partialX hv (by norm_cast))

private lemma iterate_partialT_add (b : ℕ) {u v : ℝ → ℝ → ℝ}
    (hu : ContDiff ℝ b (Function.uncurry u)) (hv : ContDiff ℝ b (Function.uncurry v)) :
    partialT^[b] (u + v) = partialT^[b] u + partialT^[b] v := by
  induction b generalizing u v with
  | zero => rfl
  | succ b ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply,
      partialT_add (hu.of_le (by norm_cast; omega)) (hv.of_le (by norm_cast; omega))]
    exact ih (contDiff_partialT hu (by norm_cast)) (contDiff_partialT hv (by norm_cast))

/-- Additivity of $\partial^\alpha$ on $C^n$ functions whenever $|\alpha| \le n$. -/
theorem partialDeriv2D_add {n : ℕ} (α : ℕ × ℕ) {u v : ℝ → ℝ → ℝ}
    (hu : ContDiff ℝ n (Function.uncurry u)) (hv : ContDiff ℝ n (Function.uncurry v))
    (hα : α.1 + α.2 ≤ n) (x t : ℝ) :
    partialDeriv2D α (u + v) x t = partialDeriv2D α u x t + partialDeriv2D α v x t := by
  rw [partialDeriv2D_eq_iterate, partialDeriv2D_eq_iterate, partialDeriv2D_eq_iterate,
    iterate_partialT_add α.2 (hu.of_le (by norm_cast; omega)) (hv.of_le (by norm_cast; omega)),
    iterate_partialX_add α.1 (contDiff_iterate_partialT α.2 hu (by norm_cast))
      (contDiff_iterate_partialT α.2 hv (by norm_cast))]
  rfl

/-- Additivity of $\partial^\alpha$ in pointwise lambda form on $C^n$ functions. -/
theorem partialDeriv2D_fun_add {n : ℕ} (α : ℕ × ℕ) {u v : ℝ → ℝ → ℝ}
    (hu : ContDiff ℝ n (Function.uncurry u)) (hv : ContDiff ℝ n (Function.uncurry v))
    (hα : α.1 + α.2 ≤ n) (x t : ℝ) :
    partialDeriv2D α (fun y s ↦ u y s + v y s) x t =
      partialDeriv2D α u x t + partialDeriv2D α v x t :=
  partialDeriv2D_add α hu hv hα x t

/-- Subtraction rule for $\partial^\alpha$ on $C^n$ functions whenever $|\alpha| \le n$. -/
theorem partialDeriv2D_sub {n : ℕ} (α : ℕ × ℕ) {u v : ℝ → ℝ → ℝ}
    (hu : ContDiff ℝ n (Function.uncurry u)) (hv : ContDiff ℝ n (Function.uncurry v))
    (hα : α.1 + α.2 ≤ n) (x t : ℝ) :
    partialDeriv2D α (u - v) x t = partialDeriv2D α u x t - partialDeriv2D α v x t := by
  have hv_neg : ContDiff ℝ n (Function.uncurry (-v)) := hv.neg
  rw [sub_eq_add_neg, partialDeriv2D_add α hu hv_neg hα x t, partialDeriv2D_neg, sub_eq_add_neg]

/-- Finite-sum linearity of $\partial^\alpha$ on $C^n$ functions whenever $|\alpha| \le n$. -/
theorem partialDeriv2D_finset_sum {ι : Type*} {n : ℕ} (s : Finset ι) (α : ℕ × ℕ)
    (g : ι → ℝ → ℝ → ℝ) (hg : ∀ i ∈ s, ContDiff ℝ n (Function.uncurry (g i)))
    (hα : α.1 + α.2 ≤ n) (x t : ℝ) :
    partialDeriv2D α (fun y r ↦ ∑ i ∈ s, g i y r) x t =
      ∑ i ∈ s, partialDeriv2D α (g i) x t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hgs : ∀ i ∈ s, ContDiff ℝ n (Function.uncurry (g i)) :=
      fun i hi ↦ hg i (Finset.mem_insert_of_mem hi)
    have hsum : ContDiff ℝ n (Function.uncurry (fun y r ↦ ∑ i ∈ s, g i y r)) :=
      ContDiff.sum fun i hi ↦ hgs i hi
    have hfun : (fun y r ↦ ∑ i ∈ insert a s, g i y r) = g a + fun y r ↦ ∑ i ∈ s, g i y r := by
      ext y r; simp [Finset.sum_insert ha]
    rw [hfun, partialDeriv2D_add α (hg a (Finset.mem_insert_self a s)) hsum hα x t,
      ih hgs, Finset.sum_insert ha]

private lemma partialX_iterate_partialT (b : ℕ) {u : ℝ → ℝ → ℝ}
    (hu : ContDiff ℝ (b + 1 : ℕ) (Function.uncurry u)) :
    partialX (partialT^[b] u) = partialT^[b] (partialX u) := by
  induction b generalizing u with
  | zero => rfl
  | succ b ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      partialX_partialT_comm (contDiff_iterate_partialT b hu (by norm_cast; omega)),
      ih (hu.of_le (by norm_cast; omega))]

private lemma iterate_partialX_iterate_partialT (a b : ℕ) {u : ℝ → ℝ → ℝ}
    (hu : ContDiff ℝ (a + b : ℕ) (Function.uncurry u)) :
    partialX^[a] (partialT^[b] u) = partialT^[b] (partialX^[a] u) := by
  induction a generalizing u with
  | zero => rfl
  | succ a ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      ih (hu.of_le (by norm_cast; omega)),
      partialX_iterate_partialT b (contDiff_iterate_partialX a hu (by norm_cast; omega))]

/-- Clairaut symmetry of mixed partial derivatives: if $u$ is $C^n$ on $\mathbb{R}^2$ and
$\alpha_1 + \alpha_2 \le n$, then differentiating $\alpha_2$ times in $t$ followed by $\alpha_1$
times in $x$ agrees with differentiating $\alpha_1$ times in $x$ followed by $\alpha_2$ times in
$t$. -/
theorem partialDeriv2D_eq_time_space {n : ℕ} (α : ℕ × ℕ) {u : ℝ → ℝ → ℝ}
    (hu : ContDiff ℝ n (Function.uncurry u)) (hα : α.1 + α.2 ≤ n) (x t : ℝ) :
    partialDeriv2D α u x t =
      iteratedDeriv α.2 (fun s ↦ iteratedDeriv α.1 (fun y ↦ u y s) x) t := by
  rw [show (fun s ↦ iteratedDeriv α.1 (fun y ↦ u y s) x) = fun s ↦ (partialX^[α.1] u) x s from
    funext fun s ↦ spaceIter_eq α.1 u x s, timeIter_eq, partialDeriv2D_eq_iterate,
    iterate_partialX_iterate_partialT α.1 α.2 (hu.of_le (by norm_cast))]

/-- Finite set of 2D multi-indices $\alpha = (\alpha_1, \alpha_2) \in \mathbb{N}^2$ of total order
$|\alpha| = \alpha_1 + \alpha_2 \le n$. -/
def multiIndicesUpTo (n : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.range (n + 1) ×ˢ Finset.range (n + 1)).filter (fun α ↦ α.1 + α.2 ≤ n)

@[simp, grind =] theorem mem_multiIndicesUpTo {n : ℕ} {α : ℕ × ℕ} :
    α ∈ multiIndicesUpTo n ↔ α.1 + α.2 ≤ n := by
  simp only [multiIndicesUpTo, Finset.mem_filter, Finset.mem_product, Finset.mem_range]; omega

/-- Variable-coefficient linear partial differential operator
$\mathcal{D} u(x, t) = \sum_{|\alpha| \le n} a_\alpha(x, t) \partial^\alpha u(x, t)$ of order at
most $n$ in one spatial and one temporal variable. -/
@[ext] structure LinearPDEOp (n : ℕ) where
  /-- Space-time coefficient function $a_\alpha(x, t)$ attached to multi-index $\alpha$. -/
  coeff : (ℕ × ℕ) → ℝ → ℝ → ℝ

namespace LinearPDEOp

/-- Pointwise evaluation $(\mathcal{D} u)(x, t) = \sum_{|\alpha| \le n} a_\alpha(x, t)
\partial^\alpha u(x, t)$ of a linear differential operator on a scalar function $u$. -/
def eval {n : ℕ} (D : LinearPDEOp n) (u : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  ∑ α ∈ multiIndicesUpTo n, D.coeff α x t * partialDeriv2D α u x t

theorem eval_def {n : ℕ} (D : LinearPDEOp n) (u : ℝ → ℝ → ℝ) :
    D.eval u = fun x t ↦ ∑ α ∈ multiIndicesUpTo n, D.coeff α x t * partialDeriv2D α u x t := rfl

@[simp, grind =] theorem eval_apply {n : ℕ} (D : LinearPDEOp n) (u : ℝ → ℝ → ℝ) (x t : ℝ) :
    D.eval u x t = ∑ α ∈ multiIndicesUpTo n, D.coeff α x t * partialDeriv2D α u x t := rfl

/-- A linear differential operator maps the zero function to zero. -/
theorem eval_zero {n : ℕ} (D : LinearPDEOp n) (x t : ℝ) : D.eval 0 x t = 0 := by simp

/-- Homogeneity of $\mathcal{D}$ under scalar multiplication. -/
theorem eval_smul {n : ℕ} (D : LinearPDEOp n) (c : ℝ) (u : ℝ → ℝ → ℝ) (x t : ℝ) :
    D.eval (c • u) x t = c * D.eval u x t := by
  simp only [eval_apply, partialDeriv2D_const_smul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Homogeneity of $\mathcal{D}$ under pointwise multiplication by a constant. -/
theorem eval_const_mul {n : ℕ} (D : LinearPDEOp n) (c : ℝ) (u : ℝ → ℝ → ℝ) (x t : ℝ) :
    D.eval (fun y s ↦ c * u y s) x t = c * D.eval u x t := D.eval_smul c u x t

/-- Commutation of $\mathcal{D}$ with negation. -/
theorem eval_neg {n : ℕ} (D : LinearPDEOp n) (u : ℝ → ℝ → ℝ) (x t : ℝ) :
    D.eval (-u) x t = -D.eval u x t := by simp [eval_apply, ← Finset.sum_neg_distrib]

/-- Additivity of $\mathcal{D}$ on $C^n$ functions. -/
theorem eval_add {n : ℕ} (D : LinearPDEOp n) {u v : ℝ → ℝ → ℝ}
    (hu : ContDiff ℝ n (Function.uncurry u)) (hv : ContDiff ℝ n (Function.uncurry v)) (x t : ℝ) :
    D.eval (u + v) x t = D.eval u x t + D.eval v x t := by
  simp only [eval_apply, ← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun α hα ↦ ?_
  rw [partialDeriv2D_add α hu hv (mem_multiIndicesUpTo.mp hα) x t, mul_add]

/-- Subtraction linearity of $\mathcal{D}$ on $C^n$ functions. -/
theorem eval_sub {n : ℕ} (D : LinearPDEOp n) {u v : ℝ → ℝ → ℝ}
    (hu : ContDiff ℝ n (Function.uncurry u)) (hv : ContDiff ℝ n (Function.uncurry v)) (x t : ℝ) :
    D.eval (u - v) x t = D.eval u x t - D.eval v x t := by
  simp only [eval_apply, ← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun α hα ↦ ?_
  rw [partialDeriv2D_sub α hu hv (mem_multiIndicesUpTo.mp hα) x t, mul_sub]

/-- Finite-sum linearity of $\mathcal{D}$ on $C^n$ functions. -/
theorem eval_finset_sum {ι : Type*} {n : ℕ} (D : LinearPDEOp n) (s : Finset ι)
    (g : ι → ℝ → ℝ → ℝ) (hg : ∀ i ∈ s, ContDiff ℝ n (Function.uncurry (g i))) (x t : ℝ) :
    D.eval (fun y r ↦ ∑ i ∈ s, g i y r) x t = ∑ i ∈ s, D.eval (g i) x t := by
  rw [eval_apply, Finset.sum_congr rfl fun α hα ↦ by
    rw [partialDeriv2D_finset_sum s α g hg (mem_multiIndicesUpTo.mp hα) x t, Finset.mul_sum]]
  exact Finset.sum_comm

/-- Linearity of $\mathcal{D}$ on finite scalar linear combinations of $C^n$ functions. -/
theorem eval_linear_comb {ι : Type*} {n : ℕ} (D : LinearPDEOp n) (s : Finset ι) (c : ι → ℝ)
    (g : ι → ℝ → ℝ → ℝ) (hg : ∀ i ∈ s, ContDiff ℝ n (Function.uncurry (g i))) (x t : ℝ) :
    D.eval (fun y r ↦ ∑ i ∈ s, c i * g i y r) x t = ∑ i ∈ s, c i * D.eval (g i) x t := by
  rw [D.eval_finset_sum s (fun i y r ↦ c i * g i y r)
    (fun i hi ↦ contDiff_const.mul (hg i hi)) x t]
  exact Finset.sum_congr rfl fun i _ ↦ D.eval_const_mul (c i) (g i) x t

end LinearPDEOp

/-! ### 2. Polynomial perturbations and scalar nonlinear PDE residual -/

/-- Degree-$m$ polynomial perturbation $P(z) = \sum_{l=0}^m P_l z^l$. -/
def polyPerturbation (m : ℕ) (P : ℕ → ℝ) (z : ℝ) : ℝ := ∑ l ∈ Finset.range (m + 1), P l * z ^ l

theorem polyPerturbation_def (m : ℕ) (P : ℕ → ℝ) :
    polyPerturbation m P = fun z ↦ ∑ l ∈ Finset.range (m + 1), P l * z ^ l := rfl

@[simp, grind =] theorem polyPerturbation_apply (m : ℕ) (P : ℕ → ℝ) (z : ℝ) :
    polyPerturbation m P z = ∑ l ∈ Finset.range (m + 1), P l * z ^ l := rfl

/-- Bundled univariate polynomial $\sum_{l=0}^m P_l X^l \in \mathbb{R}[X]$ representing the
nonlinear perturbation profile. -/
def polyPerturbationPoly (m : ℕ) (P : ℕ → ℝ) : Polynomial ℝ :=
  ∑ l ∈ Finset.range (m + 1), Polynomial.C (P l) * Polynomial.X ^ l

/-- Evaluation of `polyPerturbation` agrees with `Polynomial.eval` of the corresponding polynomial
in $\mathbb{R}[X]$. -/
theorem polyPerturbation_eq_eval_sum (m : ℕ) (P : ℕ → ℝ) (z : ℝ) :
    polyPerturbation m P z =
      (∑ l ∈ Finset.range (m + 1), Polynomial.C (P l) * Polynomial.X ^ l).eval z := by
  simp [polyPerturbation, Polynomial.eval_finsetSum]

@[simp, grind =] theorem eval_polyPerturbationPoly (m : ℕ) (P : ℕ → ℝ) (z : ℝ) :
    (polyPerturbationPoly m P).eval z = polyPerturbation m P z :=
  (polyPerturbation_eq_eval_sum m P z).symm

/-- Upper-bound perturbation specification $P_l \le 1$ for $0 \le l \le m$ and $\varepsilon < 1$. -/
def IsBoundedPerturbationSpec (m : ℕ) (P : ℕ → ℝ) (ε : ℝ) : Prop := (∀ l ≤ m, P l ≤ 1) ∧ ε < 1

theorem isBoundedPerturbationSpec_def (m : ℕ) (P : ℕ → ℝ) (ε : ℝ) :
    IsBoundedPerturbationSpec m P ε = ((∀ l ≤ m, P l ≤ 1) ∧ ε < 1) := rfl

@[simp, grind =] theorem isBoundedPerturbationSpec_iff {m : ℕ} {P : ℕ → ℝ} {ε : ℝ} :
    IsBoundedPerturbationSpec m P ε ↔ (∀ l ≤ m, P l ≤ 1) ∧ ε < 1 := Iff.rfl

/-- Two-sided magnitude perturbation specification $|P_l| \le 1$ for $0 \le l \le m$ and
$|\varepsilon| < 1$. -/
def IsAbsBoundedPerturbationSpec (m : ℕ) (P : ℕ → ℝ) (ε : ℝ) : Prop :=
  (∀ l ≤ m, |P l| ≤ 1) ∧ |ε| < 1

theorem isAbsBoundedPerturbationSpec_def (m : ℕ) (P : ℕ → ℝ) (ε : ℝ) :
    IsAbsBoundedPerturbationSpec m P ε = ((∀ l ≤ m, |P l| ≤ 1) ∧ |ε| < 1) := rfl

@[simp, grind =] theorem isAbsBoundedPerturbationSpec_iff {m : ℕ} {P : ℕ → ℝ} {ε : ℝ} :
    IsAbsBoundedPerturbationSpec m P ε ↔ (∀ l ≤ m, |P l| ≤ 1) ∧ |ε| < 1 := Iff.rfl

/-- Every two-sided bounded perturbation specification satisfies the one-sided bound
specification. -/
theorem IsAbsBoundedPerturbationSpec.toIsBoundedPerturbationSpec {m : ℕ} {P : ℕ → ℝ} {ε : ℝ}
    (h : IsAbsBoundedPerturbationSpec m P ε) : IsBoundedPerturbationSpec m P ε :=
  ⟨fun l hl ↦ (le_abs_self (P l)).trans (h.1 l hl), (le_abs_self ε).trans_lt h.2⟩

/-- Pointwise residual $\mathcal{D} u(x, t) + \varepsilon P(u(x, t)) - f(x, t)$ of the scalar
nonlinear perturbed PDE $\mathcal{D} u + \varepsilon P(u) = f$. -/
def nonlinearPDEResidual {n : ℕ} (D : LinearPDEOp n) (m : ℕ) (P : ℕ → ℝ) (ε : ℝ)
    (f u : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ := D.eval u x t + ε * polyPerturbation m P (u x t) - f x t

theorem nonlinearPDEResidual_def {n : ℕ} (D : LinearPDEOp n) (m : ℕ) (P : ℕ → ℝ) (ε : ℝ)
    (f u : ℝ → ℝ → ℝ) : nonlinearPDEResidual D m P ε f u =
      fun x t ↦ D.eval u x t + ε * polyPerturbation m P (u x t) - f x t := rfl

@[simp, grind =] theorem nonlinearPDEResidual_apply {n : ℕ} (D : LinearPDEOp n) (m : ℕ)
    (P : ℕ → ℝ) (ε : ℝ) (f u : ℝ → ℝ → ℝ) (x t : ℝ) :
    nonlinearPDEResidual D m P ε f u x t =
      D.eval u x t + ε * polyPerturbation m P (u x t) - f x t := rfl

/-- Vanishing of `nonlinearPDEResidual` at $(x, t)$ is equivalent to the PDE
$\mathcal{D} u(x, t) + \varepsilon P(u(x, t)) = f(x, t)$. -/
theorem nonlinearPDEResidual_eq_zero_iff {n : ℕ} {D : LinearPDEOp n} {m : ℕ} {P : ℕ → ℝ}
    {ε : ℝ} {f u : ℝ → ℝ → ℝ} {x t : ℝ} :
    nonlinearPDEResidual D m P ε f u x t = 0 ↔
      D.eval u x t + ε * polyPerturbation m P (u x t) = f x t := sub_eq_zero

/-! ### 3. Perturbative expansion, multinomial forcing hierarchy, and error bounds -/

/-- Order-$p$ truncated perturbative expansion
$u^{[p]}(x, t) = \sum_{i=0}^p \varepsilon^i u_i(x, t)$. -/
def truncExpansion (p : ℕ) (ε : ℝ) (u : ℕ → ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  ∑ i ∈ Finset.range (p + 1), ε ^ i * u i x t

theorem truncExpansion_def (p : ℕ) (ε : ℝ) (u : ℕ → ℝ → ℝ → ℝ) :
    truncExpansion p ε u = fun x t ↦ ∑ i ∈ Finset.range (p + 1), ε ^ i * u i x t := rfl

@[simp, grind =] theorem truncExpansion_apply (p : ℕ) (ε : ℝ) (u : ℕ → ℝ → ℝ → ℝ) (x t : ℝ) :
    truncExpansion p ε u x t = ∑ i ∈ Finset.range (p + 1), ε ^ i * u i x t := rfl

/-- If each mode $u_i$ ($0 \le i \le p$) is $C^r$ on $\mathbb{R}^2$, then the truncated expansion
`truncExpansion p ε u` is $C^r$ on $\mathbb{R}^2$. -/
theorem contDiff_truncExpansion {r : ℕ∞ω} (p : ℕ) (ε : ℝ) {u : ℕ → ℝ → ℝ → ℝ}
    (hu : ∀ i ≤ p, ContDiff ℝ r (Function.uncurry (u i))) :
    ContDiff ℝ r (Function.uncurry (truncExpansion p ε u)) := by
  change ContDiff ℝ r (fun q : ℝ × ℝ ↦ ∑ i ∈ Finset.range (p + 1), ε ^ i * Function.uncurry (u i) q)
  exact ContDiff.sum fun i hi ↦
    contDiff_const.mul (hu i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)))

/-- Partial derivatives commute with the truncated $\varepsilon$-expansion on $C^k$ modes. -/
theorem partialDeriv2D_truncExpansion {k : ℕ} (p : ℕ) (ε : ℝ) (α : ℕ × ℕ) {u : ℕ → ℝ → ℝ → ℝ}
    (hu : ∀ i ≤ p, ContDiff ℝ k (Function.uncurry (u i))) (hα : α.1 + α.2 ≤ k) (x t : ℝ) :
    partialDeriv2D α (truncExpansion p ε u) x t =
      ∑ i ∈ Finset.range (p + 1), ε ^ i * partialDeriv2D α (u i) x t := by
  rw [truncExpansion_def, partialDeriv2D_finset_sum (Finset.range (p + 1)) α
    (fun i y s ↦ ε ^ i * u i y s) (fun i hi ↦ contDiff_const.mul
      (hu i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)))) hα x t]
  exact Finset.sum_congr rfl fun i _ ↦ partialDeriv2D_const_mul α (ε ^ i) (u i) x t

/-- Evaluating a linear differential operator $\mathcal{D}$ on the truncated expansion expands
linearly across orders $0 \le i \le p$. -/
theorem LinearPDEOp.eval_truncExpansion {n : ℕ} (D : LinearPDEOp n) (p : ℕ) (ε : ℝ)
    {u : ℕ → ℝ → ℝ → ℝ} (hu : ∀ i ≤ p, ContDiff ℝ n (Function.uncurry (u i))) (x t : ℝ) :
    D.eval (truncExpansion p ε u) x t = ∑ i ∈ Finset.range (p + 1), ε ^ i * D.eval (u i) x t :=
  D.eval_linear_comb (Finset.range (p + 1)) (fun i ↦ ε ^ i) u
    (fun i hi ↦ hu i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))) x t

/-- Multi-index tuples $(k_0, \ldots, k_p) \in \mathbb{N}^{p+1}$ summing to $l$. -/
def pertMultiIndices (p l : ℕ) : Finset (Fin (p + 1) → ℕ) := Finset.piAntidiag Finset.univ l

@[simp, grind =] theorem mem_pertMultiIndices {p l : ℕ} {k : Fin (p + 1) → ℕ} :
    k ∈ pertMultiIndices p l ↔ ∑ i : Fin (p + 1), k i = l := by simp [pertMultiIndices]

/-- Multi-index tuples $(k_0, \ldots, k_p) \in \mathbb{N}^{p+1}$ summing to $l$ with weighted
order $\sum_{i=0}^p i k_i = w$. -/
def pertOrderIndices (p l w : ℕ) : Finset (Fin (p + 1) → ℕ) :=
  (pertMultiIndices p l).filter (fun k ↦ ∑ i : Fin (p + 1), (i : ℕ) * k i = w)

@[simp, grind =] theorem mem_pertOrderIndices {p l w : ℕ} {k : Fin (p + 1) → ℕ} :
    k ∈ pertOrderIndices p l w ↔
      (∑ i : Fin (p + 1), k i = l) ∧ (∑ i : Fin (p + 1), (i : ℕ) * k i = w) := by
  simp [pertOrderIndices]

/-- Factorial quotient representation $l! / \prod_{i=0}^p k_i!$ of the multinomial coefficient for
any $k$ with $\sum_{i=0}^p k_i = l$. -/
theorem nat_multinomial_univ_eq_div_prod_factorial {p l : ℕ} {k : Fin (p + 1) → ℕ}
    (hk : k ∈ pertMultiIndices p l) : (Nat.multinomial Finset.univ k : ℝ) =
      (l.factorial : ℝ) / ∏ i : Fin (p + 1), ((k i).factorial : ℝ) := by
  have hspec : ((∏ i : Fin (p + 1), (k i).factorial) * Nat.multinomial Finset.univ k : ℕ) =
      l.factorial := by simpa [mem_pertMultiIndices.mp hk] using Nat.multinomial_spec Finset.univ k
  have hcast : (∏ i : Fin (p + 1), ((k i).factorial : ℝ)) * (Nat.multinomial Finset.univ k : ℝ) =
      (l.factorial : ℝ) := by exact_mod_cast hspec
  have hpos : (0 : ℝ) < ∏ i : Fin (p + 1), ((k i).factorial : ℝ) :=
    Finset.prod_pos fun i _ ↦ Nat.cast_pos.mpr (Nat.factorial_pos (k i))
  exact eq_div_of_mul_eq hpos.ne' (by linarith)

/-- Perturbative forcing function $f_j(x, t)$ at order $j \ge 1$ in the linear hierarchy
$\mathcal{D} u_j = f_j$, defined using the full multinomial coefficient
$\binom{l}{k_0, k_1, \ldots, k_p} = l! / (k_0! k_1! \cdots k_p!)$. -/
def pertForcing (m p j : ℕ) (P : ℕ → ℝ) (u : ℕ → ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  - ∑ l ∈ Finset.range (m + 1), P l * ∑ k ∈ pertOrderIndices p l (j - 1),
      (Nat.multinomial Finset.univ k : ℝ) * ∏ i : Fin (p + 1), (u i x t) ^ (k i)

theorem pertForcing_def (m p j : ℕ) (P : ℕ → ℝ) (u : ℕ → ℝ → ℝ → ℝ) :
    pertForcing m p j P u = fun x t ↦ - ∑ l ∈ Finset.range (m + 1), P l *
      ∑ k ∈ pertOrderIndices p l (j - 1),
        (Nat.multinomial Finset.univ k : ℝ) * ∏ i : Fin (p + 1), (u i x t) ^ (k i) := rfl

@[grind =] theorem pertForcing_apply (m p j : ℕ) (P : ℕ → ℝ) (u : ℕ → ℝ → ℝ → ℝ) (x t : ℝ) :
    pertForcing m p j P u x t = - ∑ l ∈ Finset.range (m + 1), P l *
      ∑ k ∈ pertOrderIndices p l (j - 1),
        (Nat.multinomial Finset.univ k : ℝ) * ∏ i : Fin (p + 1), (u i x t) ^ (k i) := rfl

private lemma mem_pertOrderIndices_eq_zero_of_gt {p l w : ℕ} {k : Fin (p + 1) → ℕ}
    (hk : k ∈ pertOrderIndices p l w) {i : Fin (p + 1)} (hi : w < (i : ℕ)) : k i = 0 := by
  have hw := (mem_pertOrderIndices.mp hk).2; by_contra hne
  have hle := Finset.single_le_sum (f := fun r : Fin (p + 1) ↦ (r : ℕ) * k r)
    (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
  have hmul : (i : ℕ) ≤ (i : ℕ) * k i := by
    simpa using Nat.mul_le_mul_left (i : ℕ) (Nat.pos_of_ne_zero hne)
  omega

/-- Strict causality of the perturbative forcing hierarchy: for $j \ge 1$, $f_j(x, t)$ depends
exclusively on the lower-order modes $u_i(x, t)$ with $i < j$. -/
theorem pertForcing_congr_lt {m p j : ℕ} (hj : 1 ≤ j) (P : ℕ → ℝ)
    {u v : ℕ → ℝ → ℝ → ℝ} {x t : ℝ} (huv : ∀ i < j, u i x t = v i x t) :
    pertForcing m p j P u x t = pertForcing m p j P v x t := by
  simp only [pertForcing_apply, neg_inj]
  refine Finset.sum_congr rfl fun l _ ↦ congrArg (P l * ·) ?_
  refine Finset.sum_congr rfl fun k hk ↦ congrArg ((Nat.multinomial Finset.univ k : ℝ) * ·) ?_
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  by_cases hij : (i : ℕ) < j
  · rw [huv i hij]
  · have hk0 : k i = 0 := mem_pertOrderIndices_eq_zero_of_gt hk (by omega)
    rw [hk0, pow_zero, pow_zero]

/-- Truncation-order independence of the perturbative forcing terms: for $1 \le j \le p \le q$,
$f_j$ computed from the order-$p$ truncation equals $f_j$ computed from the order-$q$ truncation. -/
theorem pertForcing_indep_of_truncOrder {m p q j : ℕ} (hj : 1 ≤ j) (hjp : j ≤ p) (hpq : p ≤ q)
    (P : ℕ → ℝ) (u : ℕ → ℝ → ℝ → ℝ) (x t : ℝ) :
    pertForcing m p j P u x t = pertForcing m q j P u x t := by
  simp only [pertForcing_apply, neg_inj]
  refine Finset.sum_congr rfl fun l _ ↦ congrArg (P l * ·) ?_
  let kNat : (Fin (p + 1) → ℕ) → ℕ → ℕ := fun k r ↦ if h : r < p + 1 then k ⟨r, h⟩ else 0
  let extIdx : (Fin (p + 1) → ℕ) → (Fin (q + 1) → ℕ) := fun k i ↦ kNat k i
  let resIdx : (Fin (q + 1) → ℕ) → (Fin (p + 1) → ℕ) := fun k' i ↦ k' ⟨i, by omega⟩
  have hkNat_lt : ∀ (k : Fin (p + 1) → ℕ) {r : ℕ} (hr : r < p + 1), kNat k r = k ⟨r, hr⟩ :=
    fun _ _ hr ↦ dite_eq_left hr
  have hkNat_ge : ∀ (k : Fin (p + 1) → ℕ) {r : ℕ} (hr : ¬ r < p + 1), kNat k r = 0 :=
    fun _ _ hr ↦ dite_eq_right hr
  have hkNat_sum : ∀ (k : Fin (p + 1) → ℕ) (g : ℕ → ℕ → ℕ),
      (∀ r, g r 0 = 0) → ∑ i : Fin (q + 1), g i (extIdx k i) = ∑ i : Fin (p + 1), g i (k i) := by
    intro k g hg0; change ∑ i : Fin (q + 1), g i (kNat k i) = _
    rw [← Finset.sum_range (fun r ↦ g r (kNat k r)),
      ← Finset.sum_subset (Finset.range_mono (Nat.add_le_add_right hpq 1))
        (fun r _ hr ↦ by rw [hkNat_ge k (Finset.mem_range.not.mp hr), hg0 r]), Finset.sum_range]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [hkNat_lt k i.isLt]
  have hres_eq : ∀ k' ∈ pertOrderIndices q l (j - 1), extIdx (resIdx k') = k' := by
    intro k' hk'; ext i; by_cases hlt : (i : ℕ) < p + 1
    · exact hkNat_lt (resIdx k') hlt
    · exact (hkNat_ge (resIdx k') hlt).trans
        (mem_pertOrderIndices_eq_zero_of_gt hk' (by omega)).symm
  refine Finset.sum_nbij' extIdx resIdx ?_ ?_ (fun k _ ↦ funext fun i ↦ hkNat_lt k i.isLt)
    hres_eq ?_
  · intro k hk; rcases mem_pertOrderIndices.mp hk with ⟨hs, hw⟩
    exact mem_pertOrderIndices.mpr ⟨(hkNat_sum k (fun _ c ↦ c) (fun _ ↦ rfl)).trans hs,
      (hkNat_sum k (fun r c ↦ r * c) (fun _ ↦ Nat.mul_zero _)).trans hw⟩
  · intro k' hk'; rcases mem_pertOrderIndices.mp hk' with ⟨hs', hw'⟩
    have hext := hres_eq k' hk'
    exact mem_pertOrderIndices.mpr
      ⟨(hkNat_sum (resIdx k') (fun _ c ↦ c) (fun _ ↦ rfl)).symm.trans (by simpa [hext] using hs'),
        (hkNat_sum (resIdx k') (fun r c ↦ r * c) (fun _ ↦ Nat.mul_zero _)).symm.trans
          (by simpa [hext] using hw')⟩
  · intro k _
    have h1 := hkNat_sum k (fun _ c ↦ c) (fun _ ↦ rfl)
    have h2 : ∏ i : Fin (q + 1), (extIdx k i).factorial = ∏ i : Fin (p + 1), (k i).factorial := by
      change ∏ i : Fin (q + 1), (kNat k i).factorial = _
      rw [← Finset.prod_range (fun r ↦ (kNat k r).factorial),
        ← Finset.prod_subset (Finset.range_mono (Nat.add_le_add_right hpq 1))
          (fun r _ hr ↦ by rw [hkNat_ge k (Finset.mem_range.not.mp hr)]; rfl), Finset.prod_range]
      exact Finset.prod_congr rfl fun i _ ↦ by rw [hkNat_lt k i.isLt]
    have h3 : ∏ i : Fin (q + 1), (u i x t) ^ (extIdx k i) =
        ∏ i : Fin (p + 1), (u i x t) ^ (k i) := by
      change ∏ i : Fin (q + 1), (u i x t) ^ (kNat k i) = _
      rw [← Finset.prod_range (fun r ↦ (u r x t) ^ (kNat k r)),
        ← Finset.prod_subset (Finset.range_mono (Nat.add_le_add_right hpq 1))
          (fun r _ hr ↦ by rw [hkNat_ge k (Finset.mem_range.not.mp hr), pow_zero]),
        Finset.prod_range]
      exact Finset.prod_congr rfl fun i _ ↦ by rw [hkNat_lt k i.isLt]
    simp only [Nat.multinomial, h1, h2, h3]

/-- Explicit first-order forcing identity $f_1(x, t) = -P(u_0(x, t))$. -/
theorem pertForcing_one (m p : ℕ) (P : ℕ → ℝ) (u : ℕ → ℝ → ℝ → ℝ) (x t : ℝ) :
    pertForcing m p 1 P u x t = -polyPerturbation m P (u 0 x t) := by
  simp only [pertForcing_apply, polyPerturbation_apply, neg_inj]
  refine Finset.sum_congr rfl fun l _ ↦ congrArg (P l * ·) ?_
  have hset : pertOrderIndices p l 0 = {Pi.single (0 : Fin (p + 1)) l} := by
    ext k; rw [mem_pertOrderIndices, Finset.mem_singleton]; constructor
    · rintro ⟨hsum, hw⟩
      have hzero : ∀ i : Fin (p + 1), i ≠ 0 → k i = 0 := fun i hi ↦
        mem_pertOrderIndices_eq_zero_of_gt (mem_pertOrderIndices.mpr ⟨hsum, hw⟩)
          (Nat.pos_of_ne_zero (Fin.val_ne_of_ne hi))
      have hk0 : k 0 = l := by
        rw [← hsum, Finset.sum_eq_single 0 (fun i _ hi ↦ hzero i hi) (by simp)]
      ext i; by_cases hi : i = 0
      · subst hi; simp [hk0]
      · simp [Pi.single_eq_of_ne hi, hzero i hi]
    · rintro rfl; refine ⟨by simp, Finset.sum_eq_zero fun i _ ↦ ?_⟩
      by_cases hi : i = 0
      · subst hi; simp
      · simp [Pi.single_eq_of_ne hi]
  rw [show (1 - 1 : ℕ) = 0 from rfl, hset, Finset.sum_singleton, Nat.multinomial_single,
    Nat.cast_one, one_mul, Finset.prod_eq_single (0 : Fin (p + 1))
      (fun i _ hi ↦ by simp [Pi.single_eq_of_ne hi]) (by simp)]
  simp

/-- Explicit second-order forcing identity
$f_2(x, t) = -\left(\sum_{l=0}^m P_l \, l \, u_0(x, t)^{l-1}\right) u_1(x, t)$ for $p \ge 1$. -/
theorem pertForcing_two {m p : ℕ} (hp : 1 ≤ p) (P : ℕ → ℝ) (u : ℕ → ℝ → ℝ → ℝ) (x t : ℝ) :
    pertForcing m p 2 P u x t =
      -(∑ l ∈ Finset.range (m + 1), P l * (l : ℝ) * (u 0 x t) ^ (l - 1)) * u 1 x t := by
  rw [pertForcing_apply, neg_mul, neg_inj, Finset.sum_mul]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  cases l with
  | zero =>
    have hempty : pertOrderIndices p 0 1 = ∅ := by
      ext k; simp only [mem_pertOrderIndices, Finset.notMem_empty, iff_false, not_and]; intro hsum
      have hk0 : ∀ i : Fin (p + 1), k i = 0 := fun i ↦ Nat.eq_zero_of_le_zero
        ((Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)).trans hsum.le)
      simp [hk0]
    simp [hempty]
  | succ l =>
    let idx1 : Fin (p + 1) := ⟨1, by omega⟩
    have hne10 : idx1 ≠ 0 := fun h ↦ absurd (congrArg Fin.val h) (by simp [idx1])
    let k1 : Fin (p + 1) → ℕ := fun i ↦ if i = 0 then l else if i = idx1 then 1 else 0
    have hout : ∀ i : Fin (p + 1), i ∉ ({0, idx1} : Finset (Fin (p + 1))) → 1 < (i : ℕ) := by
      intro i hi; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
      have h0 : (i : ℕ) ≠ 0 := fun h ↦ hi.1 (Fin.ext h)
      have h1 : (i : ℕ) ≠ 1 := fun h ↦ hi.2 (Fin.ext h); omega
    have hk1_out : ∀ i : Fin (p + 1), i ∉ ({0, idx1} : Finset (Fin (p + 1))) → k1 i = 0 := by
      intro i hi; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
      simp [k1, hi.1, hi.2]
    have hset : pertOrderIndices p (l + 1) 1 = {k1} := by
      ext k; rw [mem_pertOrderIndices, Finset.mem_singleton]; constructor
      · rintro ⟨hsum, hw⟩
        have hgt : ∀ i : Fin (p + 1), 1 < (i : ℕ) → k i = 0 :=
          fun i hi ↦ mem_pertOrderIndices_eq_zero_of_gt (mem_pertOrderIndices.mpr ⟨hsum, hw⟩) hi
        have hw' : ∑ i ∈ ({0, idx1} : Finset (Fin (p + 1))), (i : ℕ) * k i = 1 := by
          rw [Finset.sum_subset (Finset.subset_univ _)
            (fun i _ hi ↦ by rw [hgt i (hout i hi), mul_zero]), hw]
        rw [Finset.sum_pair hne10.symm] at hw'
        have hk_idx1 : k idx1 = 1 := by simpa [idx1] using hw'
        have hs' : ∑ i ∈ ({0, idx1} : Finset (Fin (p + 1))), k i = l + 1 := by
          rw [Finset.sum_subset (Finset.subset_univ _) (fun i _ hi ↦ hgt i (hout i hi)), hsum]
        rw [Finset.sum_pair hne10.symm, hk_idx1] at hs'
        ext i; by_cases hi0 : i = 0
        · subst hi0; simp [k1]; omega
        · by_cases hi1 : i = idx1
          · subst hi1; simp [k1, hi0, hk_idx1]
          · simp [k1, hi0, hi1, hgt i (hout i (by simp [hi0, hi1]))]
      · rintro rfl; refine ⟨?_, ?_⟩
        · rw [← Finset.sum_subset (Finset.subset_univ _) (fun i _ hi ↦ hk1_out i hi),
            Finset.sum_pair hne10.symm]; simp [k1, hne10]
        · rw [← Finset.sum_subset (Finset.subset_univ _)
            (fun i _ hi ↦ by rw [hk1_out i hi, mul_zero]), Finset.sum_pair hne10.symm]
          simp [k1, hne10, idx1]
    have hmult : Nat.multinomial Finset.univ k1 = l + 1 := by
      have hk1_mem : k1 ∈ pertMultiIndices p (l + 1) :=
        (Finset.mem_filter.mp (by rw [hset]; simp : k1 ∈ pertOrderIndices p (l + 1) 1)).1
      have hspec : (∏ i : Fin (p + 1), (k1 i).factorial) * Nat.multinomial Finset.univ k1 =
          (l + 1).factorial := by
        simpa [mem_pertMultiIndices.mp hk1_mem] using Nat.multinomial_spec Finset.univ k1
      have hprod : ∏ i : Fin (p + 1), (k1 i).factorial = l.factorial := by
        rw [← Finset.prod_subset (Finset.subset_univ _)
          (fun i _ hi ↦ by rw [hk1_out i hi]; rfl), Finset.prod_pair hne10.symm]; simp [k1, hne10]
      rw [hprod, Nat.factorial_succ, mul_comm (l + 1) l.factorial] at hspec
      exact Nat.eq_of_mul_eq_mul_left (Nat.factorial_pos l) hspec
    have hprod_u : ∏ i : Fin (p + 1), (u i x t) ^ (k1 i) = (u 0 x t) ^ l * u 1 x t := by
      rw [← Finset.prod_subset (Finset.subset_univ _)
        (fun i _ hi ↦ by rw [hk1_out i hi]; rfl), Finset.prod_pair hne10.symm]
      simp [k1, hne10, idx1]
    rw [show (2 - 1 : ℕ) = 1 from rfl, hset, Finset.sum_singleton, hmult, hprod_u]
    simp only [Nat.add_sub_cancel]; ring

/-! #### Printed multinomial denominator discrepancy (Erratum 1) -/

/-- Printed multinomial ratio $l! / \prod_{i=1}^p k_i!$ omitting $k_0!$ from the denominator. -/
def printedMultinomialCoeff (p l : ℕ) (k : Fin (p + 1) → ℕ) : ℝ :=
  (l.factorial : ℝ) / ∏ i ∈ Finset.univ.erase 0, ((k i).factorial : ℝ)

/-- Printed forcing formula obtained by substituting `printedMultinomialCoeff` in place of
`Nat.multinomial Finset.univ k`. -/
def printedPertForcing (m p j : ℕ) (P : ℕ → ℝ) (u : ℕ → ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  - ∑ l ∈ Finset.range (m + 1), P l * ∑ k ∈ pertOrderIndices p l (j - 1),
      printedMultinomialCoeff p l k * ∏ i : Fin (p + 1), (u i x t) ^ (k i)

/-- On every multi-index $k$ with $\sum_{i=0}^p k_i = l$, the printed ratio equals $k_0!$ times the
true multinomial coefficient. -/
theorem printedMultinomialCoeff_eq_mul_multinomial {p l : ℕ} {k : Fin (p + 1) → ℕ}
    (hk : k ∈ pertMultiIndices p l) :
    printedMultinomialCoeff p l k =
      ((k 0).factorial : ℝ) * (Nat.multinomial Finset.univ k : ℝ) := by
  rw [printedMultinomialCoeff, nat_multinomial_univ_eq_div_prod_factorial hk]
  have hprod := (Finset.mul_prod_erase Finset.univ
    (fun i : Fin (p + 1) ↦ ((k i).factorial : ℝ)) (Finset.mem_univ 0)).symm
  have hk0_ne : ((k 0).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (k 0))
  rw [hprod, ← mul_div_assoc, mul_div_mul_left _ _ hk0_ne]

/-- Counterexample satisfying all standing perturbation bounds (`IsAbsBoundedPerturbationSpec`)
for the KPP--Fisher quadratic nonlinearity $P(z) = -z + z^2$ ($m = 2$, $\varepsilon = 1/2$,
$p = 1$, $u_0 \equiv 1/2$, $u_1 \equiv 0$): omitting $k_0!$ causes the printed polynomial
expansion to evaluate to $0$ instead of $-1/8$, and causes the first-order forcing to evaluate to
$0$ instead of $1/4$. -/
theorem erratum_multinomial_missing_k0_factorial :
    let P : ℕ → ℝ := fun l ↦ if l = 1 then -1 else if l = 2 then 1 else 0
    let ε : ℝ := 1 / 2
    let u : ℕ → ℝ → ℝ → ℝ := fun i _ _ ↦ if i = 0 then 1 / 2 else 0
    IsAbsBoundedPerturbationSpec 2 P ε ∧
      (ε * ∑ l ∈ Finset.range 3, P l * ∑ k ∈ pertMultiIndices 1 l, printedMultinomialCoeff 1 l k *
            ε ^ (∑ i : Fin 2, (i : ℕ) * k i) * ∏ i : Fin 2, (u i 0 0) ^ (k i) = 0 ∧
        ε * polyPerturbation 2 P (truncExpansion 1 ε u 0 0) = -1 / 8) ∧
      (printedPertForcing 2 1 1 P u 0 0 = 0 ∧ pertForcing 2 1 1 P u 0 0 = 1 / 4) := by
  dsimp only
  let P : ℕ → ℝ := fun l ↦ if l = 1 then -1 else if l = 2 then 1 else 0
  let ε : ℝ := 1 / 2
  let u : ℕ → ℝ → ℝ → ℝ := fun i _ _ ↦ if i = 0 then 1 / 2 else 0
  have hspec : IsAbsBoundedPerturbationSpec 2 P ε := by
    rw [isAbsBoundedPerturbationSpec_iff]; refine ⟨fun l hl ↦ ?_, by norm_num [ε]⟩
    rcases l with _ | _ | _ | l
    · norm_num [P]
    · norm_num [P]
    · norm_num [P]
    · omega
  have hinner_exp : ∀ l : ℕ, ∑ k ∈ pertMultiIndices 1 l,
      printedMultinomialCoeff 1 l k * ε ^ (∑ i : Fin 2, (i : ℕ) * k i) *
        ∏ i : Fin 2, (u i 0 0) ^ (k i) = (l.factorial : ℝ) * (1 / 2 : ℝ) ^ l := fun l ↦ by
    rw [Finset.sum_eq_single (Pi.single (0 : Fin 2) l)]
    · rw [printedMultinomialCoeff_eq_mul_multinomial (by simp), Nat.multinomial_single]
      simp [Fin.prod_univ_two, Fin.sum_univ_two, u]
    · intro k hk hne
      have hk1_ne : k 1 ≠ 0 := fun hk1 ↦ hne (by
        have hsum : k 0 + k 1 = l := by simpa [Fin.sum_univ_two] using mem_pertMultiIndices.mp hk
        ext i; fin_cases i
        · simp; omega
        · simp [hk1])
      rw [Fin.prod_univ_two]; simp [u, zero_pow hk1_ne]
    · intro hnot; exact absurd (mem_pertMultiIndices.mpr (by simp)) hnot
  have htrunc : truncExpansion 1 ε u 0 0 = 1 / 2 := by simp [truncExpansion, u]
  have hpoly : ε * polyPerturbation 2 P (truncExpansion 1 ε u 0 0) = -1 / 8 := by
    rw [htrunc]; simp [polyPerturbation, Finset.sum_range_succ, P, ε]; norm_num
  have hprinted_sum : ε * ∑ l ∈ Finset.range 3, P l * ∑ k ∈ pertMultiIndices 1 l,
      printedMultinomialCoeff 1 l k * ε ^ (∑ i : Fin 2, (i : ℕ) * k i) *
        ∏ i : Fin 2, (u i 0 0) ^ (k i) = 0 := by
    simp only [hinner_exp, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, P, ε]
    norm_num
  have hforce_true : pertForcing 2 1 1 P u 0 0 = 1 / 4 := by
    rw [pertForcing_one]; simp [polyPerturbation, Finset.sum_range_succ, P, u]; norm_num
  have hforce_printed : printedPertForcing 2 1 1 P u 0 0 = 0 := by
    have hinner1 : ∀ l : ℕ, ∑ k ∈ pertOrderIndices 1 l 0,
        printedMultinomialCoeff 1 l k * ∏ i : Fin 2, (u i 0 0) ^ (k i) =
        (l.factorial : ℝ) * (1 / 2 : ℝ) ^ l := fun l ↦ by
      rw [Finset.sum_eq_single (Pi.single (0 : Fin 2) l)]
      · rw [printedMultinomialCoeff_eq_mul_multinomial (by simp), Nat.multinomial_single]
        simp [Fin.prod_univ_two, u]
      · intro k hk hne
        have hk1 : k 1 = 0 := mem_pertOrderIndices_eq_zero_of_gt hk (by decide)
        exfalso; apply hne
        have hsum : k 0 + k 1 = l := by
          simpa [Fin.sum_univ_two] using (mem_pertOrderIndices.mp hk).1
        ext i; fin_cases i
        · simp; omega
        · simp [hk1]
      · intro hnot; exfalso; apply hnot; rw [mem_pertOrderIndices]; simp [Fin.sum_univ_two]
    simp only [printedPertForcing, show (1 - 1 : ℕ) = 0 from rfl, hinner1,
      Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, P]
    norm_num
  exact ⟨hspec, ⟨hprinted_sum, hpoly⟩, ⟨hforce_printed, hforce_true⟩⟩

/-! #### Exact polynomial-in-`ε` decomposition and residual theorems -/

private lemma pow_trunc_sum_eq_multinomial (p l : ℕ) (ε : ℝ) (a : ℕ → ℝ) :
    (∑ i ∈ Finset.range (p + 1), ε ^ i * a i) ^ l = ∑ k ∈ pertMultiIndices p l,
      (Nat.multinomial Finset.univ k : ℝ) * ε ^ (∑ i : Fin (p + 1), (i : ℕ) * k i) *
        ∏ i : Fin (p + 1), (a i) ^ (k i) := by
  have hfin : ∑ i ∈ Finset.range (p + 1), ε ^ i * a i = ∑ i : Fin (p + 1), ε ^ (i : ℕ) * a i :=
    Finset.sum_range (fun i ↦ ε ^ i * a i)
  rw [hfin, Finset.sum_pow_eq_sum_piAntidiag Finset.univ (fun i : Fin (p + 1) ↦ ε ^ (i : ℕ) * a i)]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hprod : ∏ i : Fin (p + 1), (ε ^ (i : ℕ) * a i) ^ (k i) =
      ε ^ (∑ i : Fin (p + 1), (i : ℕ) * k i) * ∏ i : Fin (p + 1), (a i) ^ (k i) := by
    have hfun : (fun i : Fin (p + 1) ↦ (ε ^ (i : ℕ) * a i) ^ (k i)) =
        fun i : Fin (p + 1) ↦ ε ^ ((i : ℕ) * k i) * (a i) ^ (k i) := by
      ext i; rw [mul_pow, ← pow_mul]
    rw [hfun, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  rw [hprod, mul_assoc]

/-- Exact multinomial expansion of $P(u^{[p]}(x, t))$ in powers of $\varepsilon$. -/
theorem polyPerturbation_truncExpansion_eq (m p : ℕ) (P : ℕ → ℝ) (ε : ℝ)
    (u : ℕ → ℝ → ℝ → ℝ) (x t : ℝ) :
    polyPerturbation m P (truncExpansion p ε u x t) = ∑ l ∈ Finset.range (m + 1), P l *
      ∑ k ∈ pertMultiIndices p l, (Nat.multinomial Finset.univ k : ℝ) *
        ε ^ (∑ i : Fin (p + 1), (i : ℕ) * k i) * ∏ i : Fin (p + 1), (u i x t) ^ (k i) := by
  simp only [polyPerturbation_apply, truncExpansion_apply]
  exact Finset.sum_congr rfl fun l _ ↦
    congrArg (P l * ·) (pow_trunc_sum_eq_multinomial p l ε (fun i ↦ u i x t))

/-- Remainder polynomial $R_p(\varepsilon) \in \mathbb{R}[X]$ collecting all nonlinear multinomial
contributions of order $\varepsilon^{p+1}$ and higher, after factoring out $\varepsilon^{p+1}$. -/
def pertRemainderPoly (m p : ℕ) (P : ℕ → ℝ) (u : ℕ → ℝ → ℝ → ℝ) (x t : ℝ) : Polynomial ℝ :=
  ∑ l ∈ Finset.range (m + 1), Polynomial.C (P l) *
    ∑ k ∈ (pertMultiIndices p l).filter (fun k ↦ p ≤ ∑ i : Fin (p + 1), (i : ℕ) * k i),
      Polynomial.C ((Nat.multinomial Finset.univ k : ℝ) *
        ∏ i : Fin (p + 1), (u i x t) ^ (k i)) *
        Polynomial.X ^ ((∑ i : Fin (p + 1), (i : ℕ) * k i) - p)

theorem pertRemainderPoly_def (m p : ℕ) (P : ℕ → ℝ) (u : ℕ → ℝ → ℝ → ℝ) (x t : ℝ) :
    pertRemainderPoly m p P u x t =
      ∑ l ∈ Finset.range (m + 1), Polynomial.C (P l) *
        ∑ k ∈ (pertMultiIndices p l).filter (fun k ↦ p ≤ ∑ i : Fin (p + 1), (i : ℕ) * k i),
          Polynomial.C ((Nat.multinomial Finset.univ k : ℝ) *
            ∏ i : Fin (p + 1), (u i x t) ^ (k i)) *
            Polynomial.X ^ ((∑ i : Fin (p + 1), (i : ℕ) * k i) - p) := rfl

private lemma range_succ_eq_insert_zero_Icc (p : ℕ) :
    Finset.range (p + 1) = insert 0 (Finset.Icc 1 p) := by
  ext j; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega

private lemma sum_weight_split {ι α : Type*} (S : Finset ι) (T : ι → Finset α) (p : ℕ)
    (c : ι → ℝ) (wt : α → ℕ) (term : α → ℝ) (ε : ℝ) :
    ε * ∑ d ∈ S, c d * ∑ a ∈ T d, ε ^ (wt a) * term a =
      (∑ j ∈ Finset.Icc 1 p, ε ^ j *
          ∑ d ∈ S, c d * ∑ a ∈ (T d).filter (fun a ↦ wt a = j - 1), term a) +
        ε ^ (p + 1) * ∑ d ∈ S, c d *
          ∑ a ∈ (T d).filter (fun a ↦ p ≤ wt a), term a * ε ^ (wt a - p) := by
  have hlow : ∑ j ∈ Finset.Icc 1 p, ε ^ j *
      ∑ d ∈ S, c d * ∑ a ∈ (T d).filter (fun a ↦ wt a = j - 1), term a =
      ∑ d ∈ S, c d * ∑ a ∈ (T d).filter (fun a ↦ wt a < p), ε ^ (wt a + 1) * term a := by
    have hpull : ∀ j ∈ Finset.Icc 1 p,
        ε ^ j * ∑ d ∈ S, c d * ∑ a ∈ (T d).filter (fun a ↦ wt a = j - 1), term a =
          ∑ d ∈ S, c d * ∑ a ∈ (T d).filter (fun a ↦ wt a = j - 1), ε ^ j * term a := fun j _ ↦ by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun d _ ↦ ?_
      rw [← mul_assoc, mul_comm (ε ^ j) (c d), mul_assoc, Finset.mul_sum]
    rw [Finset.sum_congr rfl hpull, Finset.sum_comm]; refine Finset.sum_congr rfl fun d _ ↦ ?_
    rw [← Finset.mul_sum]; congr 1
    have hbij : ∑ j ∈ Finset.Icc 1 p, ∑ a ∈ (T d).filter (fun a ↦ wt a = j - 1), ε ^ j * term a =
        ∑ w ∈ Finset.range p, ∑ a ∈ (T d).filter (fun a ↦ wt a = w), ε ^ (w + 1) * term a :=
      Finset.sum_nbij' (fun j ↦ j - 1) (fun w ↦ w + 1)
        (fun j hj ↦ by simp only [Finset.mem_Icc] at hj; simp only [Finset.mem_range]; omega)
        (fun w hw ↦ by simp only [Finset.mem_range] at hw; simp only [Finset.mem_Icc]; omega)
        (fun j hj ↦ by simp only [Finset.mem_Icc] at hj; omega)
        (fun _ _ ↦ by omega)
        (fun j hj ↦ by simp only [Finset.mem_Icc] at hj; rw [show j - 1 + 1 = j by omega])
    rw [hbij, ← Finset.sum_fiberwise_of_maps_to
      (s := (T d).filter (fun a ↦ wt a < p)) (t := Finset.range p) (g := wt)
      (fun a ha ↦ Finset.mem_range.mpr (Finset.mem_filter.mp ha).2)
      (fun a ↦ ε ^ (wt a + 1) * term a)]
    refine Finset.sum_congr rfl fun w hw ↦ ?_
    have hflt : ((T d).filter (fun a ↦ wt a < p)).filter (fun a ↦ wt a = w) =
        (T d).filter (fun a ↦ wt a = w) := by
      ext a; simp only [Finset.mem_filter]; have := Finset.mem_range.mp hw; grind
    rw [hflt]; exact Finset.sum_congr rfl fun a ha ↦ by rw [(Finset.mem_filter.mp ha).2]
  have hhigh : ε ^ (p + 1) * ∑ d ∈ S, c d *
      ∑ a ∈ (T d).filter (fun a ↦ p ≤ wt a), term a * ε ^ (wt a - p) =
      ∑ d ∈ S, c d * ∑ a ∈ (T d).filter (fun a ↦ p ≤ wt a), ε ^ (wt a + 1) * term a := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun d _ ↦ ?_
    rw [← mul_assoc, mul_comm (ε ^ (p + 1)) (c d), mul_assoc]
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a ha ↦ ?_
    have hpa : p ≤ wt a := (Finset.mem_filter.mp ha).2
    have hpow : ε ^ (p + 1) * ε ^ (wt a - p) = ε ^ (wt a + 1) := by
      rw [← pow_add]; congr 1; omega
    calc
      ε ^ (p + 1) * (term a * ε ^ (wt a - p))
        = (ε ^ (p + 1) * ε ^ (wt a - p)) * term a := by ring
      _ = ε ^ (wt a + 1) * term a := by rw [hpow]
  rw [hlow, hhigh, ← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  rw [← mul_add, ← mul_assoc, mul_comm ε (c d), mul_assoc, Finset.mul_sum]; congr 1
  have hpart := (Finset.sum_filter_add_sum_filter_not (s := T d)
    (p := fun a : α ↦ wt a < p) (f := fun a : α ↦ ε ^ (wt a + 1) * term a)).symm
  have hnot : (T d).filter (fun a : α ↦ ¬ wt a < p) = (T d).filter (fun a : α ↦ p ≤ wt a) := by
    ext a; simp [not_lt]
  rw [hnot] at hpart
  exact (Finset.sum_congr rfl fun a _ ↦ by rw [pow_succ']; ring).trans hpart

/-- Exact polynomial-in-$\varepsilon$ identity decomposing the nonlinear PDE residual of the
order-$p$ truncated expansion into the zeroth-order linear residual, the linear hierarchy residuals
at orders $1 \le j \le p$, and the higher-order remainder $\varepsilon^{p+1} R_p(\varepsilon)$. -/
theorem nonlinearPDEResidual_truncExpansion_eq {n : ℕ} (D : LinearPDEOp n) (m p : ℕ)
    (P : ℕ → ℝ) (ε : ℝ) (f : ℝ → ℝ → ℝ) {u : ℕ → ℝ → ℝ → ℝ}
    (hu : ∀ i ≤ p, ContDiff ℝ n (Function.uncurry (u i))) (x t : ℝ) :
    nonlinearPDEResidual D m P ε f (truncExpansion p ε u) x t =
      (D.eval (u 0) x t - f x t) +
        (∑ j ∈ Finset.Icc 1 p, ε ^ j * (D.eval (u j) x t - pertForcing m p j P u x t)) +
        ε ^ (p + 1) * (pertRemainderPoly m p P u x t).eval ε := by
  rw [nonlinearPDEResidual_apply, D.eval_truncExpansion p ε hu x t,
    polyPerturbation_truncExpansion_eq, range_succ_eq_insert_zero_Icc p,
    Finset.sum_insert (by simp)]
  simp only [pow_zero, one_mul]
  have hnl : ε * ∑ l ∈ Finset.range (m + 1), P l * ∑ k ∈ pertMultiIndices p l,
        (Nat.multinomial Finset.univ k : ℝ) * ε ^ (∑ i : Fin (p + 1), (i : ℕ) * k i) *
          ∏ i : Fin (p + 1), (u i x t) ^ (k i) =
      (∑ j ∈ Finset.Icc 1 p, ε ^ j * (-pertForcing m p j P u x t)) +
        ε ^ (p + 1) * (pertRemainderPoly m p P u x t).eval ε := by
    have hsplit := sum_weight_split (Finset.range (m + 1)) (pertMultiIndices p) p P
      (fun k ↦ ∑ i : Fin (p + 1), (i : ℕ) * k i)
      (fun k ↦ (Nat.multinomial Finset.univ k : ℝ) * ∏ i : Fin (p + 1), (u i x t) ^ (k i)) ε
    have hrew_lhs : (∑ l ∈ Finset.range (m + 1), P l * ∑ k ∈ pertMultiIndices p l,
          (Nat.multinomial Finset.univ k : ℝ) * ε ^ (∑ i : Fin (p + 1), (i : ℕ) * k i) *
            ∏ i : Fin (p + 1), (u i x t) ^ (k i)) =
        ∑ l ∈ Finset.range (m + 1), P l * ∑ k ∈ pertMultiIndices p l,
          ε ^ (∑ i : Fin (p + 1), (i : ℕ) * k i) *
            ((Nat.multinomial Finset.univ k : ℝ) * ∏ i : Fin (p + 1), (u i x t) ^ (k i)) :=
      Finset.sum_congr rfl fun l _ ↦ congrArg (P l * ·) (Finset.sum_congr rfl fun _ _ ↦ by ring)
    have hrew_rem : (pertRemainderPoly m p P u x t).eval ε = ∑ l ∈ Finset.range (m + 1), P l *
        ∑ k ∈ (pertMultiIndices p l).filter (fun k ↦ p ≤ ∑ i : Fin (p + 1), (i : ℕ) * k i),
          ((Nat.multinomial Finset.univ k : ℝ) * ∏ i : Fin (p + 1), (u i x t) ^ (k i)) *
            ε ^ ((∑ i : Fin (p + 1), (i : ℕ) * k i) - p) := by
      unfold pertRemainderPoly; rw [Polynomial.eval_finsetSum]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_finsetSum]
      refine congrArg (P l * ·) (Finset.sum_congr rfl fun _ _ ↦ ?_)
      rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
    rw [hrew_lhs, hsplit, hrew_rem]
    congr 1; refine Finset.sum_congr rfl fun _ _ ↦ ?_; rw [pertForcing_apply, neg_neg]; rfl
  rw [hnl]
  have hcomb : (∑ j ∈ Finset.Icc 1 p, ε ^ j * D.eval (u j) x t) +
      (∑ j ∈ Finset.Icc 1 p, ε ^ j * (-pertForcing m p j P u x t)) =
      ∑ j ∈ Finset.Icc 1 p, ε ^ j * (D.eval (u j) x t - pertForcing m p j P u x t) := by
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  linarith

/-- Classical solution predicate for the order-$p$ perturbative linear PDE hierarchy on a
space-time set $\Omega \subseteq \mathbb{R}^2$: each mode $u_i$ ($0 \le i \le p$) is $C^n$,
$\mathcal{D} u_0 = f$ on $\Omega$, and $\mathcal{D} u_j = f_j$ on $\Omega$ for $1 \le j \le p$. -/
def IsPerturbativeHierarchySol {n : ℕ} (D : LinearPDEOp n) (m p : ℕ) (P : ℕ → ℝ)
    (f : ℝ → ℝ → ℝ) (u : ℕ → ℝ → ℝ → ℝ) (Ω : Set (ℝ × ℝ)) : Prop :=
  (∀ i ≤ p, ContDiff ℝ n (Function.uncurry (u i))) ∧
    (∀ x t, (x, t) ∈ Ω → D.eval (u 0) x t = f x t) ∧
    (∀ j, 1 ≤ j → j ≤ p → ∀ x t, (x, t) ∈ Ω → D.eval (u j) x t = pertForcing m p j P u x t)

theorem isPerturbativeHierarchySol_def {n : ℕ} (D : LinearPDEOp n) (m p : ℕ) (P : ℕ → ℝ)
    (f : ℝ → ℝ → ℝ) (u : ℕ → ℝ → ℝ → ℝ) (Ω : Set (ℝ × ℝ)) :
    IsPerturbativeHierarchySol D m p P f u Ω = ((∀ i ≤ p, ContDiff ℝ n (Function.uncurry (u i))) ∧
      (∀ x t, (x, t) ∈ Ω → D.eval (u 0) x t = f x t) ∧
      (∀ j, 1 ≤ j → j ≤ p → ∀ x t, (x, t) ∈ Ω →
        D.eval (u j) x t = pertForcing m p j P u x t)) := rfl

@[simp, grind =] theorem isPerturbativeHierarchySol_iff {n : ℕ} {D : LinearPDEOp n} {m p : ℕ}
    {P : ℕ → ℝ} {f : ℝ → ℝ → ℝ} {u : ℕ → ℝ → ℝ → ℝ} {Ω : Set (ℝ × ℝ)} :
    IsPerturbativeHierarchySol D m p P f u Ω ↔ (∀ i ≤ p, ContDiff ℝ n (Function.uncurry (u i))) ∧
      (∀ x t, (x, t) ∈ Ω → D.eval (u 0) x t = f x t) ∧
      (∀ j, 1 ≤ j → j ≤ p → ∀ x t, (x, t) ∈ Ω →
        D.eval (u j) x t = pertForcing m p j P u x t) := Iff.rfl

/-- Pointwise equivalence: for $C^n$ modes $(u_0, \ldots, u_p)$, the linear PDE hierarchy holds at
$(x, t)$ up to order $p$ if and only if the nonlinear PDE residual of the truncated expansion is
divisible by $\varepsilon^{p+1}$ as a polynomial in $\varepsilon$. -/
theorem hierarchy_eq_at_iff_exists_poly_residual {n : ℕ} (D : LinearPDEOp n) (m p : ℕ)
    (P : ℕ → ℝ) (f : ℝ → ℝ → ℝ) {u : ℕ → ℝ → ℝ → ℝ}
    (hu : ∀ i ≤ p, ContDiff ℝ n (Function.uncurry (u i))) (x t : ℝ) :
    (D.eval (u 0) x t = f x t ∧
        ∀ j, 1 ≤ j → j ≤ p → D.eval (u j) x t = pertForcing m p j P u x t) ↔
      ∃ Q : Polynomial ℝ, ∀ ε : ℝ,
        nonlinearPDEResidual D m P ε f (truncExpansion p ε u) x t = ε ^ (p + 1) * Q.eval ε := by
  constructor
  · rintro ⟨h0, hj⟩
    refine ⟨pertRemainderPoly m p P u x t, fun ε ↦ ?_⟩
    rw [nonlinearPDEResidual_truncExpansion_eq D m p P ε f hu x t, h0, sub_self, zero_add]
    have hsum0 : ∑ j ∈ Finset.Icc 1 p, ε ^ j * (D.eval (u j) x t - pertForcing m p j P u x t) =
        0 := Finset.sum_eq_zero fun j hj_mem ↦ by
      rcases Finset.mem_Icc.mp hj_mem with ⟨hj1, hjp⟩
      rw [hj j hj1 hjp, sub_self, mul_zero]
    rw [hsum0, zero_add]
  · rintro ⟨Q, hQ⟩
    let d : ℕ → ℝ := fun j ↦ D.eval (u j) x t - pertForcing m p j P u x t
    let L : Polynomial ℝ :=
      Polynomial.C (D.eval (u 0) x t - f x t) +
        ∑ j ∈ Finset.Icc 1 p, Polynomial.C (d j) * Polynomial.X ^ j
    have hpoly_eq : L + Polynomial.X ^ (p + 1) * pertRemainderPoly m p P u x t =
        Polynomial.X ^ (p + 1) * Q := by
      apply Polynomial.funext; intro ε
      have h1 := nonlinearPDEResidual_truncExpansion_eq D m p P ε f hu x t
      rw [hQ ε] at h1
      have heval : L.eval ε = (D.eval (u 0) x t - f x t) + ∑ j ∈ Finset.Icc 1 p, ε ^ j * d j := by
        unfold L; rw [Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_finsetSum]; congr 1
        refine Finset.sum_congr rfl fun _ _ ↦ ?_
        rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
          mul_comm]
      rw [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X,
        Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, heval]
      linarith
    have hL_coeff : ∀ j ≤ p, L.coeff j = 0 := fun j hjp ↦ by
      have hc := congrArg (fun R : Polynomial ℝ ↦ R.coeff j) hpoly_eq
      rw [Polynomial.coeff_add, Polynomial.coeff_X_pow_mul', Polynomial.coeff_X_pow_mul',
        ite_eq_right (by omega), ite_eq_right (by omega), add_zero] at hc; exact hc
    constructor
    · have h0 := hL_coeff 0 (Nat.zero_le p)
      rw [Polynomial.coeff_add, Polynomial.coeff_C_zero, Polynomial.finsetSum_coeff] at h0
      have hsum0 : ∑ i ∈ Finset.Icc 1 p, (Polynomial.C (d i) * Polynomial.X ^ i).coeff 0 = 0 :=
        Finset.sum_eq_zero fun i hi ↦ by
          have hne : 0 ≠ i := by have := (Finset.mem_Icc.mp hi).1; omega
          rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, ite_eq_right hne, mul_zero]
      rw [hsum0, add_zero] at h0; exact sub_eq_zero.mp h0
    · intro j hj1 hjp; have hjc := hL_coeff j hjp
      rw [Polynomial.coeff_add, Polynomial.coeff_C, ite_eq_right (by omega), zero_add,
        Polynomial.finsetSum_coeff, Finset.sum_eq_single j
          (fun i _ hij ↦ by
            rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, ite_eq_right hij.symm, mul_zero])
          (fun hnot ↦ absurd (Finset.mem_Icc.mpr ⟨hj1, hjp⟩) hnot),
        Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_self, mul_one] at hjc
      exact sub_eq_zero.mp hjc

/-- Domain-level equivalence between `IsPerturbativeHierarchySol` and pointwise
$O(\varepsilon^{p+1})$ polynomial divisibility of the nonlinear residual on $\Omega$. -/
theorem isPerturbativeHierarchySol_iff_exists_poly_residual {n : ℕ} (D : LinearPDEOp n)
    (m p : ℕ) (P : ℕ → ℝ) (f : ℝ → ℝ → ℝ) {u : ℕ → ℝ → ℝ → ℝ}
    (hu : ∀ i ≤ p, ContDiff ℝ n (Function.uncurry (u i))) (Ω : Set (ℝ × ℝ)) :
    IsPerturbativeHierarchySol D m p P f u Ω ↔
      ∀ x t, (x, t) ∈ Ω → ∃ Q : Polynomial ℝ, ∀ ε : ℝ,
        nonlinearPDEResidual D m P ε f (truncExpansion p ε u) x t = ε ^ (p + 1) * Q.eval ε := by
  rw [isPerturbativeHierarchySol_iff]
  exact ⟨fun ⟨_, h0, hj⟩ x t hxt ↦ (hierarchy_eq_at_iff_exists_poly_residual D m p P f hu x t).mp
      ⟨h0 x t hxt, fun j hj1 hjp ↦ hj j hj1 hjp x t hxt⟩,
    fun hall ↦ ⟨hu, fun x t hxt ↦
        ((hierarchy_eq_at_iff_exists_poly_residual D m p P f hu x t).mpr (hall x t hxt)).1,
      fun j hj1 hjp x t hxt ↦ ((hierarchy_eq_at_iff_exists_poly_residual D m p P f hu x t).mpr
        (hall x t hxt)).2 j hj1 hjp⟩⟩

/-- Explicit nonnegative remainder bound constant controlling $|\varepsilon|^{-(p+1)}$ times the
nonlinear PDE residual in terms of polynomial degree $m$, truncation order $p$, coefficient bound
$B$, mode amplitude bound $M$, and perturbation radius $\varepsilon_0$. -/
def pertRemainderBound (m p : ℕ) (B M ε₀ : ℝ) : ℝ :=
  ∑ l ∈ Finset.range (m + 1), B * ∑ k ∈ (pertMultiIndices p l).filter
      (fun k ↦ p ≤ ∑ i : Fin (p + 1), (i : ℕ) * k i),
    (Nat.multinomial Finset.univ k : ℝ) * M ^ l * ε₀ ^ ((∑ i : Fin (p + 1), (i : ℕ) * k i) - p)

theorem pertRemainderBound_def (m p : ℕ) (B M ε₀ : ℝ) :
    pertRemainderBound m p B M ε₀ =
      ∑ l ∈ Finset.range (m + 1), B * ∑ k ∈ (pertMultiIndices p l).filter
          (fun k ↦ p ≤ ∑ i : Fin (p + 1), (i : ℕ) * k i),
        (Nat.multinomial Finset.univ k : ℝ) * M ^ l *
          ε₀ ^ ((∑ i : Fin (p + 1), (i : ℕ) * k i) - p) := rfl

/-- Nonnegativity of `pertRemainderBound` for nonnegative $B, M, \varepsilon_0$. -/
theorem pertRemainderBound_nonneg {m p : ℕ} {B M ε₀ : ℝ}
    (hB : 0 ≤ B) (hM : 0 ≤ M) (hε₀ : 0 ≤ ε₀) : 0 ≤ pertRemainderBound m p B M ε₀ :=
  Finset.sum_nonneg fun _ _ ↦ mul_nonneg hB (Finset.sum_nonneg fun _ _ ↦ by positivity)

/-- Closed-form polynomial upper bound on `pertRemainderBound`, quantifying growth with degree
$m$, truncation order $p$, and amplitude $M$. -/
theorem pertRemainderBound_le {m p : ℕ} {B M ε₀ : ℝ} (hB : 0 ≤ B) (hM : 0 ≤ M) (hε₀ : 0 ≤ ε₀) :
    pertRemainderBound m p B M ε₀ ≤ B * ∑ l ∈ Finset.range (m + 1),
      ((p + 1 : ℝ) * M) ^ l * (max 1 ε₀) ^ (p * l - p) := by
  unfold pertRemainderBound; rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun l _ ↦ mul_le_mul_of_nonneg_left ?_ hB
  have hle1 : ∑ k ∈ (pertMultiIndices p l).filter (fun k ↦ p ≤ ∑ i : Fin (p + 1), (i : ℕ) * k i),
      (Nat.multinomial Finset.univ k : ℝ) * M ^ l *
        ε₀ ^ ((∑ i : Fin (p + 1), (i : ℕ) * k i) - p) ≤
      ∑ k ∈ pertMultiIndices p l,
        (Nat.multinomial Finset.univ k : ℝ) * M ^ l * (max 1 ε₀) ^ (p * l - p) := by
    refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      fun _ _ _ ↦ by positivity).trans (Finset.sum_le_sum fun k hk ↦ ?_)
    have hwt : ∑ i : Fin (p + 1), (i : ℕ) * k i ≤ p * l :=
      (Finset.sum_le_sum fun i _ ↦ Nat.mul_le_mul_right (k i) (Nat.lt_succ_iff.mp i.isLt)).trans_eq
        (by rw [← Finset.mul_sum, mem_pertMultiIndices.mp hk])
    have hpow := (pow_le_pow_left₀ hε₀ (le_max_right 1 ε₀) _).trans
      (pow_le_pow_right₀ (le_max_left 1 ε₀) (Nat.sub_le_sub_right hwt p))
    exact mul_le_mul_of_nonneg_left hpow (by positivity)
  have hmult_sum : ∑ k ∈ pertMultiIndices p l, (Nat.multinomial Finset.univ k : ℝ) =
      (p + 1 : ℝ) ^ l := by
    have h1 := Finset.sum_pow_eq_sum_piAntidiag (Finset.univ : Finset (Fin (p + 1)))
      (fun _ ↦ (1 : ℝ)) l
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
      Nat.cast_add, Nat.cast_one, one_pow, Finset.prod_const_one, mul_one] at h1; exact h1.symm
  refine hle1.trans ?_
  simp_rw [mul_assoc, ← Finset.sum_mul, hmult_sum, ← mul_assoc, mul_pow]; exact le_rfl

/-- Quantitative $O(|\varepsilon|^{p+1})$ PDE residual bound: if $(u_0, \ldots, u_p)$ solves the
order-$p$ linear hierarchy on $\Omega$, $|u_i(x, t)| \le M$, $|P_l| \le B$, and
$|\varepsilon| \le \varepsilon_0$, then at $(x, t) \in \Omega$ the nonlinear PDE residual is
bounded by $|\varepsilon|^{p+1} \cdot \mathrm{pertRemainderBound}(m, p, B, M, \varepsilon_0)$. -/
theorem abs_nonlinearPDEResidual_truncExpansion_le {n : ℕ} (D : LinearPDEOp n) (m p : ℕ)
    {P : ℕ → ℝ} {ε : ℝ} {f : ℝ → ℝ → ℝ} {u : ℕ → ℝ → ℝ → ℝ} {Ω : Set (ℝ × ℝ)}
    {B M ε₀ : ℝ} {x t : ℝ} (hsol : IsPerturbativeHierarchySol D m p P f u Ω) (hxt : (x, t) ∈ Ω)
    (hu_bdd : ∀ i ≤ p, |u i x t| ≤ M) (hP_bdd : ∀ l ≤ m, |P l| ≤ B) (hε_bdd : |ε| ≤ ε₀) :
    |nonlinearPDEResidual D m P ε f (truncExpansion p ε u) x t| ≤
      |ε| ^ (p + 1) * pertRemainderBound m p B M ε₀ := by
  have hM : 0 ≤ M := (abs_nonneg (u 0 x t)).trans (hu_bdd 0 (Nat.zero_le p))
  have hB : 0 ≤ B := (abs_nonneg (P 0)).trans (hP_bdd 0 (Nat.zero_le m))
  have hε₀ : 0 ≤ ε₀ := (abs_nonneg ε).trans hε_bdd
  rcases isPerturbativeHierarchySol_iff.mp hsol with ⟨hu, h0, hj⟩
  rw [nonlinearPDEResidual_truncExpansion_eq D m p P ε f hu x t, h0 x t hxt, sub_self, zero_add]
  have hsum0 : ∑ j ∈ Finset.Icc 1 p, ε ^ j * (D.eval (u j) x t - pertForcing m p j P u x t) = 0 :=
    Finset.sum_eq_zero fun j hj_mem ↦ by
      rcases Finset.mem_Icc.mp hj_mem with ⟨hj1, hjp⟩; rw [hj j hj1 hjp x t hxt, sub_self, mul_zero]
  rw [hsum0, zero_add, abs_mul, abs_pow]; refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  unfold pertRemainderPoly pertRemainderBound; rw [Polynomial.eval_finsetSum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun l hl ↦ ?_)
  rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_finsetSum, abs_mul]
  refine mul_le_mul (hP_bdd l (Nat.lt_succ_iff.mp (Finset.mem_range.mp hl))) ?_ (abs_nonneg _) hB
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k hk ↦ ?_)
  rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
    abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg _), abs_pow]
  have hprod_bdd : |∏ i : Fin (p + 1), (u i x t) ^ (k i)| ≤ M ^ l := by
    rw [Finset.abs_prod]
    calc ∏ i : Fin (p + 1), |(u i x t) ^ (k i)|
      _ = ∏ i : Fin (p + 1), |u i x t| ^ (k i) := Finset.prod_congr rfl fun _ _ ↦ abs_pow _ _
      _ ≤ ∏ i : Fin (p + 1), M ^ (k i) := Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun i _ ↦
          pow_le_pow_left₀ (abs_nonneg _) (hu_bdd i (Nat.lt_succ_iff.mp i.isLt)) _
      _ = M ^ l := by
          rw [Finset.prod_pow_eq_pow_sum, mem_pertMultiIndices.mp (Finset.mem_filter.mp hk).1]
  have hε_pow := pow_le_pow_left₀ (abs_nonneg _) hε_bdd ((∑ i : Fin (p + 1), (i : ℕ) * k i) - p)
  exact mul_le_mul (mul_le_mul_of_nonneg_left hprod_bdd (Nat.cast_nonneg _))
    hε_pow (by positivity) (by positivity)

/-! ### 4. Boundary/initial condition splitting and derivative-dependent jet extension -/

/-- If all higher-order modes $u_i$ ($1 \le i \le p$) vanish at $(x, t)$, then the truncated
expansion equals $u_0(x, t)$ for every $\varepsilon \in \mathbb{R}$. -/
theorem truncExpansion_eq_zero_order_of_higher_zero {p : ℕ} (ε : ℝ) {u : ℕ → ℝ → ℝ → ℝ}
    {x t : ℝ} (hhi : ∀ i, 1 ≤ i → i ≤ p → u i x t = 0) :
    truncExpansion p ε u x t = u 0 x t := by
  rw [truncExpansion_apply, range_succ_eq_insert_zero_Icc p, Finset.sum_insert (by simp),
    Finset.sum_eq_zero fun i hi ↦ by
      rcases Finset.mem_Icc.mp hi with ⟨hi1, hip⟩; rw [hhi i hi1 hip, mul_zero]]; simp

/-- Initial-condition preservation: imposing $u_0(x, 0) = g(x)$ on the zeroth-order subproblem and
homogeneous initial conditions $u_i(x, 0) = 0$ on $1 \le i \le p$ ensures that the truncated
expansion satisfies $u^{[p]}(x, 0) = g(x)$ for every $\varepsilon \in \mathbb{R}$. -/
theorem truncExpansion_initial_cond {p : ℕ} (ε : ℝ) {u : ℕ → ℝ → ℝ → ℝ} {g : ℝ → ℝ} {S : Set ℝ}
    (h0 : ∀ x ∈ S, u 0 x 0 = g x) (hhi : ∀ i, 1 ≤ i → i ≤ p → ∀ x ∈ S, u i x 0 = 0) :
    ∀ x ∈ S, truncExpansion p ε u x 0 = g x := fun x hx ↦
  (truncExpansion_eq_zero_order_of_higher_zero ε
    (fun i hi1 hip ↦ hhi i hi1 hip x hx)).trans (h0 x hx)

/-- Dirichlet boundary-condition preservation: imposing $u_0(x_L, t) = b_L(t)$ and
$u_0(x_R, t) = b_R(t)$ on the zeroth-order subproblem and homogeneous boundary values on
$1 \le i \le p$ ensures that $u^{[p]}$ satisfies both boundary conditions for all $\varepsilon$. -/
theorem truncExpansion_dirichlet_bc {p : ℕ} (ε : ℝ) {u : ℕ → ℝ → ℝ → ℝ}
    {xL xR : ℝ} {bL bR : ℝ → ℝ} {T : Set ℝ}
    (hL0 : ∀ t ∈ T, u 0 xL t = bL t) (hR0 : ∀ t ∈ T, u 0 xR t = bR t)
    (hhi : ∀ i, 1 ≤ i → i ≤ p → ∀ t ∈ T, u i xL t = 0 ∧ u i xR t = 0) :
    ∀ t ∈ T, truncExpansion p ε u xL t = bL t ∧ truncExpansion p ε u xR t = bR t := fun t ht ↦
  ⟨(truncExpansion_eq_zero_order_of_higher_zero ε
      (fun i hi1 hip ↦ (hhi i hi1 hip t ht).1)).trans (hL0 t ht),
    (truncExpansion_eq_zero_order_of_higher_zero ε
      (fun i hi1 hip ↦ (hhi i hi1 hip t ht).2)).trans (hR0 t ht)⟩

/-- General derivative boundary/initial condition preservation (including Neumann and higher
time-derivative initial conditions): if $\partial^\alpha u_0(x, t) = \varphi(x, t)$ and
$\partial^\alpha u_i(x, t) = 0$ for $1 \le i \le p$, then
$\partial^\alpha u^{[p]}(x, t) = \varphi(x, t)$ for all $\varepsilon \in \mathbb{R}$. -/
theorem partialDeriv2D_truncExpansion_of_higher_zero {k p : ℕ} (ε : ℝ) (α : ℕ × ℕ)
    {u : ℕ → ℝ → ℝ → ℝ} {φ : ℝ → ℝ → ℝ} {x t : ℝ}
    (hu : ∀ i ≤ p, ContDiff ℝ k (Function.uncurry (u i))) (hα : α.1 + α.2 ≤ k)
    (h0 : partialDeriv2D α (u 0) x t = φ x t)
    (hhi : ∀ i, 1 ≤ i → i ≤ p → partialDeriv2D α (u i) x t = 0) :
    partialDeriv2D α (truncExpansion p ε u) x t = φ x t := by
  rw [partialDeriv2D_truncExpansion p ε α hu hα x t, range_succ_eq_insert_zero_Icc p,
    Finset.sum_insert (by simp), Finset.sum_eq_zero fun i hi ↦ by
      rcases Finset.mem_Icc.mp hi with ⟨hi1, hip⟩; rw [hhi i hi1 hip, mul_zero]]; simp [h0]

/-! #### Derivative-dependent multivariate polynomial nonlinearities -/

/-- Jet vector $(\partial^{\beta_0} u(x, t), \ldots, \partial^{\beta_{s-1}} u(x, t))$ of partial
derivatives along a tuple $\beta : \mathrm{Fin}\, s \to \mathbb{N}^2$. -/
def jetEval {s : ℕ} (β : Fin s → ℕ × ℕ) (u : ℝ → ℝ → ℝ) (x t : ℝ) : Fin s → ℝ :=
  fun r ↦ partialDeriv2D (β r) u x t

@[simp, grind =] theorem jetEval_apply {s : ℕ} (β : Fin s → ℕ × ℕ) (u : ℝ → ℝ → ℝ)
    (x t : ℝ) (r : Fin s) : jetEval β u x t r = partialDeriv2D (β r) u x t := rfl

/-- Pointwise PDE residual $\mathcal{D} u + \varepsilon Q(\partial^{\beta_0} u, \ldots,
\partial^{\beta_{s-1}} u) - f$ for a multivariate polynomial nonlinearity $Q$ in $u$ and its
spatio-temporal partial derivatives. -/
def jetNonlinearPDEResidual {n s : ℕ} (D : LinearPDEOp n) (β : Fin s → ℕ × ℕ)
    (Q : MvPolynomial (Fin s) ℝ) (ε : ℝ) (f u : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  D.eval u x t + ε * MvPolynomial.eval (jetEval β u x t) Q - f x t

@[simp, grind =] theorem jetNonlinearPDEResidual_apply {n s : ℕ} (D : LinearPDEOp n)
    (β : Fin s → ℕ × ℕ) (Q : MvPolynomial (Fin s) ℝ) (ε : ℝ) (f u : ℝ → ℝ → ℝ) (x t : ℝ) :
    jetNonlinearPDEResidual D β Q ε f u x t =
      D.eval u x t + ε * MvPolynomial.eval (jetEval β u x t) Q - f x t := rfl

/-- Product of multi-index sets assigning to each jet component $r \in \mathrm{Fin}\, s$ a tuple
$K_r \in \mathbb{N}^{p+1}$ with $\sum_{i=0}^p K_{r,i} = d(r)$. -/
def jetMultiIndices {s : ℕ} (p : ℕ) (d : Fin s →₀ ℕ) : Finset (Fin s → Fin (p + 1) → ℕ) :=
  Fintype.piFinset fun r ↦ pertMultiIndices p (d r)

@[simp, grind =] theorem mem_jetMultiIndices {s p : ℕ} {d : Fin s →₀ ℕ}
    {K : Fin s → Fin (p + 1) → ℕ} :
    K ∈ jetMultiIndices p d ↔ ∀ r : Fin s, ∑ i : Fin (p + 1), K r i = d r := by
  simp [jetMultiIndices, Fintype.mem_piFinset]

/-- Jet multi-index matrices $K$ with total $\varepsilon$-weight
$\sum_{r=0}^{s-1} \sum_{i=0}^p i K_{r,i} = w$. -/
def jetOrderIndices {s : ℕ} (p : ℕ) (d : Fin s →₀ ℕ) (w : ℕ) : Finset (Fin s → Fin (p + 1) → ℕ) :=
  (jetMultiIndices p d).filter (fun K ↦ ∑ r : Fin s, ∑ i : Fin (p + 1), (i : ℕ) * K r i = w)

@[simp, grind =] theorem mem_jetOrderIndices {s p : ℕ} {d : Fin s →₀ ℕ} {w : ℕ}
    {K : Fin s → Fin (p + 1) → ℕ} : K ∈ jetOrderIndices p d w ↔
      (∀ r : Fin s, ∑ i : Fin (p + 1), K r i = d r) ∧
        ∑ r : Fin s, ∑ i : Fin (p + 1), (i : ℕ) * K r i = w := by simp [jetOrderIndices]

/-- Order-$j$ perturbative forcing term $f_j(x, t)$ for a derivative-dependent polynomial
nonlinearity $Q(\partial^{\beta_0} u, \ldots, \partial^{\beta_{s-1}} u)$. -/
def jetPertForcing {s : ℕ} (p j : ℕ) (β : Fin s → ℕ × ℕ) (Q : MvPolynomial (Fin s) ℝ)
    (u : ℕ → ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  - ∑ d ∈ Q.support, Q.coeff d * ∑ K ∈ jetOrderIndices p d (j - 1),
      (∏ r : Fin s, (Nat.multinomial Finset.univ (K r) : ℝ)) *
        ∏ r : Fin s, ∏ i : Fin (p + 1), (partialDeriv2D (β r) (u i) x t) ^ (K r i)

/-- Remainder polynomial in $\mathbb{R}[X]$ collecting all terms of degree $\ge p + 1$ in
$\varepsilon$ from a derivative-dependent polynomial nonlinearity $Q$. -/
def jetPertRemainderPoly {s : ℕ} (p : ℕ) (β : Fin s → ℕ × ℕ) (Q : MvPolynomial (Fin s) ℝ)
    (u : ℕ → ℝ → ℝ → ℝ) (x t : ℝ) : Polynomial ℝ :=
  ∑ d ∈ Q.support, Polynomial.C (Q.coeff d) * ∑ K ∈ (jetMultiIndices p d).filter
      (fun K ↦ p ≤ ∑ r : Fin s, ∑ i : Fin (p + 1), (i : ℕ) * K r i),
    Polynomial.C ((∏ r : Fin s, (Nat.multinomial Finset.univ (K r) : ℝ)) *
      ∏ r : Fin s, ∏ i : Fin (p + 1), (partialDeriv2D (β r) (u i) x t) ^ (K r i)) *
      Polynomial.X ^ ((∑ r : Fin s, ∑ i : Fin (p + 1), (i : ℕ) * K r i) - p)

/-- Strict causality for derivative-dependent polynomial perturbations: for $j \ge 1$,
`jetPertForcing` at $(x, t)$ depends only on the jet derivatives $\partial^{\beta_r} u_i(x, t)$ of
strictly lower-order modes $i < j$. -/
theorem jetPertForcing_congr_lt {s p j : ℕ} (hj : 1 ≤ j) (β : Fin s → ℕ × ℕ)
    (Q : MvPolynomial (Fin s) ℝ) {u v : ℕ → ℝ → ℝ → ℝ} {x t : ℝ}
    (huv : ∀ i < j, ∀ r : Fin s,
      partialDeriv2D (β r) (u i) x t = partialDeriv2D (β r) (v i) x t) :
    jetPertForcing p j β Q u x t = jetPertForcing p j β Q v x t := by
  simp only [jetPertForcing, neg_inj]
  refine Finset.sum_congr rfl fun d _ ↦ congrArg (Q.coeff d * ·) ?_
  refine Finset.sum_congr rfl fun K hK ↦
    congrArg ((∏ r : Fin s, (Nat.multinomial Finset.univ (K r) : ℝ)) * ·) ?_
  refine Finset.prod_congr rfl fun r _ ↦ Finset.prod_congr rfl fun i _ ↦ ?_
  by_cases hij : (i : ℕ) < j
  · rw [huv i hij r]
  · have hw := (mem_jetOrderIndices.mp hK).2
    have hK0 : K r i = 0 := by
      by_contra hne
      have h1 := Finset.single_le_sum (f := fun i' : Fin (p + 1) ↦ (i' : ℕ) * K r i')
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
      have h2 := Finset.single_le_sum
        (f := fun r' : Fin s ↦ ∑ i' : Fin (p + 1), (i' : ℕ) * K r' i')
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ r)
      have hmul : (i : ℕ) ≤ (i : ℕ) * K r i := by
        simpa using Nat.mul_le_mul_left (i : ℕ) (Nat.pos_of_ne_zero hne)
      omega
    simp [hK0]

/-- Explicit first-order forcing identity for derivative-dependent perturbations:
$f_1(x, t) = -Q(\partial^{\beta_0} u_0(x, t), \ldots, \partial^{\beta_{s-1}} u_0(x, t))$. -/
theorem jetPertForcing_one {s : ℕ} (p : ℕ) (β : Fin s → ℕ × ℕ) (Q : MvPolynomial (Fin s) ℝ)
    (u : ℕ → ℝ → ℝ → ℝ) (x t : ℝ) :
    jetPertForcing p 1 β Q u x t = -MvPolynomial.eval (jetEval β (u 0) x t) Q := by
  rw [jetPertForcing, MvPolynomial.eval_eq', neg_inj]
  refine Finset.sum_congr rfl fun d _ ↦ congrArg (Q.coeff d * ·) ?_
  let K0 : Fin s → Fin (p + 1) → ℕ := fun r ↦ Pi.single 0 (d r)
  have hset : jetOrderIndices p d 0 = {K0} := by
    ext K; rw [mem_jetOrderIndices, Finset.mem_singleton]; constructor
    · rintro ⟨hd, hw⟩; ext r i
      have hr0 : ∑ i' : Fin (p + 1), (i' : ℕ) * K r i' = 0 := Nat.eq_zero_of_le_zero
        ((Finset.single_le_sum (f := fun r' : Fin s ↦ ∑ i' : Fin (p + 1), (i' : ℕ) * K r' i')
          (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ r)).trans hw.le)
      have hi_zero : ∀ i' : Fin (p + 1), i' ≠ 0 → K r i' = 0 := fun i' hi' ↦ by
        have hle := (Finset.single_le_sum (f := fun j : Fin (p + 1) ↦ (j : ℕ) * K r j)
          (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i')).trans hr0.le
        by_contra hne
        have := Nat.mul_pos (Nat.pos_of_ne_zero (Fin.val_ne_of_ne hi')) (Nat.pos_of_ne_zero hne)
        omega
      have hKr0 : K r 0 = d r := by
        rw [← hd r, Finset.sum_eq_single 0 (fun i' _ hi' ↦ hi_zero i' hi') (by simp)]
      by_cases hi : i = 0
      · subst hi; simp [K0, hKr0]
      · simp [K0, Pi.single_eq_of_ne hi, hi_zero i hi]
    · rintro rfl
      refine ⟨fun r ↦ by simp [K0], Finset.sum_eq_zero fun r _ ↦ Finset.sum_eq_zero fun i _ ↦ ?_⟩
      by_cases hi : i = 0
      · subst hi; simp
      · simp [K0, Pi.single_eq_of_ne hi]
  rw [show (1 - 1 : ℕ) = 0 from rfl, hset, Finset.sum_singleton,
    Finset.prod_eq_one fun r _ ↦ by simp [K0, Nat.multinomial_single], one_mul]
  refine Finset.prod_congr rfl fun r _ ↦ ?_
  rw [Finset.prod_eq_single (0 : Fin (p + 1))
    (fun i _ hi ↦ by simp [K0, Pi.single_eq_of_ne hi]) (by simp)]; simp [K0]

/-- Exact polynomial-in-$\varepsilon$ residual decomposition for derivative-dependent polynomial
PDEs $\mathcal{D} u + \varepsilon Q(\partial^{\beta_0} u, \ldots, \partial^{\beta_{s-1}} u) = f$
whenever the modes $u_i$ are $C^N$ with $n \le N$ and $|\beta_r| \le N$. -/
theorem jetNonlinearPDEResidual_truncExpansion_eq {n s N : ℕ} (D : LinearPDEOp n) (p : ℕ)
    (β : Fin s → ℕ × ℕ) (Q : MvPolynomial (Fin s) ℝ) (ε : ℝ) (f : ℝ → ℝ → ℝ)
    {u : ℕ → ℝ → ℝ → ℝ} (hu : ∀ i ≤ p, ContDiff ℝ N (Function.uncurry (u i)))
    (hn : n ≤ N) (hβ : ∀ r : Fin s, (β r).1 + (β r).2 ≤ N) (x t : ℝ) :
    jetNonlinearPDEResidual D β Q ε f (truncExpansion p ε u) x t =
      (D.eval (u 0) x t - f x t) +
        (∑ j ∈ Finset.Icc 1 p, ε ^ j * (D.eval (u j) x t - jetPertForcing p j β Q u x t)) +
        ε ^ (p + 1) * (jetPertRemainderPoly p β Q u x t).eval ε := by
  have hu_n : ∀ i ≤ p, ContDiff ℝ n (Function.uncurry (u i)) :=
    fun i hi ↦ (hu i hi).of_le (by norm_cast)
  rw [jetNonlinearPDEResidual_apply, D.eval_truncExpansion p ε hu_n x t, MvPolynomial.eval_eq',
    range_succ_eq_insert_zero_Icc p, Finset.sum_insert (by simp)]
  simp only [pow_zero, one_mul]
  let jwt : (Fin s → Fin (p + 1) → ℕ) → ℕ :=
    fun K ↦ ∑ r : Fin s, ∑ i : Fin (p + 1), (i : ℕ) * K r i
  let jterm : (Fin s → Fin (p + 1) → ℕ) → ℝ :=
    fun K ↦ (∏ r : Fin s, (Nat.multinomial Finset.univ (K r) : ℝ)) *
      ∏ r : Fin s, ∏ i : Fin (p + 1), (partialDeriv2D (β r) (u i) x t) ^ (K r i)
  have hmonom : ∀ d : Fin s →₀ ℕ, ∏ r : Fin s, (jetEval β (truncExpansion p ε u) x t r) ^ (d r) =
      ∑ K ∈ jetMultiIndices p d, ε ^ (jwt K) * jterm K := fun d ↦ by
    have hfac : ∀ r : Fin s, (jetEval β (truncExpansion p ε u) x t r) ^ (d r) =
        ∑ k ∈ pertMultiIndices p (d r), (Nat.multinomial Finset.univ k : ℝ) *
          ε ^ (∑ i : Fin (p + 1), (i : ℕ) * k i) *
          ∏ i : Fin (p + 1), (partialDeriv2D (β r) (u i) x t) ^ (k i) := fun r ↦ by
      rw [jetEval_apply, partialDeriv2D_truncExpansion p ε (β r) hu (hβ r) x t]
      exact pow_trunc_sum_eq_multinomial p (d r) ε (fun i ↦ partialDeriv2D (β r) (u i) x t)
    simp_rw [hfac, Finset.prod_univ_sum]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
    simp_rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]; dsimp only [jwt, jterm]; ring
  have hnl : ε * ∑ d ∈ Q.support, Q.coeff d *
      ∏ r : Fin s, (jetEval β (truncExpansion p ε u) x t r) ^ (d r) =
      (∑ j ∈ Finset.Icc 1 p, ε ^ j * (-jetPertForcing p j β Q u x t)) +
        ε ^ (p + 1) * (jetPertRemainderPoly p β Q u x t).eval ε := by
    simp_rw [hmonom]; rw [sum_weight_split Q.support (jetMultiIndices p) p Q.coeff jwt jterm ε]
    have hrew_rem : (jetPertRemainderPoly p β Q u x t).eval ε = ∑ d ∈ Q.support, Q.coeff d *
        ∑ K ∈ (jetMultiIndices p d).filter (fun K ↦ p ≤ jwt K), jterm K * ε ^ (jwt K - p) := by
      unfold jetPertRemainderPoly; rw [Polynomial.eval_finsetSum]
      refine Finset.sum_congr rfl fun d _ ↦ ?_
      rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_finsetSum]
      refine congrArg (Q.coeff d * ·) (Finset.sum_congr rfl fun _ _ ↦ ?_)
      rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
    rw [hrew_rem]; congr 1; refine Finset.sum_congr rfl fun _ _ ↦ ?_
    rw [jetPertForcing, neg_neg]; rfl
  rw [hnl]
  have hcomb : (∑ j ∈ Finset.Icc 1 p, ε ^ j * D.eval (u j) x t) +
      (∑ j ∈ Finset.Icc 1 p, ε ^ j * (-jetPertForcing p j β Q u x t)) =
      ∑ j ∈ Finset.Icc 1 p, ε ^ j * (D.eval (u j) x t - jetPertForcing p j β Q u x t) := by
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  linarith

end Papers.arxiv_2511_11137

end
