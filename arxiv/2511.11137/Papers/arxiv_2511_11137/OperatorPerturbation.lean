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

public import Papers.arxiv_2511_11137.CanonicalPDEs
public import Papers.arxiv_2511_11137.PerturbativePDE

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Operator Perturbation and Transfer Across Related Linear Differential Operators

This module formalizes, under standard Lean axioms, the perturbative transfer extension to slightly
varying linear differential operator coefficients
$\mathcal{D}_\varepsilon = \mathcal{D} + \varepsilon \mathcal{E}$ (perturbing
$a_\alpha(x, t) \mapsto a_\alpha(x, t) + \varepsilon \, \delta a_\alpha(x, t)$), discussed in
Section 4 of Samuel Auroy and Pavlos Protopapas, *One-Shot Transfer Learning for Nonlinear PDEs
with Perturbative PINNs* (`arXiv:2511.11137v1`).

## Main declarations

* `Papers.«arxiv-2511.11137».LinearPDEOp.addOp` and
  `Papers.«arxiv-2511.11137».LinearPDEOp.smulOp`: pointwise sum and scalar multiple of
  variable-coefficient linear differential operators, with coefficient and evaluation linearity.
* `Papers.«arxiv-2511.11137».opPertOp` and `Papers.«arxiv-2511.11137».opPertPDEResidual`:
  perturbed differential operator $\mathcal{D}_\varepsilon = \mathcal{D} + \varepsilon \mathcal{E}$
  and nonlinear PDE residual $\mathcal{D}_\varepsilon u + \varepsilon P(u) - f$.
* `Papers.«arxiv-2511.11137».opPertForcing` and `Papers.«arxiv-2511.11137».opPertRemainderPoly`:
  frozen-operator forcing hierarchy $f_j^{\mathrm{op}} = f_j - \mathcal{E} u_{j-1}$, strict
  lower-order causality (`opPertForcing_congr_lt`), truncation-order invariance
  (`opPertForcing_indep_of_truncOrder`), and exact polynomial-in-$\varepsilon$ residual
  decomposition (`opPertPDEResidual_truncExpansion_eq`).
* `Papers.«arxiv-2511.11137».IsOpPertHierarchySol`,
  `Papers.«arxiv-2511.11137».isOpPertHierarchySol_iff_exists_poly_residual`, and
  `Papers.«arxiv-2511.11137».abs_opPertPDEResidual_truncExpansion_le`: frozen-operator hierarchy
  solution predicate, $O(\varepsilon^{p+1})$ polynomial residual equivalence, and quantitative
  $O(|\varepsilon|^{p+1})$ residual bound.
* `Papers.«arxiv-2511.11137».diffusivityPertOp`,
  `Papers.«arxiv-2511.11137».kppLinearOp_add_eq_opPertOp`, and
  `Papers.«arxiv-2511.11137».kppDiffPertMode`: KPP--Fisher diffusivity-perturbation specialization
  $D_{\mathrm{diff}} \mapsto D_{\mathrm{diff}} + \varepsilon \, \delta D$ with an explicit smooth
  non-constant hierarchy solution and quantitative $O(|\varepsilon|^2)$ residual bound.

## Source correspondence

* Section 4 `\label{Limitations}` (`arXiv:2511.11137v1`, line 228, first bullet: transferring across
  related differential operators with slightly varying coefficients $a_\alpha$ in `\label{eq:def}`):
  all declarations in this module.
-/

public section

noncomputable section

open scoped ContDiff

namespace Papers.arxiv_2511_11137

/-! ### 1. Pointwise Algebra of Linear Differential Operators -/

namespace LinearPDEOp

/-- Pointwise sum $(\mathcal{D} + \mathcal{E})$ of two linear differential operators of order at
most $n$, formed by adding their multi-index coefficient functions. -/
def addOp {n : ℕ} (D E : LinearPDEOp n) : LinearPDEOp n where
  coeff α x t := D.coeff α x t + E.coeff α x t

theorem addOp_def {n : ℕ} (D E : LinearPDEOp n) :
    D.addOp E = { coeff := fun α x t ↦ D.coeff α x t + E.coeff α x t } := by rfl

@[simp, grind =] theorem addOp_coeff {n : ℕ} (D E : LinearPDEOp n) (α : ℕ × ℕ) (x t : ℝ) :
    (D.addOp E).coeff α x t = D.coeff α x t + E.coeff α x t := by rfl

/-- Evaluation of the sum of two linear differential operators splits pointwise. -/
@[grind =] theorem eval_addOp {n : ℕ} (D E : LinearPDEOp n) (u : ℝ → ℝ → ℝ) (x t : ℝ) :
    (D.addOp E).eval u x t = D.eval u x t + E.eval u x t := by
  simp only [eval_apply, addOp_coeff, add_mul, Finset.sum_add_distrib]

/-- Scalar multiple $c \mathcal{E}$ of a linear differential operator of order at most $n$, formed
by scaling each coefficient function by $c \in \mathbb{R}$. -/
def smulOp {n : ℕ} (c : ℝ) (E : LinearPDEOp n) : LinearPDEOp n where
  coeff α x t := c * E.coeff α x t

theorem smulOp_def {n : ℕ} (c : ℝ) (E : LinearPDEOp n) :
    E.smulOp c = { coeff := fun α x t ↦ c * E.coeff α x t } := by rfl

@[simp, grind =] theorem smulOp_coeff {n : ℕ} (c : ℝ) (E : LinearPDEOp n) (α : ℕ × ℕ) (x t : ℝ) :
    (E.smulOp c).coeff α x t = c * E.coeff α x t := by rfl

/-- Evaluation of a scaled linear differential operator pulls the scalar factor outside. -/
@[grind =] theorem eval_smulOp {n : ℕ} (c : ℝ) (E : LinearPDEOp n) (u : ℝ → ℝ → ℝ) (x t : ℝ) :
    (E.smulOp c).eval u x t = c * E.eval u x t := by
  simp only [eval_apply, smulOp_coeff, mul_assoc, Finset.mul_sum]

end LinearPDEOp

/-! ### 2. Perturbed Operator, Residual, and Frozen-Operator Forcing Hierarchy -/

/-- Perturbed linear differential operator
$\mathcal{D}_\varepsilon = \mathcal{D} + \varepsilon \mathcal{E}$, modelling slight variations
$a_\alpha(x, t) \mapsto a_\alpha(x, t) + \varepsilon \, \delta a_\alpha(x, t)$ in the operator
coefficients. -/
def opPertOp {n : ℕ} (D E : LinearPDEOp n) (ε : ℝ) : LinearPDEOp n := D.addOp (E.smulOp ε)

theorem opPertOp_def {n : ℕ} (D E : LinearPDEOp n) (ε : ℝ) :
    opPertOp D E ε = D.addOp (E.smulOp ε) := by rfl

@[simp, grind =] theorem opPertOp_coeff {n : ℕ} (D E : LinearPDEOp n) (ε : ℝ) (α : ℕ × ℕ)
    (x t : ℝ) :
    (opPertOp D E ε).coeff α x t = D.coeff α x t + ε * E.coeff α x t := by rfl

/-- Pointwise evaluation of the perturbed operator
$(\mathcal{D}_\varepsilon u)(x, t) = (\mathcal{D} u)(x, t) + \varepsilon (\mathcal{E} u)(x, t)$. -/
@[grind =] theorem opPertOp_eval {n : ℕ} (D E : LinearPDEOp n) (ε : ℝ) (u : ℝ → ℝ → ℝ) (x t : ℝ) :
    (opPertOp D E ε).eval u x t = D.eval u x t + ε * E.eval u x t := by
  rw [opPertOp_def, LinearPDEOp.eval_addOp, LinearPDEOp.eval_smulOp]

/-- Pointwise residual $\mathcal{D}_\varepsilon u(x, t) + \varepsilon P(u(x, t)) - f(x, t)$ of the
simultaneously operator- and nonlinearity-perturbed PDE. -/
def opPertPDEResidual {n : ℕ} (D E : LinearPDEOp n) (m : ℕ) (P : ℕ → ℝ) (ε : ℝ)
    (f u : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  nonlinearPDEResidual (opPertOp D E ε) m P ε f u x t

theorem opPertPDEResidual_def {n : ℕ} (D E : LinearPDEOp n) (m : ℕ) (P : ℕ → ℝ) (ε : ℝ)
    (f u : ℝ → ℝ → ℝ) :
    opPertPDEResidual D E m P ε f u = nonlinearPDEResidual (opPertOp D E ε) m P ε f u := by rfl

@[simp, grind =] theorem opPertPDEResidual_apply {n : ℕ} (D E : LinearPDEOp n) (m : ℕ)
    (P : ℕ → ℝ) (ε : ℝ) (f u : ℝ → ℝ → ℝ) (x t : ℝ) :
    opPertPDEResidual D E m P ε f u x t =
      D.eval u x t + ε * (E.eval u x t + polyPerturbation m P (u x t)) - f x t := by
  rw [opPertPDEResidual, nonlinearPDEResidual_apply, opPertOp_eval]; ring

/-- Operator-perturbed forcing function $f_j^{\mathrm{op}}(x, t) = f_j(x, t) -
(\mathcal{E} u_{j-1})(x, t)$ at order $j \ge 1$ in the frozen-operator linear hierarchy
$\mathcal{D} u_j = f_j^{\mathrm{op}}$. -/
def opPertForcing {n : ℕ} (E : LinearPDEOp n) (m p j : ℕ) (P : ℕ → ℝ)
    (u : ℕ → ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  pertForcing m p j P u x t - E.eval (u (j - 1)) x t

theorem opPertForcing_def {n : ℕ} (E : LinearPDEOp n) (m p j : ℕ) (P : ℕ → ℝ)
    (u : ℕ → ℝ → ℝ → ℝ) :
    opPertForcing E m p j P u =
      fun x t ↦ pertForcing m p j P u x t - E.eval (u (j - 1)) x t := by rfl

@[simp, grind =] theorem opPertForcing_apply {n : ℕ} (E : LinearPDEOp n) (m p j : ℕ) (P : ℕ → ℝ)
    (u : ℕ → ℝ → ℝ → ℝ) (x t : ℝ) :
    opPertForcing E m p j P u x t = pertForcing m p j P u x t - E.eval (u (j - 1)) x t := by rfl

/-- When the operator perturbation vanishes (`E.coeff = 0`), `opPertForcing` reduces identically
to the unperturbed nonlinear forcing `pertForcing`. -/
theorem opPertForcing_zero_op {n : ℕ} {E : LinearPDEOp n} (hE : E.coeff = 0) (m p j : ℕ)
    (P : ℕ → ℝ) (u : ℕ → ℝ → ℝ → ℝ) (x t : ℝ) :
    opPertForcing E m p j P u x t = pertForcing m p j P u x t := by
  simp [opPertForcing_apply, LinearPDEOp.eval_apply, hE]

/-- Explicit first-order forcing identity
$f_1^{\mathrm{op}}(x, t) = -P(u_0(x, t)) - (\mathcal{E} u_0)(x, t)$. -/
theorem opPertForcing_one {n : ℕ} (E : LinearPDEOp n) (m p : ℕ) (P : ℕ → ℝ)
    (u : ℕ → ℝ → ℝ → ℝ) (x t : ℝ) :
    opPertForcing E m p 1 P u x t = -polyPerturbation m P (u 0 x t) - E.eval (u 0) x t := by
  rw [opPertForcing_apply, pertForcing_one]

/-- Strict lower-order causality of `opPertForcing`: for $j \ge 1$, the forcing at order $j$
depends only on the strictly lower-order modes $u_i$ ($i < j$). -/
theorem opPertForcing_congr_lt {n m p j : ℕ} (E : LinearPDEOp n) (hj : 1 ≤ j) (P : ℕ → ℝ)
    {u v : ℕ → ℝ → ℝ → ℝ} {x t : ℝ} (huv : ∀ i < j, u i = v i) :
    opPertForcing E m p j P u x t = opPertForcing E m p j P v x t := by
  rw [opPertForcing_apply, opPertForcing_apply,
    pertForcing_congr_lt hj P (fun i hi ↦ congrFun (congrFun (huv i hi) x) t),
    huv (j - 1) (by omega)]

/-- Truncation-order invariance of `opPertForcing`: for $1 \le j \le p \le q$, the order-$j$
forcing is independent of whether the series is truncated at $p$ or $q$. -/
theorem opPertForcing_indep_of_truncOrder {n m p q j : ℕ} (E : LinearPDEOp n)
    (hj : 1 ≤ j) (hjp : j ≤ p) (hpq : p ≤ q) (P : ℕ → ℝ) (u : ℕ → ℝ → ℝ → ℝ) (x t : ℝ) :
    opPertForcing E m p j P u x t = opPertForcing E m q j P u x t := by
  rw [opPertForcing_apply, opPertForcing_apply,
    pertForcing_indep_of_truncOrder hj hjp hpq P u x t]

/-- Remainder polynomial
$R_p^{\mathrm{op}}(\varepsilon) = (\mathcal{E} u_p)(x, t) + R_p(\varepsilon) \in \mathbb{R}[X]$
collecting all terms of order $\varepsilon^{p+1}$ and higher in the operator-perturbed residual
after factoring out $\varepsilon^{p+1}$. -/
def opPertRemainderPoly {n : ℕ} (E : LinearPDEOp n) (m p : ℕ) (P : ℕ → ℝ)
    (u : ℕ → ℝ → ℝ → ℝ) (x t : ℝ) : Polynomial ℝ :=
  Polynomial.C (E.eval (u p) x t) + pertRemainderPoly m p P u x t

theorem opPertRemainderPoly_def {n : ℕ} (E : LinearPDEOp n) (m p : ℕ) (P : ℕ → ℝ)
    (u : ℕ → ℝ → ℝ → ℝ) (x t : ℝ) :
    opPertRemainderPoly E m p P u x t =
      Polynomial.C (E.eval (u p) x t) + pertRemainderPoly m p P u x t := by rfl

@[simp, grind =] theorem eval_opPertRemainderPoly {n : ℕ} (E : LinearPDEOp n) (m p : ℕ)
    (P : ℕ → ℝ) (u : ℕ → ℝ → ℝ → ℝ) (x t ε : ℝ) :
    (opPertRemainderPoly E m p P u x t).eval ε =
      E.eval (u p) x t + (pertRemainderPoly m p P u x t).eval ε := by
  rw [opPertRemainderPoly_def, Polynomial.eval_add, Polynomial.eval_C]

/-- Exact polynomial-in-$\varepsilon$ residual identity for the operator-perturbed PDE: evaluating
`opPertPDEResidual` on the order-$p$ truncated expansion isolates the frozen-operator linear
hierarchy residuals $\mathcal{D} u_0 - f$ and $\mathcal{D} u_j - f_j^{\mathrm{op}}$ ($1 \le j \le
p$) together with an explicit $\varepsilon^{p+1}$ remainder. -/
theorem opPertPDEResidual_truncExpansion_eq {n : ℕ} (D E : LinearPDEOp n) (m p : ℕ)
    (P : ℕ → ℝ) (ε : ℝ) (f : ℝ → ℝ → ℝ) {u : ℕ → ℝ → ℝ → ℝ}
    (hu : ∀ i ≤ p, ContDiff ℝ n (Function.uncurry (u i))) (x t : ℝ) :
    opPertPDEResidual D E m P ε f (truncExpansion p ε u) x t =
      (D.eval (u 0) x t - f x t) +
        (∑ j ∈ Finset.Icc 1 p, ε ^ j * (D.eval (u j) x t - opPertForcing E m p j P u x t)) +
        ε ^ (p + 1) * (opPertRemainderPoly E m p P u x t).eval ε := by
  have hbase := nonlinearPDEResidual_truncExpansion_eq D m p P ε f hu x t
  have hE : ε * E.eval (truncExpansion p ε u) x t =
      (∑ j ∈ Finset.Icc 1 p, ε ^ j * E.eval (u (j - 1)) x t) +
        ε ^ (p + 1) * E.eval (u p) x t := by
    rw [E.eval_truncExpansion p ε hu x t, Finset.mul_sum, Finset.sum_range_succ]
    congr 1
    · refine Finset.sum_nbij' (fun i ↦ i + 1) (fun j ↦ j - 1)
        (fun i hi ↦ by simp only [Finset.mem_range] at hi; simp only [Finset.mem_Icc]; omega)
        (fun j hj ↦ by simp only [Finset.mem_Icc] at hj; simp only [Finset.mem_range]; omega)
        (fun _ _ ↦ by omega) (fun j hj ↦ by simp only [Finset.mem_Icc] at hj; omega) (fun i _ ↦ ?_)
      simp only [Nat.add_sub_cancel, pow_succ']; ring
    · rw [pow_succ']; ring
  have hsplit : opPertPDEResidual D E m P ε f (truncExpansion p ε u) x t =
      nonlinearPDEResidual D m P ε f (truncExpansion p ε u) x t +
        ε * E.eval (truncExpansion p ε u) x t := by
    rw [opPertPDEResidual_apply, nonlinearPDEResidual_apply]; ring
  have hcomb : (∑ j ∈ Finset.Icc 1 p, ε ^ j * (D.eval (u j) x t - pertForcing m p j P u x t)) +
      (∑ j ∈ Finset.Icc 1 p, ε ^ j * E.eval (u (j - 1)) x t) =
      ∑ j ∈ Finset.Icc 1 p, ε ^ j * (D.eval (u j) x t - opPertForcing E m p j P u x t) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [opPertForcing_apply]; ring
  rw [hsplit, hbase, hE, eval_opPertRemainderPoly]; linarith

/-! ### 3. Frozen-Operator Hierarchy Predicate, Equivalence, and Quantitative Bounds -/

/-- Classical solution predicate for the order-$p$ operator-perturbed perturbative hierarchy on
$\Omega \subseteq \mathbb{R}^2$: every mode $u_i$ ($0 \le i \le p$) is $C^n$ and solves a linear
PDE with the **frozen** unperturbed operator $\mathcal{D}$ on the left-hand side, namely
$\mathcal{D} u_0 = f$ and $\mathcal{D} u_j = f_j^{\mathrm{op}}$ for $1 \le j \le p$. -/
def IsOpPertHierarchySol {n : ℕ} (D E : LinearPDEOp n) (m p : ℕ) (P : ℕ → ℝ)
    (f : ℝ → ℝ → ℝ) (u : ℕ → ℝ → ℝ → ℝ) (Ω : Set (ℝ × ℝ)) : Prop :=
  (∀ i ≤ p, ContDiff ℝ n (Function.uncurry (u i))) ∧
    (∀ x t, (x, t) ∈ Ω → D.eval (u 0) x t = f x t) ∧
    (∀ j, 1 ≤ j → j ≤ p → ∀ x t, (x, t) ∈ Ω →
      D.eval (u j) x t = opPertForcing E m p j P u x t)

theorem isOpPertHierarchySol_def {n : ℕ} (D E : LinearPDEOp n) (m p : ℕ) (P : ℕ → ℝ)
    (f : ℝ → ℝ → ℝ) (u : ℕ → ℝ → ℝ → ℝ) (Ω : Set (ℝ × ℝ)) :
    IsOpPertHierarchySol D E m p P f u Ω =
      ((∀ i ≤ p, ContDiff ℝ n (Function.uncurry (u i))) ∧
        (∀ x t, (x, t) ∈ Ω → D.eval (u 0) x t = f x t) ∧
        (∀ j, 1 ≤ j → j ≤ p → ∀ x t, (x, t) ∈ Ω →
          D.eval (u j) x t = opPertForcing E m p j P u x t)) := by rfl

@[simp, grind =] theorem isOpPertHierarchySol_iff {n : ℕ} {D E : LinearPDEOp n} {m p : ℕ}
    {P : ℕ → ℝ} {f : ℝ → ℝ → ℝ} {u : ℕ → ℝ → ℝ → ℝ} {Ω : Set (ℝ × ℝ)} :
    IsOpPertHierarchySol D E m p P f u Ω ↔
      (∀ i ≤ p, ContDiff ℝ n (Function.uncurry (u i))) ∧
        (∀ x t, (x, t) ∈ Ω → D.eval (u 0) x t = f x t) ∧
        (∀ j, 1 ≤ j → j ≤ p → ∀ x t, (x, t) ∈ Ω →
          D.eval (u j) x t = opPertForcing E m p j P u x t) := by rfl

/-- With zero operator perturbation (`E.coeff = 0`), `IsOpPertHierarchySol` coincides with
`IsPerturbativeHierarchySol`. -/
theorem isOpPertHierarchySol_zero_op_iff {n : ℕ} {D E : LinearPDEOp n} (hE : E.coeff = 0)
    {m p : ℕ} {P : ℕ → ℝ} {f : ℝ → ℝ → ℝ} {u : ℕ → ℝ → ℝ → ℝ} {Ω : Set (ℝ × ℝ)} :
    IsOpPertHierarchySol D E m p P f u Ω ↔ IsPerturbativeHierarchySol D m p P f u Ω := by
  simp only [isOpPertHierarchySol_iff, isPerturbativeHierarchySol_iff, opPertForcing_zero_op hE]

/-- Pointwise equivalence between the frozen-operator linear hierarchy at $(x, t)$ and divisibility
of the operator-perturbed residual by $\varepsilon^{p+1}$ as a polynomial in $\varepsilon$. -/
theorem opPertHierarchy_eq_at_iff_exists_poly_residual {n : ℕ} (D E : LinearPDEOp n) (m p : ℕ)
    (P : ℕ → ℝ) (f : ℝ → ℝ → ℝ) {u : ℕ → ℝ → ℝ → ℝ}
    (hu : ∀ i ≤ p, ContDiff ℝ n (Function.uncurry (u i))) (x t : ℝ) :
    (D.eval (u 0) x t = f x t ∧
        ∀ j, 1 ≤ j → j ≤ p → D.eval (u j) x t = opPertForcing E m p j P u x t) ↔
      ∃ Q : Polynomial ℝ, ∀ ε : ℝ,
        opPertPDEResidual D E m P ε f (truncExpansion p ε u) x t = ε ^ (p + 1) * Q.eval ε := by
  constructor
  · rintro ⟨h0, hj⟩
    refine ⟨opPertRemainderPoly E m p P u x t, fun ε ↦ ?_⟩
    rw [opPertPDEResidual_truncExpansion_eq D E m p P ε f hu x t, h0, sub_self, zero_add,
      Finset.sum_eq_zero fun j hj_mem ↦ by
        rcases Finset.mem_Icc.mp hj_mem with ⟨hj1, hjp⟩; rw [hj j hj1 hjp, sub_self, mul_zero],
      zero_add]
  · rintro ⟨Q, hQ⟩
    let d : ℕ → ℝ := fun j ↦ D.eval (u j) x t - opPertForcing E m p j P u x t
    let L : Polynomial ℝ := Polynomial.C (D.eval (u 0) x t - f x t) +
      ∑ j ∈ Finset.Icc 1 p, Polynomial.C (d j) * Polynomial.X ^ j
    have hpoly_eq : L + Polynomial.X ^ (p + 1) * opPertRemainderPoly E m p P u x t =
        Polynomial.X ^ (p + 1) * Q := by
      apply Polynomial.funext; intro ε
      have h1 := opPertPDEResidual_truncExpansion_eq D E m p P ε f hu x t
      rw [hQ ε] at h1
      have heval : L.eval ε = (D.eval (u 0) x t - f x t) + ∑ j ∈ Finset.Icc 1 p, ε ^ j * d j := by
        dsimp only [L]
        rw [Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_finsetSum]; congr 1
        refine Finset.sum_congr rfl fun _ _ ↦ ?_
        rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
          mul_comm]
      rw [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X,
        Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, heval]
      linarith
    have hL_coeff : ∀ j ≤ p, L.coeff j = 0 := fun j hjp ↦ by
      have hc := congrArg (fun R : Polynomial ℝ ↦ R.coeff j) hpoly_eq
      rw [Polynomial.coeff_add, Polynomial.coeff_X_pow_mul', Polynomial.coeff_X_pow_mul',
        ite_eq_right_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega), add_zero] at hc
      exact hc
    constructor
    · have h0 := hL_coeff 0 (Nat.zero_le p)
      rw [Polynomial.coeff_add, Polynomial.coeff_C_zero, Polynomial.finsetSum_coeff,
        Finset.sum_eq_zero fun i hi ↦ by
          have hi1 := (Finset.mem_Icc.mp hi).1
          rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
            ite_eq_right_iff.mpr (fun h ↦ by omega), mul_zero], add_zero] at h0
      exact sub_eq_zero.mp h0
    · intro j hj1 hjp; have hjc := hL_coeff j hjp
      rw [Polynomial.coeff_add, Polynomial.coeff_C, ite_eq_right_iff.mpr (by omega), zero_add,
        Polynomial.finsetSum_coeff, Finset.sum_eq_single j
          (fun i _ hij ↦ by
            rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
              ite_eq_right_iff.mpr (fun h ↦ absurd h.symm hij), mul_zero])
          (fun hnot ↦ absurd (Finset.mem_Icc.mpr ⟨hj1, hjp⟩) hnot),
        Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_self, mul_one] at hjc
      exact sub_eq_zero.mp hjc

/-- Domain-level equivalence between `IsOpPertHierarchySol` on $\Omega$ and pointwise
$O(\varepsilon^{p+1})$ polynomial divisibility of the operator-perturbed PDE residual. -/
theorem isOpPertHierarchySol_iff_exists_poly_residual {n : ℕ} (D E : LinearPDEOp n) (m p : ℕ)
    (P : ℕ → ℝ) (f : ℝ → ℝ → ℝ) {u : ℕ → ℝ → ℝ → ℝ}
    (hu : ∀ i ≤ p, ContDiff ℝ n (Function.uncurry (u i))) (Ω : Set (ℝ × ℝ)) :
    IsOpPertHierarchySol D E m p P f u Ω ↔
      ∀ x t, (x, t) ∈ Ω → ∃ Q : Polynomial ℝ, ∀ ε : ℝ,
        opPertPDEResidual D E m P ε f (truncExpansion p ε u) x t = ε ^ (p + 1) * Q.eval ε := by
  rw [isOpPertHierarchySol_iff]
  exact ⟨fun ⟨_, h0, hj⟩ x t hxt ↦
      (opPertHierarchy_eq_at_iff_exists_poly_residual D E m p P f hu x t).mp
        ⟨h0 x t hxt, fun j hj1 hjp ↦ hj j hj1 hjp x t hxt⟩,
    fun hall ↦ ⟨hu, fun x t hxt ↦
        ((opPertHierarchy_eq_at_iff_exists_poly_residual D E m p P f hu x t).mpr (hall x t hxt)).1,
      fun j hj1 hjp x t hxt ↦
        ((opPertHierarchy_eq_at_iff_exists_poly_residual D E m p P f hu x t).mpr
          (hall x t hxt)).2 j hj1 hjp⟩⟩

private lemma abs_eval_pertRemainderPoly_le {m p : ℕ} {P : ℕ → ℝ} {ε : ℝ}
    {u : ℕ → ℝ → ℝ → ℝ} {B M ε₀ x t : ℝ} (hu_bdd : ∀ i ≤ p, |u i x t| ≤ M)
    (hP_bdd : ∀ l ≤ m, |P l| ≤ B) (hε_bdd : |ε| ≤ ε₀) :
    |(pertRemainderPoly m p P u x t).eval ε| ≤ pertRemainderBound m p B M ε₀ := by
  have hM : 0 ≤ M := (abs_nonneg (u 0 x t)).trans (hu_bdd 0 (Nat.zero_le p))
  have hB : 0 ≤ B := (abs_nonneg (P 0)).trans (hP_bdd 0 (Nat.zero_le m))
  have hε₀ : 0 ≤ ε₀ := (abs_nonneg ε).trans hε_bdd
  rw [pertRemainderPoly_def, pertRemainderBound_def]
  rw [Polynomial.eval_finsetSum]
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

/-- Quantitative $O(|\varepsilon|^{p+1})$ residual bound for the operator-perturbed PDE: if
$(u_0, \ldots, u_p)$ solves the frozen-operator linear hierarchy on $\Omega$, $|u_i(x, t)| \le M$,
$|P_l| \le B$, and $|\varepsilon| \le \varepsilon_0$, then the perturbed nonlinear PDE residual at
$(x, t) \in \Omega$ is bounded by
$|\varepsilon|^{p+1} \bigl(|(\mathcal{E} u_p)(x, t)| +
\mathrm{pertRemainderBound}(m, p, B, M, \varepsilon_0)\bigr)$. -/
theorem abs_opPertPDEResidual_truncExpansion_le {n : ℕ} (D E : LinearPDEOp n) (m p : ℕ)
    {P : ℕ → ℝ} {ε : ℝ} {f : ℝ → ℝ → ℝ} {u : ℕ → ℝ → ℝ → ℝ} {Ω : Set (ℝ × ℝ)}
    {B M ε₀ : ℝ} {x t : ℝ} (hsol : IsOpPertHierarchySol D E m p P f u Ω) (hxt : (x, t) ∈ Ω)
    (hu_bdd : ∀ i ≤ p, |u i x t| ≤ M) (hP_bdd : ∀ l ≤ m, |P l| ≤ B) (hε_bdd : |ε| ≤ ε₀) :
    |opPertPDEResidual D E m P ε f (truncExpansion p ε u) x t| ≤
      |ε| ^ (p + 1) * (|E.eval (u p) x t| + pertRemainderBound m p B M ε₀) := by
  rcases isOpPertHierarchySol_iff.mp hsol with ⟨hu, h0, hj⟩
  rw [opPertPDEResidual_truncExpansion_eq D E m p P ε f hu x t, h0 x t hxt, sub_self, zero_add,
    Finset.sum_eq_zero fun j hj_mem ↦ by
      rcases Finset.mem_Icc.mp hj_mem with ⟨hj1, hjp⟩
      rw [hj j hj1 hjp x t hxt, sub_self, mul_zero],
    zero_add, abs_mul, abs_pow, eval_opPertRemainderPoly]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  exact (abs_add_le _ _).trans
    (add_le_add_right (abs_eval_pertRemainderPoly_le hu_bdd hP_bdd hε_bdd) _)

/-! ### 4. KPP--Fisher Diffusivity-Perturbation Specialization and Smooth Witness -/

/-- Second-order spatial diffusion perturbation operator
$\mathcal{E}_{\delta D} = -\delta D \, \partial_{xx}$, assigning $-\delta D$ to $(2, 0)$ and $0$
to all other multi-indices. -/
def diffusivityPertOp (δD : ℝ) : LinearPDEOp 2 where
  coeff α := if α = (2, 0) then fun _ _ ↦ -δD else 0

theorem diffusivityPertOp_def (δD : ℝ) :
    diffusivityPertOp δD = { coeff := fun α ↦ if α = (2, 0) then fun _ _ ↦ -δD else 0 } := by rfl

@[simp, grind =] theorem diffusivityPertOp_coeff_two_zero (δD x t : ℝ) :
    (diffusivityPertOp δD).coeff (2, 0) x t = -δD := by rfl

/-- Every multi-index other than $(2, 0)$ carries zero coefficient in `diffusivityPertOp`. -/
theorem diffusivityPertOp_coeff_of_ne (δD : ℝ) {α : ℕ × ℕ} (h20 : α ≠ (2, 0)) (x t : ℝ) :
    (diffusivityPertOp δD).coeff α x t = 0 := by simp [diffusivityPertOp, h20]

/-- Pointwise evaluation of `diffusivityPertOp δD` yields $-\delta D \, \partial_{xx} u(x, t)$. -/
@[grind =] theorem diffusivityPertOp_eval (δD : ℝ) (u : ℝ → ℝ → ℝ) (x t : ℝ) :
    (diffusivityPertOp δD).eval u x t = -δD * deriv (deriv (fun y ↦ u y t)) x := by
  rw [LinearPDEOp.eval_apply, Finset.sum_eq_single (2, 0)
    (fun α _ hα ↦ by rw [diffusivityPertOp_coeff_of_ne δD hα x t, zero_mul])
    (fun hnot ↦ absurd (mem_multiIndicesUpTo.mpr (by decide)) hnot),
    diffusivityPertOp_coeff_two_zero, partialDeriv2D_two_zero]

/-- Exact operator-perturbation decomposition for KPP--Fisher diffusivity transfer:
perturbing $D_{\mathrm{diff}} \mapsto D_{\mathrm{diff}} + \varepsilon \, \delta D$ equals
`opPertOp (kppLinearOp D_diff) (diffusivityPertOp δD) ε`. -/
theorem kppLinearOp_add_eq_opPertOp (D_diff δD ε : ℝ) :
    kppLinearOp (D_diff + ε * δD) = opPertOp (kppLinearOp D_diff) (diffusivityPertOp δD) ε := by
  ext α x t; rw [opPertOp_coeff]
  by_cases h01 : α = (0, 1)
  · subst h01
    rw [kppLinearOp_coeff_zero_one, kppLinearOp_coeff_zero_one,
      diffusivityPertOp_coeff_of_ne δD (by decide)]; ring
  · by_cases h20 : α = (2, 0)
    · subst h20
      rw [kppLinearOp_coeff_two_zero, kppLinearOp_coeff_two_zero,
        diffusivityPertOp_coeff_two_zero]; ring
    · rw [kppLinearOp_coeff_of_ne _ h01 h20, kppLinearOp_coeff_of_ne _ h01 h20,
        diffusivityPertOp_coeff_of_ne _ h20]; ring

/-- Exact residual identification: the operator-perturbed residual of the frozen KPP--Fisher
operator `kppLinearOp D_diff` with `diffusivityPertOp δD` coincides with the KPP--Fisher residual
at shifted diffusivity $D_{\mathrm{diff}} + \varepsilon \, \delta D$. -/
theorem opPertPDEResidual_kppDiffPert_eq (D_diff δD : ℝ) (n₁ n₂ : ℕ) (ε : ℝ)
    (f u : ℝ → ℝ → ℝ) (x t : ℝ) :
    opPertPDEResidual (kppLinearOp D_diff) (diffusivityPertOp δD) (n₁ + n₂)
        (kppPolyCoeff n₁ n₂) ε f u x t =
      kppFisherResidual (D_diff + ε * δD) n₁ n₂ ε f u x t := by
  rw [opPertPDEResidual_def, ← kppLinearOp_add_eq_opPertOp, nonlinearPDEResidual_kppFisher_eq]

private lemma deriv_deriv_of_hasDerivAt {f f' : ℝ → ℝ} {f'' x : ℝ}
    (hf : ∀ z, HasDerivAt f (f' z) z) (hf' : HasDerivAt f' f'' x) :
    deriv (deriv f) x = f'' := by
  rw [show deriv f = f' from funext fun z ↦ (hf z).deriv]; exact hf'.deriv

private lemma hasDerivAt_exp_neg (s : ℝ) :
    HasDerivAt (fun r ↦ Real.exp (-r)) (-Real.exp (-s)) s :=
  ((Real.hasDerivAt_exp (-s)).comp s (hasDerivAt_id s).neg).congr_deriv (by ring)

private lemma hasDerivAt_sin_const_mul (a x : ℝ) :
    HasDerivAt (fun y ↦ Real.sin (a * y)) (a * Real.cos (a * x)) x :=
  ((Real.hasDerivAt_sin (a * x)).comp x ((hasDerivAt_id x).const_mul a)).congr_deriv (by ring)

private lemma hasDerivAt_cos_const_mul (a x : ℝ) :
    HasDerivAt (fun y ↦ Real.cos (a * y)) (-a * Real.sin (a * x)) x :=
  ((Real.hasDerivAt_cos (a * x)).comp x ((hasDerivAt_id x).const_mul a)).congr_deriv (by ring)

/-- Explicit smooth non-constant modes solving the first-order diffusivity-perturbed KPP--Fisher
hierarchy ($D_{\mathrm{diff}} = 1$, perturbation $\delta D \in \mathbb{R}$, $n_1 = n_2 = 1$,
$f = 0$): $u_0(x, t) = e^{-t} \sin x$,
$u_1(x, t) = (1 - \delta D) t e^{-t} \sin x + \frac{1}{4}(e^{-2t} - 1) +
\frac{1}{4}(e^{-2t} - e^{-4t}) \cos(2x)$, and $u_j \equiv 0$ for $j \ge 2$. -/
def kppDiffPertMode (δD : ℝ) : ℕ → ℝ → ℝ → ℝ
  | 0, x, t => Real.exp (-t) * Real.sin x
  | 1, x, t =>
      (1 - δD) * t * Real.exp (-t) * Real.sin x + (1 / 4) * (Real.exp (-2 * t) - 1) +
        (1 / 4) * (Real.exp (-2 * t) - Real.exp (-4 * t)) * Real.cos (2 * x)
  | _ + 2, _, _ => 0

@[simp, grind =] theorem kppDiffPertMode_zero (δD x t : ℝ) :
    kppDiffPertMode δD 0 x t = Real.exp (-t) * Real.sin x := by rfl

@[simp, grind =] theorem kppDiffPertMode_one (δD x t : ℝ) :
    kppDiffPertMode δD 1 x t =
      (1 - δD) * t * Real.exp (-t) * Real.sin x + (1 / 4) * (Real.exp (-2 * t) - 1) +
        (1 / 4) * (Real.exp (-2 * t) - Real.exp (-4 * t)) * Real.cos (2 * x) := by rfl

@[simp, grind =] theorem kppDiffPertMode_add_two (δD : ℝ) (j : ℕ) (x t : ℝ) :
    kppDiffPertMode δD (j + 2) x t = 0 := by rfl

/-- At zero diffusivity shift ($\delta D = 0$), `kppDiffPertMode 0` recovers `kppTrigMode`. -/
theorem kppDiffPertMode_zero_shift : kppDiffPertMode 0 = kppTrigMode := by
  funext i x t
  match i with
  | 0 => rfl
  | 1 => simp [kppDiffPertMode_one, kppTrigMode_one]
  | _ + 2 => rfl

/-- Every mode `kppDiffPertMode δD i` is $C^k$ (including real-analytic $k = \top$) on
$\mathbb{R}^2$. -/
theorem contDiff_kppDiffPertMode (δD : ℝ) (i : ℕ) (k : ℕ∞ω) :
    ContDiff ℝ k (Function.uncurry (kppDiffPertMode δD i)) := by
  match i with
  | 0 => exact contDiff_kppTrigMode 0 k
  | 1 =>
    have hsplit : Function.uncurry (kppDiffPertMode δD 1) =
        fun q : ℝ × ℝ ↦ Function.uncurry (kppTrigMode 1) q -
          δD * (q.2 * Real.exp (-q.2) * Real.sin q.1) := by
      ext ⟨x, t⟩; change kppDiffPertMode δD 1 x t = kppTrigMode 1 x t - _; simp; ring
    rw [hsplit]
    exact (contDiff_kppTrigMode 1 k).sub
      (contDiff_const.mul ((contDiff_snd.mul contDiff_snd.neg.exp).mul contDiff_fst.sin))
  | _ + 2 => exact contDiff_const

/-- Initial values of `kppDiffPertMode δD`: $u_0(x, 0) = \sin x$ and homogeneous
$u_1(x, 0) = 0$. -/
theorem kppDiffPertMode_initial_values (δD x : ℝ) :
    kppDiffPertMode δD 0 x 0 = Real.sin x ∧ kppDiffPertMode δD 1 x 0 = 0 := by
  simp [kppDiffPertMode_zero, kppDiffPertMode_one]

/-- For every $\varepsilon, \delta D \in \mathbb{R}$, the first-order truncated expansion of
`kppDiffPertMode δD` preserves the initial profile $u^{[1]}(x, 0) = \sin x$. -/
theorem truncExpansion_kppDiffPertMode_at_zero (δD ε x : ℝ) :
    truncExpansion 1 ε (kppDiffPertMode δD) x 0 = Real.sin x := by
  refine truncExpansion_initial_cond ε (S := Set.univ)
    (fun y _ ↦ (kppDiffPertMode_initial_values δD y).1)
    (fun i hi1 hip y _ ↦ ?_) x trivial
  obtain rfl : i = 1 := by omega
  exact (kppDiffPertMode_initial_values δD y).2

/-- For every diffusivity shift $\delta D \in \mathbb{R}$, `kppDiffPertMode δD` solves the
frozen-operator first-order KPP--Fisher hierarchy on all of $\mathbb{R}^2$. -/
theorem isOpPertHierarchySol_kppDiffPertMode (δD : ℝ) :
    IsOpPertHierarchySol (kppLinearOp 1) (diffusivityPertOp δD) 2 1 (kppPolyCoeff 1 1)
      0 (kppDiffPertMode δD) Set.univ := by
  rcases isPerturbativeHierarchySol_iff.mp isPerturbativeHierarchySol_kppTrigMode with
    ⟨_, htrig0, htrig1⟩
  rw [isOpPertHierarchySol_iff]
  refine ⟨fun i _ ↦ contDiff_kppDiffPertMode δD i (2 : ℕ), fun x t _ ↦ htrig0 x t trivial,
    fun j hj1 hjp x t _ ↦ ?_⟩
  obtain rfl : j = 1 := by omega
  let g : ℝ → ℝ → ℝ := fun y s ↦ s * Real.exp (-s) * Real.sin y
  have hg_cd : ContDiff ℝ (2 : ℕ) (Function.uncurry g) :=
    (contDiff_snd.mul contDiff_snd.neg.exp).mul contDiff_fst.sin
  have hu1_eq : kppDiffPertMode δD 1 = kppTrigMode 1 - δD • g := by
    ext y s; simp [kppDiffPertMode_one, kppTrigMode_one, g]; ring
  have hDg : (kppLinearOp 1).eval g x t = Real.exp (-t) * Real.sin x := by
    rw [kppLinearOp_eval]
    have hdt : deriv (fun s ↦ g x s) t =
        (1 * Real.exp (-t) + t * (-Real.exp (-t))) * Real.sin x :=
      (((hasDerivAt_id t).mul (hasDerivAt_exp_neg t)).mul_const (Real.sin x)).deriv
    have hdx : deriv (deriv (fun y ↦ g y t)) x = t * Real.exp (-t) * (-Real.sin x) :=
      deriv_deriv_of_hasDerivAt (f' := fun z ↦ t * Real.exp (-t) * Real.cos z)
        (fun z ↦ (Real.hasDerivAt_sin z).const_mul (t * Real.exp (-t)))
        (((Real.hasDerivAt_cos x).const_mul (t * Real.exp (-t))).congr_deriv (by ring))
    rw [hdt, hdx]; ring
  have hEu0 : (diffusivityPertOp δD).eval (kppDiffPertMode δD 0) x t =
      δD * Real.exp (-t) * Real.sin x := by
    rw [diffusivityPertOp_eval]
    have hdx : deriv (deriv (fun y ↦ kppDiffPertMode δD 0 y t)) x =
        -Real.exp (-t) * Real.sin x :=
      deriv_deriv_of_hasDerivAt (f' := fun z ↦ Real.exp (-t) * Real.cos z)
        (fun z ↦ (Real.hasDerivAt_sin z).const_mul (Real.exp (-t)))
        (((Real.hasDerivAt_cos x).const_mul (Real.exp (-t))).congr_deriv (by ring))
    rw [hdx]; ring
  have htrig1' : (kppLinearOp 1).eval (kppTrigMode 1) x t =
      pertForcing 2 1 1 (kppPolyCoeff 1 1) (kppDiffPertMode δD) x t := by
    rw [htrig1 1 le_rfl le_rfl x t trivial, pertForcing_one, pertForcing_one]; rfl
  rw [hu1_eq, (kppLinearOp 1).eval_sub (contDiff_kppTrigMode 1 (2 : ℕ))
    (contDiff_const.mul hg_cd), (kppLinearOp 1).eval_smul, htrig1', hDg,
    opPertForcing_apply, hEu0]; ring

private lemma abs_t_exp_neg_sin_le {x t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    |t * Real.exp (-t) * Real.sin x| ≤ 1 := by
  have hexp1 : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hexp1_pos : 0 ≤ Real.exp (-t) := (Real.exp_pos _).le
  rw [abs_mul, abs_mul, abs_of_nonneg ht0, abs_of_nonneg hexp1_pos]
  have ht_exp : t * Real.exp (-t) ≤ 1 := by nlinarith
  linarith [mul_le_mul ht_exp (Real.abs_sin_le_one x) (abs_nonneg _) zero_le_one]

private lemma abs_exp_diff_cos_le {x t : ℝ} (ht0 : 0 ≤ t) :
    |(Real.exp (-2 * t) - Real.exp (-4 * t)) * Real.cos (2 * x)| ≤ 1 := by
  have hexp2 : Real.exp (-2 * t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hexp4_le : Real.exp (-4 * t) ≤ Real.exp (-2 * t) := Real.exp_le_exp.mpr (by linarith)
  have hexp4_pos : 0 ≤ Real.exp (-4 * t) := (Real.exp_pos _).le
  rw [abs_mul, abs_of_nonneg (by linarith : 0 ≤ Real.exp (-2 * t) - Real.exp (-4 * t))]
  have hdiff : Real.exp (-2 * t) - Real.exp (-4 * t) ≤ 1 := by linarith
  linarith [mul_le_mul hdiff (Real.abs_cos_le_one (2 * x)) (abs_nonneg _) zero_le_one]

private lemma abs_kppDiffPertMode_le (δD : ℝ) {i : ℕ} (hi : i ≤ 1) {x t : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    |kppDiffPertMode δD i x t| ≤ 1 + |1 - δD| := by
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hi with rfl | rfl
  · have hexp1 : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    rw [kppDiffPertMode_zero, abs_mul, abs_of_nonneg (Real.exp_pos _).le]
    have hb := mul_le_mul hexp1 (Real.abs_sin_le_one x) (abs_nonneg _) zero_le_one
    linarith [abs_nonneg (1 - δD)]
  · rw [kppDiffPertMode_one]
    have hb1 : |(1 - δD) * t * Real.exp (-t) * Real.sin x| ≤ |1 - δD| := by
      rw [show (1 - δD) * t * Real.exp (-t) * Real.sin x =
        (1 - δD) * (t * Real.exp (-t) * Real.sin x) by ring, abs_mul]
      linarith [mul_le_mul_of_nonneg_left (abs_t_exp_neg_sin_le (x :=
        x) ht0 ht1) (abs_nonneg (1 - δD))]
    have hexp2 : Real.exp (-2 * t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    have hexp2_pos : 0 ≤ Real.exp (-2 * t) := (Real.exp_pos _).le
    have hb2 : |(1 / 4 : ℝ) * (Real.exp (-2 * t) - 1)| ≤ 1 / 4 := by
      rw [abs_mul, show |(1 / 4 : ℝ)| = 1 / 4 by norm_num,
        abs_of_nonpos (by linarith : Real.exp (-2 * t) - 1 ≤ 0)]; linarith
    have hb3 : |(1 / 4 : ℝ) * (Real.exp (-2 * t) - Real.exp (-4 * t)) * Real.cos (2 * x)| ≤
        1 / 4 := by
      rw [mul_assoc, abs_mul, show |(1 / 4 : ℝ)| = 1 / 4 by norm_num]
      linarith [abs_exp_diff_cos_le (x := x) ht0]
    have htri1 := abs_add_le
      ((1 - δD) * t * Real.exp (-t) * Real.sin x + (1 / 4) * (Real.exp (-2 * t) - 1))
      ((1 / 4) * (Real.exp (-2 * t) - Real.exp (-4 * t)) * Real.cos (2 * x))
    have htri2 := abs_add_le
      ((1 - δD) * t * Real.exp (-t) * Real.sin x) ((1 / 4) * (Real.exp (-2 * t) - 1))
    linarith

private lemma abs_diffusivityPertOp_kppDiffPertMode_one_le (δD : ℝ) {x t : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    |(diffusivityPertOp δD).eval (kppDiffPertMode δD 1) x t| ≤ |δD| * (1 + |1 - δD|) := by
  rw [diffusivityPertOp_eval]
  have hdx : deriv (deriv (fun y ↦ kppDiffPertMode δD 1 y t)) x =
      (1 - δD) * t * Real.exp (-t) * (-Real.sin x) +
        (1 / 4) * (Real.exp (-2 * t) - Real.exp (-4 * t)) * (-4 * Real.cos (2 * x)) := by
    refine deriv_deriv_of_hasDerivAt
      (f' := fun z ↦ (1 - δD) * t * Real.exp (-t) * Real.cos z + 0 +
        (1 / 4) * (Real.exp (-2 * t) - Real.exp (-4 * t)) * (-2 * Real.sin (2 * z)))
      (fun z ↦ (((Real.hasDerivAt_sin z).const_mul ((1 - δD) * t * Real.exp (-t))).add
        (hasDerivAt_const z ((1 / 4) * (Real.exp (-2 * t) - 1)))).add
        ((hasDerivAt_cos_const_mul 2 z).const_mul
          ((1 / 4) * (Real.exp (-2 * t) - Real.exp (-4 * t))))) ?_
    have h3 : HasDerivAt
        (fun z ↦ (1 / 4) * (Real.exp (-2 * t) - Real.exp (-4 * t)) * (-2 * Real.sin (2 * z)))
        ((1 / 4) * (Real.exp (-2 * t) - Real.exp (-4 * t)) * (-4 * Real.cos (2 * x))) x :=
      (((hasDerivAt_sin_const_mul 2 x).const_mul (-2)).const_mul
        ((1 / 4) * (Real.exp (-2 * t) - Real.exp (-4 * t)))).congr_deriv (by ring)
    exact ((((Real.hasDerivAt_cos x).const_mul ((1 - δD) * t * Real.exp (-t))).add
      (hasDerivAt_const x (0 : ℝ))).add h3).congr_deriv (by ring)
  rw [hdx, abs_mul, abs_neg]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg δD)
  have hb1 : |(1 - δD) * t * Real.exp (-t) * (-Real.sin x)| ≤ |1 - δD| := by
    rw [show (1 - δD) * t * Real.exp (-t) * (-Real.sin x) =
      -(1 - δD) * (t * Real.exp (-t) * Real.sin x) by ring, abs_mul, abs_neg]
    linarith [mul_le_mul_of_nonneg_left (abs_t_exp_neg_sin_le (x :=
      x) ht0 ht1) (abs_nonneg (1 - δD))]
  have hb2 : |(1 / 4 : ℝ) * (Real.exp (-2 * t) - Real.exp (-4 * t)) * (-4 * Real.cos (2 * x))| ≤
      1 := by
    rw [show (1 / 4 : ℝ) * (Real.exp (-2 * t) - Real.exp (-4 * t)) * (-4 * Real.cos (2 * x)) =
      -((Real.exp (-2 * t) - Real.exp (-4 * t)) * Real.cos (2 * x)) by ring, abs_neg]
    exact abs_exp_diff_cos_le ht0
  linarith [abs_add_le ((1 - δD) * t * Real.exp (-t) * (-Real.sin x))
    ((1 / 4) * (Real.exp (-2 * t) - Real.exp (-4 * t)) * (-4 * Real.cos (2 * x)))]

/-- Quantitative $O(|\varepsilon|^2)$ KPP--Fisher PDE residual bound at shifted diffusivity
$1 + \varepsilon \, \delta D$ for the frozen-operator transfer expansion
`truncExpansion 1 ε (kppDiffPertMode δD)` on $[0, 2] \times [0, 1]$ for all
$|\varepsilon| \le \varepsilon_0$. -/
theorem abs_kppFisherResidual_kppDiffPertMode_le {δD ε ε₀ x t : ℝ} (hε : |ε| ≤ ε₀)
    (hxt : (x, t) ∈ Set.Icc (0 : ℝ) 2 ×ˢ Set.Icc (0 : ℝ) 1) :
    |kppFisherResidual (1 + ε * δD) 1 1 ε 0 (truncExpansion 1 ε (kppDiffPertMode δD)) x t| ≤
      |ε| ^ 2 * (|δD| * (1 + |1 - δD|) + pertRemainderBound 2 1 1 (1 + |1 - δD|) ε₀) := by
  rw [← opPertPDEResidual_kppDiffPert_eq]
  have hres := abs_opPertPDEResidual_truncExpansion_le (kppLinearOp 1) (diffusivityPertOp δD) 2 1
    (isOpPertHierarchySol_kppDiffPertMode δD) (Set.mem_univ (x, t))
    (fun i hi ↦ abs_kppDiffPertMode_le δD hi hxt.2.1 hxt.2.2)
    (fun l _ ↦ abs_kppPolyCoeff_le_one 1 1 l) hε
  refine hres.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  exact add_le_add_left (abs_diffusivityPertOp_kppDiffPertMode_one_le δD hxt.2.1 hxt.2.2) _

end Papers.arxiv_2511_11137

end
