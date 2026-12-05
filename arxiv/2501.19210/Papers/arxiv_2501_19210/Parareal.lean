module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ignace Bossuyt, Giovanni Samaey, Stefan
   Vandewalle, “Convergence of the micro-macro Parareal Method for a Linear Scale-Separated
   Ornstein-Uhlenbeck SDE: extended version”, arXiv:2501.19210,
   https://arxiv.org/abs/2501.19210. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Module.LinearMap.End
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.Floor.Semiring
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Fintype.Fin
public import Mathlib.LinearAlgebra.Prod
public import Mathlib.Order.Interval.Finset.Nat

import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# General and Affine Micro-Macro Parareal Theory

This module formalizes under standard Lean axioms the general step-indexed micro-macro Parareal
iteration, coupling-operator consistency, classical Parareal exact finite-step termination, affine
propagator error propagation and inhomogeneity cancellation, zeroth-iteration rollout formulas,
errata counterexamples for printed formulas in `arXiv:2501.19210v1`, and the abstract even/odd
scale-separation exponent induction engine underlying the multiscale convergence bounds.

## Main declarations

- `Papers.«arxiv-2501.19210».pararealState`, `Papers.«arxiv-2501.19210».pararealMacro`,
  `Papers.«arxiv-2501.19210».pararealMicro`, `Papers.«arxiv-2501.19210».exactMicro`,
  `Papers.«arxiv-2501.19210».pararealMacroError`, `Papers.«arxiv-2501.19210».pararealMicroError`,
  `Papers.«arxiv-2501.19210».pararealStep`:
  general micro-macro Parareal recursion, sweep operator, reference rollout, and error sequences.
- `Papers.«arxiv-2501.19210».restrict_pararealMicro_eq_pararealMacro`,
  `Papers.«arxiv-2501.19210».pararealMacroError_eq_restrict_pararealMicroError`,
  `Papers.«arxiv-2501.19210».classicalParareal_exact_of_le`,
  `Papers.«arxiv-2501.19210».classicalParareal_microError_eq_zero_of_le`:
  restriction-lifting-matching consistency and exact finite-step termination of classical Parareal
  after $k \ge n$ iterations for arbitrary time-dependent propagators.
- `Papers.«arxiv-2501.19210».affineProp`,
  `Papers.«arxiv-2501.19210».pararealMacro_affine_succ_succ`,
  `Papers.«arxiv-2501.19210».pararealMacro_affine_succ_eq`,
  `Papers.«arxiv-2501.19210».pararealMacroError_affine_succ_eq_first`,
  `Papers.«arxiv-2501.19210».pararealMacroError_affine_succ_eq_second`,
  `Papers.«arxiv-2501.19210».pararealMacroError_affine_succ_eq_second_sub`:
  affine propagators $v \mapsto A v + B_n$ and repaired macro iterate and macro error summation
  identities for iterations $k + 1 \ge 1$.
- `Papers.«arxiv-2501.19210».pararealStep_affine_coarse_eq_linear`,
  `Papers.«arxiv-2501.19210».pararealMacro_affine_succ_congr_of_prev_eq`,
  `Papers.«arxiv-2501.19210».pararealMicroError_affine_succ_succ`,
  `Papers.«arxiv-2501.19210».pararealError_affine_succ_eq_homogeneous_step`:
  coarse-inhomogeneity cancellation and exact equivalence between the inhomogeneous affine error
  recursion and the homogeneous linear Parareal sweep.
- `Papers.«arxiv-2501.19210».pararealMacro_affine_zero_eq`,
  `Papers.«arxiv-2501.19210».exactMicro_affine_eq`,
  `Papers.«arxiv-2501.19210».pararealMacroError_affine_zero_eq`:
  explicit zeroth-iteration rollout and macro error formulas exhibiting dependence on forcing at
  $k = 0$.
- `Papers.«arxiv-2501.19210».errata_eq13_counterexample`,
  `Papers.«arxiv-2501.19210».errata_eq14_first_counterexample`,
  `Papers.«arxiv-2501.19210».errata_eq14_nested_sum_counterexample`:
  concrete dissipative scalar counterexamples demonstrating the typographical discrepancies in the
  printed affine recursion formulas of `arXiv:2501.19210v1`.
- `Papers.«arxiv-2501.19210».pararealEqConst`, `Papers.«arxiv-2501.19210».pararealInitConst`,
  `Papers.«arxiv-2501.19210».coupled_error_bound_equilibrium`,
  `Papers.«arxiv-2501.19210».coupled_error_bound_equilibrium_sup`,
  `Papers.«arxiv-2501.19210».coupled_error_bound_initLift`,
  `Papers.«arxiv-2501.19210».coupled_error_bound_initLift_sup`:
  $\epsilon$-independent positive error constants and coupled induction engines establishing
  $O(\epsilon^{1 + \lceil k/2 \rceil})$ / $O(\epsilon^{1 + \lfloor k/2 \rfloor})$ rates under
  equilibrium lifting and $O(\epsilon^{\lceil (k+1)/2 \rceil})$ /
  $O(\epsilon^{\lfloor (k+1)/2 \rfloor})$ rates under initial-condition lifting.

## Source correspondence

- Section 2 (`abstract_and_intro.tex`, Equations (1)–(2)): `pararealState`, `pararealMacro`,
  `pararealMicro`, `restrict_pararealMicro_eq_pararealMacro`, `classicalParareal_exact_of_le`.
- Section 2.2–2.3 (`the_rest.tex`, Equations (6)–(11) and convergence table): `prodRestrict`,
  `prodMatchOp`, `coupled_error_bound_equilibrium`, `coupled_error_bound_initLift`.
- Section 3 and Appendix A (`the_rest.tex`, Lemma 4, Equations (13)–(17); `appendices.tex`,
  Equations (62)–(63)): `affineProp`, `pararealMacro_affine_succ_eq`,
  `pararealMacroError_affine_succ_eq_first`, `pararealMacroError_affine_succ_eq_second`,
  `pararealError_affine_succ_eq_homogeneous_step`, `pararealMacro_affine_zero_eq`,
  `exactMicro_affine_eq`, `pararealMacroError_affine_zero_eq`.
-/

public section

namespace Papers.arxiv_2501_19210

/-! ### Part 1: General Micro-Macro Parareal Iteration -/

section GeneralParareal

variable {M U : Type*}

/-- Coupled macro-micro state `(X_n^k, u_n^k)` of the general step-indexed micro-macro Parareal
algorithm at iteration `k` and time step `n`. -/
def pararealState [AddCommGroup M] (C : ℕ → M → M) (F : ℕ → U → U) (R : U → M)
    (L : M → U) (matchOp : M → U → U) (X₀ : M) (u₀ : U) : ℕ → ℕ → M × U
  | 0, 0 => (X₀, u₀)
  | 0, n + 1 =>
      let Xnext := C n (pararealState C F R L matchOp X₀ u₀ 0 n).1; (Xnext, L Xnext)
  | _ + 1, 0 => (X₀, u₀)
  | k + 1, n + 1 =>
      let prev := pararealState C F R L matchOp X₀ u₀ k n
      let cur := pararealState C F R L matchOp X₀ u₀ (k + 1) n
      let fine := F n prev.2
      let Xnext := C n cur.1 + R fine - C n prev.1
      (Xnext, matchOp Xnext fine)

/-- Explicit case-split unfolding formula for `pararealState`. -/
theorem pararealState_def [AddCommGroup M] (C : ℕ → M → M) (F : ℕ → U → U) (R : U → M)
    (L : M → U) (matchOp : M → U → U) (X₀ : M) (u₀ : U) (k n : ℕ) :
    pararealState C F R L matchOp X₀ u₀ k n =
      match k, n with
      | 0, 0 => (X₀, u₀)
      | 0, m + 1 => let Xnext := C m (pararealState C F R L matchOp X₀ u₀ 0 m).1; (Xnext, L Xnext)
      | _ + 1, 0 => (X₀, u₀)
      | j + 1, m + 1 =>
          let prev := pararealState C F R L matchOp X₀ u₀ j m
          let cur := pararealState C F R L matchOp X₀ u₀ (j + 1) m
          let fine := F m prev.2
          let Xnext := C m cur.1 + R fine - C m prev.1
          (Xnext, matchOp Xnext fine) := by cases k <;> cases n <;> simp [pararealState]

/-- At time step `n = 0`, `pararealState` equals `(X₀, u₀)` at every Parareal iteration `k`. -/
@[simp, grind =]
theorem pararealState_zero_right [AddCommGroup M] (C : ℕ → M → M) (F : ℕ → U → U)
    (R : U → M) (L : M → U) (matchOp : M → U → U) (X₀ : M) (u₀ : U) (k : ℕ) :
    pararealState C F R L matchOp X₀ u₀ k 0 = (X₀, u₀) := by cases k <;> simp [pararealState]

/-- Zeroth-iteration step recursion for `pararealState` at `n + 1`. -/
@[simp, grind =]
theorem pararealState_zero_succ [AddCommGroup M] (C : ℕ → M → M) (F : ℕ → U → U)
    (R : U → M) (L : M → U) (matchOp : M → U → U) (X₀ : M) (u₀ : U) (n : ℕ) :
    pararealState C F R L matchOp X₀ u₀ 0 (n + 1) =
      (C n (pararealState C F R L matchOp X₀ u₀ 0 n).1,
        L (C n (pararealState C F R L matchOp X₀ u₀ 0 n).1)) := by rw [pararealState]

/-- Predictor-corrector step recursion for `pararealState` at iteration `k + 1` and step `n + 1`. -/
@[simp, grind =]
theorem pararealState_succ_succ [AddCommGroup M] (C : ℕ → M → M) (F : ℕ → U → U)
    (R : U → M) (L : M → U) (matchOp : M → U → U) (X₀ : M) (u₀ : U) (k n : ℕ) :
    pararealState C F R L matchOp X₀ u₀ (k + 1) (n + 1) =
      let prev := pararealState C F R L matchOp X₀ u₀ k n
      let cur := pararealState C F R L matchOp X₀ u₀ (k + 1) n
      let fine := F n prev.2
      let Xnext := C n cur.1 + R fine - C n prev.1
      (Xnext, matchOp Xnext fine) := by rw [pararealState]

/-- Macro iterate `X_n^k` of the micro-macro Parareal algorithm at iteration `k` and step `n`. -/
def pararealMacro [AddCommGroup M] (C : ℕ → M → M) (F : ℕ → U → U) (R : U → M)
    (L : M → U) (matchOp : M → U → U) (X₀ : M) (u₀ : U) (k n : ℕ) : M :=
  (pararealState C F R L matchOp X₀ u₀ k n).1

/-- Micro iterate `u_n^k` of the micro-macro Parareal algorithm at iteration `k` and step `n`. -/
def pararealMicro [AddCommGroup M] (C : ℕ → M → M) (F : ℕ → U → U) (R : U → M)
    (L : M → U) (matchOp : M → U → U) (X₀ : M) (u₀ : U) (k n : ℕ) : U :=
  (pararealState C F R L matchOp X₀ u₀ k n).2

/-- Unfolding lemma for `pararealMacro`. -/
theorem pararealMacro_def [AddCommGroup M] (C : ℕ → M → M) (F : ℕ → U → U) (R : U → M)
    (L : M → U) (matchOp : M → U → U) (X₀ : M) (u₀ : U) (k n : ℕ) :
    pararealMacro C F R L matchOp X₀ u₀ k n = (pararealState C F R L matchOp X₀ u₀ k n).1 := by rfl

/-- Unfolding lemma for `pararealMicro`. -/
theorem pararealMicro_def [AddCommGroup M] (C : ℕ → M → M) (F : ℕ → U → U) (R : U → M)
    (L : M → U) (matchOp : M → U → U) (X₀ : M) (u₀ : U) (k n : ℕ) :
    pararealMicro C F R L matchOp X₀ u₀ k n = (pararealState C F R L matchOp X₀ u₀ k n).2 := by rfl

/-- At time step `n = 0`, `pararealMacro` equals `X₀` for every iteration `k`. -/
@[simp, grind =]
theorem pararealMacro_zero_right [AddCommGroup M] (C : ℕ → M → M) (F : ℕ → U → U)
    (R : U → M) (L : M → U) (matchOp : M → U → U) (X₀ : M) (u₀ : U) (k : ℕ) :
    pararealMacro C F R L matchOp X₀ u₀ k 0 = X₀ := by simp [pararealMacro]

/-- At time step `n = 0`, `pararealMicro` equals `u₀` for every iteration `k`. -/
@[simp, grind =]
theorem pararealMicro_zero_right [AddCommGroup M] (C : ℕ → M → M) (F : ℕ → U → U)
    (R : U → M) (L : M → U) (matchOp : M → U → U) (X₀ : M) (u₀ : U) (k : ℕ) :
    pararealMicro C F R L matchOp X₀ u₀ k 0 = u₀ := by simp [pararealMicro]

/-- Initial macro value at `k = 0, n = 0`. -/
theorem pararealMacro_zero_zero [AddCommGroup M] (C : ℕ → M → M) (F : ℕ → U → U)
    (R : U → M) (L : M → U) (matchOp : M → U → U) (X₀ : M) (u₀ : U) :
    pararealMacro C F R L matchOp X₀ u₀ 0 0 = X₀ := pararealMacro_zero_right C F R L matchOp X₀ u₀ 0

/-- Initial micro value at `k = 0, n = 0`. -/
theorem pararealMicro_zero_zero [AddCommGroup M] (C : ℕ → M → M) (F : ℕ → U → U)
    (R : U → M) (L : M → U) (matchOp : M → U → U) (X₀ : M) (u₀ : U) :
    pararealMicro C F R L matchOp X₀ u₀ 0 0 = u₀ := pararealMicro_zero_right C F R L matchOp X₀ u₀ 0

/-- Initial macro value at `k + 1, n = 0`. -/
theorem pararealMacro_succ_zero [AddCommGroup M] (C : ℕ → M → M) (F : ℕ → U → U)
    (R : U → M) (L : M → U) (matchOp : M → U → U) (X₀ : M) (u₀ : U) (k : ℕ) :
    pararealMacro C F R L matchOp X₀ u₀ (k + 1) 0 = X₀ :=
  pararealMacro_zero_right C F R L matchOp X₀ u₀ (k + 1)

/-- Initial micro value at `k + 1, n = 0`. -/
theorem pararealMicro_succ_zero [AddCommGroup M] (C : ℕ → M → M) (F : ℕ → U → U)
    (R : U → M) (L : M → U) (matchOp : M → U → U) (X₀ : M) (u₀ : U) (k : ℕ) :
    pararealMicro C F R L matchOp X₀ u₀ (k + 1) 0 = u₀ :=
  pararealMicro_zero_right C F R L matchOp X₀ u₀ (k + 1)

/-- Zeroth-iteration coarse rollout step for `pararealMacro`. -/
@[simp, grind =]
theorem pararealMacro_zero_succ [AddCommGroup M] (C : ℕ → M → M) (F : ℕ → U → U)
    (R : U → M) (L : M → U) (matchOp : M → U → U) (X₀ : M) (u₀ : U) (n : ℕ) :
    pararealMacro C F R L matchOp X₀ u₀ 0 (n + 1) =
      C n (pararealMacro C F R L matchOp X₀ u₀ 0 n) := by simp [pararealMacro]

/-- Zeroth-iteration lifting step for `pararealMicro`. -/
@[simp, grind =]
theorem pararealMicro_zero_succ [AddCommGroup M] (C : ℕ → M → M) (F : ℕ → U → U)
    (R : U → M) (L : M → U) (matchOp : M → U → U) (X₀ : M) (u₀ : U) (n : ℕ) :
    pararealMicro C F R L matchOp X₀ u₀ 0 (n + 1) =
      L (pararealMacro C F R L matchOp X₀ u₀ 0 (n + 1)) := by simp [pararealMicro, pararealMacro]

/-- Predictor-corrector macro update for `pararealMacro` at iteration `k + 1` and step `n + 1`. -/
@[simp, grind =]
theorem pararealMacro_succ_succ [AddCommGroup M] (C : ℕ → M → M) (F : ℕ → U → U)
    (R : U → M) (L : M → U) (matchOp : M → U → U) (X₀ : M) (u₀ : U) (k n : ℕ) :
    pararealMacro C F R L matchOp X₀ u₀ (k + 1) (n + 1) =
      C n (pararealMacro C F R L matchOp X₀ u₀ (k + 1) n) +
        R (F n (pararealMicro C F R L matchOp X₀ u₀ k n)) -
        C n (pararealMacro C F R L matchOp X₀ u₀ k n) := by simp [pararealMacro, pararealMicro]

/-- Matching micro update for `pararealMicro` at iteration `k + 1` and step `n + 1`. -/
@[simp, grind =]
theorem pararealMicro_succ_succ [AddCommGroup M] (C : ℕ → M → M) (F : ℕ → U → U)
    (R : U → M) (L : M → U) (matchOp : M → U → U) (X₀ : M) (u₀ : U) (k n : ℕ) :
    pararealMicro C F R L matchOp X₀ u₀ (k + 1) (n + 1) =
      matchOp (pararealMacro C F R L matchOp X₀ u₀ (k + 1) (n + 1))
        (F n (pararealMicro C F R L matchOp X₀ u₀ k n)) := by simp [pararealMacro, pararealMicro]

/-- Single-iteration Parareal sweep operator advancing `prev : ℕ → M × U` from `(X₀, u₀)`. -/
def pararealStep [AddCommGroup M] (C : ℕ → M → M) (F : ℕ → U → U) (R : U → M)
    (matchOp : M → U → U) (X₀ : M) (u₀ : U) (prev : ℕ → M × U) : ℕ → M × U
  | 0 => (X₀, u₀)
  | n + 1 =>
      let cur := pararealStep C F R matchOp X₀ u₀ prev n; let fine := F n (prev n).2
      let Xnext := C n cur.1 + R fine - C n (prev n).1; (Xnext, matchOp Xnext fine)

/-- Case-split unfolding formula for `pararealStep`. -/
theorem pararealStep_def [AddCommGroup M] (C : ℕ → M → M) (F : ℕ → U → U) (R : U → M)
    (matchOp : M → U → U) (X₀ : M) (u₀ : U) (prev : ℕ → M × U) (n : ℕ) :
    pararealStep C F R matchOp X₀ u₀ prev n = match n with
      | 0 => (X₀, u₀)
      | m + 1 =>
          let cur := pararealStep C F R matchOp X₀ u₀ prev m; let fine := F m (prev m).2
          let Xnext := C m cur.1 + R fine - C m (prev m).1
          (Xnext, matchOp Xnext fine) := by cases n <;> rfl

/-- Initial value of `pararealStep` at `n = 0`. -/
@[simp, grind =]
theorem pararealStep_zero [AddCommGroup M] (C : ℕ → M → M) (F : ℕ → U → U) (R : U → M)
    (matchOp : M → U → U) (X₀ : M) (u₀ : U) (prev : ℕ → M × U) :
    pararealStep C F R matchOp X₀ u₀ prev 0 = (X₀, u₀) := by rfl

/-- Step recursion for `pararealStep` at `n + 1`. -/
@[simp, grind =]
theorem pararealStep_succ [AddCommGroup M] (C : ℕ → M → M) (F : ℕ → U → U) (R : U → M)
    (matchOp : M → U → U) (X₀ : M) (u₀ : U) (prev : ℕ → M × U) (n : ℕ) :
    pararealStep C F R matchOp X₀ u₀ prev (n + 1) =
      let cur := pararealStep C F R matchOp X₀ u₀ prev n; let fine := F n (prev n).2
      let Xnext := C n cur.1 + R fine - C n (prev n).1; (Xnext, matchOp Xnext fine) := by rfl

/-- Iteration `k + 1` of `pararealState` is obtained by applying `pararealStep` to iteration `k`. -/
theorem pararealState_succ_eq_pararealStep [AddCommGroup M] (C : ℕ → M → M) (F : ℕ → U → U)
    (R : U → M) (L : M → U) (matchOp : M → U → U) (X₀ : M) (u₀ : U) (k n : ℕ) :
    pararealState C F R L matchOp X₀ u₀ (k + 1) n =
      pararealStep C F R matchOp X₀ u₀ (pararealState C F R L matchOp X₀ u₀ k) n := by
  induction n <;> simp [*]

/-- Exact sequential fine trajectory `u_n` generated by applying `F` from `u₀`. -/
def exactMicro (F : ℕ → U → U) (u₀ : U) : ℕ → U
  | 0 => u₀
  | n + 1 => F n (exactMicro F u₀ n)

/-- Case-split unfolding formula for `exactMicro`. -/
theorem exactMicro_def (F : ℕ → U → U) (u₀ : U) (n : ℕ) :
    exactMicro F u₀ n = match n with | 0 => u₀ | m + 1 => F m (exactMicro F u₀ m) := by
  cases n <;> rfl

/-- Initial value of `exactMicro` at `n = 0`. -/
@[simp, grind =]
theorem exactMicro_zero (F : ℕ → U → U) (u₀ : U) : exactMicro F u₀ 0 = u₀ := by rfl

/-- One-step recursion for `exactMicro` at `n + 1`. -/
@[simp, grind =]
theorem exactMicro_succ (F : ℕ → U → U) (u₀ : U) (n : ℕ) :
    exactMicro F u₀ (n + 1) = F n (exactMicro F u₀ n) := by rfl

/-- Macro error `E_n^k = X_n^k - R(u_n)` against the restricted exact fine solution. -/
def pararealMacroError [AddCommGroup M] (C : ℕ → M → M) (F : ℕ → U → U) (R : U → M)
    (L : M → U) (matchOp : M → U → U) (X₀ : M) (u₀ : U) (k n : ℕ) : M :=
  pararealMacro C F R L matchOp X₀ u₀ k n - R (exactMicro F u₀ n)

/-- Unfolding lemma for `pararealMacroError`. -/
theorem pararealMacroError_def [AddCommGroup M] (C : ℕ → M → M) (F : ℕ → U → U)
    (R : U → M) (L : M → U) (matchOp : M → U → U) (X₀ : M) (u₀ : U) (k n : ℕ) :
    pararealMacroError C F R L matchOp X₀ u₀ k n =
      pararealMacro C F R L matchOp X₀ u₀ k n - R (exactMicro F u₀ n) := by rfl

/-- Micro error `e_n^k = u_n^k - u_n` against the exact fine solution. -/
def pararealMicroError [AddCommGroup M] [AddCommGroup U] (C : ℕ → M → M) (F : ℕ → U → U)
    (R : U → M) (L : M → U) (matchOp : M → U → U) (X₀ : M) (u₀ : U) (k n : ℕ) : U :=
  pararealMicro C F R L matchOp X₀ u₀ k n - exactMicro F u₀ n

/-- Unfolding lemma for `pararealMicroError`. -/
theorem pararealMicroError_def [AddCommGroup M] [AddCommGroup U] (C : ℕ → M → M)
    (F : ℕ → U → U) (R : U → M) (L : M → U) (matchOp : M → U → U) (X₀ : M) (u₀ : U) (k n : ℕ) :
    pararealMicroError C F R L matchOp X₀ u₀ k n =
      pararealMicro C F R L matchOp X₀ u₀ k n - exactMicro F u₀ n := by rfl

/-- At time step `n = 0`, the micro error vanishes identically at every iteration `k`. -/
@[simp, grind =]
theorem pararealMicroError_zero_right [AddCommGroup M] [AddCommGroup U] (C : ℕ → M → M)
    (F : ℕ → U → U) (R : U → M) (L : M → U) (matchOp : M → U → U) (X₀ : M) (u₀ : U) (k : ℕ) :
    pararealMicroError C F R L matchOp X₀ u₀ k 0 = 0 := by simp [pararealMicroError]

/-- At time step `n = 0`, the macro error vanishes whenever `X₀ = R u₀`. -/
@[simp, grind =]
theorem pararealMacroError_zero_right [AddCommGroup M] (C : ℕ → M → M) (F : ℕ → U → U)
    (R : U → M) (L : M → U) (matchOp : M → U → U) (X₀ : M) (u₀ : U) (hX₀ : X₀ = R u₀) (k : ℕ) :
    pararealMacroError C F R L matchOp X₀ u₀ k 0 = 0 := by simp [pararealMacroError, hX₀]

/-- Coupling consistency: whenever `X₀ = R u₀`, `R (L X) = X`, and `R (matchOp X v) = X`,
restricting the micro iterate recovers the macro iterate at every `(k, n)`. -/
theorem restrict_pararealMicro_eq_pararealMacro [AddCommGroup M] (C : ℕ → M → M)
    (F : ℕ → U → U) (R : U → M) (L : M → U) (matchOp : M → U → U) (X₀ : M) (u₀ : U)
    (hX₀ : X₀ = R u₀) (hRL : ∀ X, R (L X) = X) (hRM : ∀ X v, R (matchOp X v) = X) (k n : ℕ) :
    R (pararealMicro C F R L matchOp X₀ u₀ k n) = pararealMacro C F R L matchOp X₀ u₀ k n := by
  cases k <;> cases n <;> simp [hX₀, hRL, hRM]

/-- When restriction `R` is an additive group homomorphism and coupling consistency holds, the
macro error is the restriction of the micro error. -/
theorem pararealMacroError_eq_restrict_pararealMicroError [AddCommGroup M] [AddCommGroup U]
    {R_hom : Type*} [FunLike R_hom U M] [AddMonoidHomClass R_hom U M]
    (C : ℕ → M → M) (F : ℕ → U → U) (R : R_hom) (L : M → U) (matchOp : M → U → U)
    (X₀ : M) (u₀ : U) (hX₀ : X₀ = R u₀) (hRL : ∀ X, R (L X) = X)
    (hRM : ∀ X v, R (matchOp X v) = X) (k n : ℕ) :
    pararealMacroError C F R L matchOp X₀ u₀ k n =
      R (pararealMicroError C F R L matchOp X₀ u₀ k n) := by
  rw [pararealMacroError_def, pararealMicroError_def, map_sub,
    restrict_pararealMicro_eq_pararealMacro C F R L matchOp X₀ u₀ hX₀ hRL hRM]

/-- In classical Parareal (`R = id`, `L = id`, `matchOp = fun X _ ↦ X`, `X₀ = u₀`), the macro and
micro iterates coincide at every `(k, n)`. -/
theorem classicalParareal_macro_eq_micro [AddCommGroup U] (C F : ℕ → U → U) (u₀ : U) (k n : ℕ) :
    pararealMacro C F id id (fun X _ ↦ X) u₀ u₀ k n =
      pararealMicro C F id id (fun X _ ↦ X) u₀ u₀ k n := by
  simpa using (restrict_pararealMicro_eq_pararealMacro C F id id (fun X _ ↦ X) u₀ u₀
    rfl (fun _ ↦ rfl) (fun _ _ ↦ rfl) k n).symm

/-- Exact finite-step termination of classical Parareal: for arbitrary time-dependent coarse and
fine propagators `C` and `F`, the `k`-th iterate equals `exactMicro F u₀ n` for all `n ≤ k`. -/
theorem classicalParareal_exact_of_le [AddCommGroup U] (C F : ℕ → U → U) (u₀ : U)
    {k n : ℕ} (hnk : n ≤ k) :
    pararealMicro C F id id (fun X _ ↦ X) u₀ u₀ k n = exactMicro F u₀ n := by
  induction n generalizing k with
  | zero => simp
  | succ m ihm =>
      cases k with
      | zero => omega
      | succ j =>
          have hmj : m ≤ j := Nat.le_of_succ_le_succ hnk
          rw [pararealMicro_succ_succ, pararealMacro_succ_succ,
            classicalParareal_macro_eq_micro C F u₀ (j + 1) m,
            classicalParareal_macro_eq_micro C F u₀ j m, ihm hmj, ihm (Nat.le_succ_of_le hmj)]
          simp

/-- Exact finite-step termination of the macro iterate in classical Parareal for `n ≤ k`. -/
theorem classicalParareal_macro_exact_of_le [AddCommGroup U] (C F : ℕ → U → U) (u₀ : U)
    {k n : ℕ} (hnk : n ≤ k) :
    pararealMacro C F id id (fun X _ ↦ X) u₀ u₀ k n = exactMicro F u₀ n := by
  rw [classicalParareal_macro_eq_micro, classicalParareal_exact_of_le C F u₀ hnk]

/-- In classical Parareal, the micro error vanishes identically for all steps `n ≤ k`. -/
theorem classicalParareal_microError_eq_zero_of_le [AddCommGroup U] (C F : ℕ → U → U)
    (u₀ : U) {k n : ℕ} (hnk : n ≤ k) :
    pararealMicroError C F id id (fun X _ ↦ X) u₀ u₀ k n = 0 := by
  rw [pararealMicroError_def, classicalParareal_exact_of_le C F u₀ hnk, sub_self]

/-- In classical Parareal, the macro error vanishes identically for all steps `n ≤ k`. -/
theorem classicalParareal_macroError_eq_zero_of_le [AddCommGroup U] (C F : ℕ → U → U)
    (u₀ : U) {k n : ℕ} (hnk : n ≤ k) :
    pararealMacroError C F id id (fun X _ ↦ X) u₀ u₀ k n = 0 := by
  rw [pararealMacroError_def, classicalParareal_macro_exact_of_le C F u₀ hnk, id_eq, sub_self]

/-- Canonical restriction operator `(x, y) ↦ x` on a slow-fast product state space `W₁ × W₂`. -/
def prodRestrict (W₁ W₂ : Type*) [AddCommGroup W₁] [Module ℝ W₁]
    [AddCommGroup W₂] [Module ℝ W₂] : (W₁ × W₂) →ₗ[ℝ] W₁ := LinearMap.fst ℝ W₁ W₂

/-- Unfolding lemma for `prodRestrict`. -/
theorem prodRestrict_def (W₁ W₂ : Type*) [AddCommGroup W₁] [Module ℝ W₁]
    [AddCommGroup W₂] [Module ℝ W₂] : prodRestrict W₁ W₂ = LinearMap.fst ℝ W₁ W₂ := by rfl

/-- Evaluation rule for `prodRestrict`. -/
@[simp, grind =]
theorem prodRestrict_apply {W₁ W₂ : Type*} [AddCommGroup W₁] [Module ℝ W₁]
    [AddCommGroup W₂] [Module ℝ W₂] (u : W₁ × W₂) : prodRestrict W₁ W₂ u = u.1 := by rfl

/-- Canonical slow-fast matching operator `(X, (x, y)) ↦ (X, y)`. -/
def prodMatchOp {W₁ W₂ : Type*} (X : W₁) (u : W₁ × W₂) : W₁ × W₂ := (X, u.2)

/-- Unfolding lemma for `prodMatchOp`. -/
theorem prodMatchOp_def {W₁ W₂ : Type*} (X : W₁) (u : W₁ × W₂) :
    prodMatchOp X u = (X, u.2) := by rfl

/-- Evaluation rule for `prodMatchOp`. -/
@[simp, grind =]
theorem prodMatchOp_apply {W₁ W₂ : Type*} (X x : W₁) (y : W₂) :
    prodMatchOp X (x, y) = (X, y) := by rfl

/-- Jointly `ℝ`-linear representation `(X, (x, y)) ↦ (X, y)` of `prodMatchOp`. -/
def prodMatchOpLin (W₁ W₂ : Type*) [AddCommGroup W₁] [Module ℝ W₁]
    [AddCommGroup W₂] [Module ℝ W₂] : (W₁ × (W₁ × W₂)) →ₗ[ℝ] W₁ × W₂ :=
  (LinearMap.fst ℝ W₁ (W₁ × W₂)).prod
    ((LinearMap.snd ℝ W₁ W₂).comp (LinearMap.snd ℝ W₁ (W₁ × W₂)))

/-- Unfolding lemma for `prodMatchOpLin`. -/
theorem prodMatchOpLin_def (W₁ W₂ : Type*) [AddCommGroup W₁] [Module ℝ W₁]
    [AddCommGroup W₂] [Module ℝ W₂] :
    prodMatchOpLin W₁ W₂ = (LinearMap.fst ℝ W₁ (W₁ × W₂)).prod
      ((LinearMap.snd ℝ W₁ W₂).comp (LinearMap.snd ℝ W₁ (W₁ × W₂))) := by rfl

/-- Evaluation rule showing `prodMatchOpLin (X, u) = prodMatchOp X u`. -/
@[simp, grind =]
theorem prodMatchOpLin_apply {W₁ W₂ : Type*} [AddCommGroup W₁] [Module ℝ W₁]
    [AddCommGroup W₂] [Module ℝ W₂] (X : W₁) (u : W₁ × W₂) :
    prodMatchOpLin W₁ W₂ (X, u) = prodMatchOp X u := by rfl

/-- Matching consistency `(prodRestrict u, u.2) = u` for `prodRestrict` and `prodMatchOp`. -/
@[grind =]
theorem prodMatchOp_prodRestrict {W₁ W₂ : Type*} [AddCommGroup W₁] [Module ℝ W₁]
    [AddCommGroup W₂] [Module ℝ W₂] (u : W₁ × W₂) :
    prodMatchOp (prodRestrict W₁ W₂ u) u = u := by cases u; rfl

end GeneralParareal

/-! ### Part 2: Affine Propagators, Repaired Error Recursions, Zeroth Iteration & Errata -/

section AffineCoarse

variable {V M U : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup M] [Module ℝ M]

/-- Affine step propagator `v ↦ A v + B n` with linear part `A` and step-indexed forcing `B`. -/
def affineProp (A : V →ₗ[ℝ] V) (B : ℕ → V) (n : ℕ) (v : V) : V := A v + B n

/-- Unfolding lemma for `affineProp`. -/
theorem affineProp_def (A : V →ₗ[ℝ] V) (B : ℕ → V) (n : ℕ) (v : V) :
    affineProp A B n v = A v + B n := by rfl

/-- Simp evaluation rule for `affineProp`. -/
@[simp, grind =]
theorem affineProp_apply (A : V →ₗ[ℝ] V) (B : ℕ → V) (n : ℕ) (v : V) :
    affineProp A B n v = A v + B n := by rfl

/-- Homogeneous specialization of `affineProp` when the forcing `B = 0`. -/
@[grind =]
theorem affineProp_zero_forcing (A : V →ₗ[ℝ] V) (n : ℕ) (v : V) :
    affineProp A 0 n v = A v := by simp [affineProp]

/-- Complete coarse-inhomogeneity independence: `pararealStep` for `affineProp A_C B_C` coincides
identically with the homogeneous coarse sweep `affineProp A_C 0`. -/
theorem pararealStep_affine_coarse_eq_linear (A_C : M →ₗ[ℝ] M) (B_C : ℕ → M)
    (F : ℕ → U → U) (R : U → M) (matchOp : M → U → U) (X₀ : M) (u₀ : U)
    (prev : ℕ → M × U) (n : ℕ) :
    pararealStep (affineProp A_C B_C) F R matchOp X₀ u₀ prev n =
      pararealStep (affineProp A_C 0) F R matchOp X₀ u₀ prev n := by
  induction n with
  | zero => rfl
  | succ m ihm =>
      simp only [pararealStep_succ, ihm, affineProp_apply, Pi.zero_apply, add_zero]
      rw [(fun a b c d : M ↦ by abel : ∀ a b c d : M, (a + b) + c - (d + b) = a + c - d)]

/-- Coarse-forcing independence at iteration `k + 1` once previous iterates on `p < n` agree. -/
theorem pararealState_affine_succ_congr_of_prev_eq (A_C : M →ₗ[ℝ] M) (B_C₁ B_C₂ : ℕ → M)
    (F : ℕ → U → U) (R : U → M) (L₁ L₂ : M → U) (matchOp : M → U → U) (X₀ : M) (u₀ : U)
    (k₁ k₂ n : ℕ) (hprev : ∀ p < n,
      pararealState (affineProp A_C B_C₁) F R L₁ matchOp X₀ u₀ k₁ p =
        pararealState (affineProp A_C B_C₂) F R L₂ matchOp X₀ u₀ k₂ p) :
    pararealState (affineProp A_C B_C₁) F R L₁ matchOp X₀ u₀ (k₁ + 1) n =
      pararealState (affineProp A_C B_C₂) F R L₂ matchOp X₀ u₀ (k₂ + 1) n := by
  induction n with
  | zero => simp
  | succ m ihm =>
      simp only [pararealState_succ_succ, hprev m (Nat.lt_succ_self m),
        ihm fun p hp ↦ hprev p (Nat.lt_succ_of_lt hp), affineProp_apply]
      rw [(fun a c d b₁ b₂ : M ↦ by abel :
        ∀ a c d b₁ b₂ : M, (a + b₁) + c - (d + b₁) = (a + b₂) + c - (d + b₂))]

/-- Coarse-forcing independence for `pararealMacro` at iteration `k + 1` once `k`-th iterates on
`p < n` are fixed. -/
theorem pararealMacro_affine_succ_congr_of_prev_eq (A_C : M →ₗ[ℝ] M) (B_C₁ B_C₂ : ℕ → M)
    (F : ℕ → U → U) (R : U → M) (L₁ L₂ : M → U) (matchOp : M → U → U) (X₀ : M) (u₀ : U)
    (k₁ k₂ n : ℕ)
    (hMacro : ∀ p < n, pararealMacro (affineProp A_C B_C₁) F R L₁ matchOp X₀ u₀ k₁ p =
      pararealMacro (affineProp A_C B_C₂) F R L₂ matchOp X₀ u₀ k₂ p)
    (hMicro : ∀ p < n, pararealMicro (affineProp A_C B_C₁) F R L₁ matchOp X₀ u₀ k₁ p =
      pararealMicro (affineProp A_C B_C₂) F R L₂ matchOp X₀ u₀ k₂ p) :
    pararealMacro (affineProp A_C B_C₁) F R L₁ matchOp X₀ u₀ (k₁ + 1) n =
      pararealMacro (affineProp A_C B_C₂) F R L₂ matchOp X₀ u₀ (k₂ + 1) n :=
  congrArg Prod.fst <| pararealState_affine_succ_congr_of_prev_eq A_C B_C₁ B_C₂ F R L₁ L₂ matchOp
    X₀ u₀ k₁ k₂ n fun p hp ↦ Prod.ext (hMacro p hp) (hMicro p hp)

/-- Helper unrolling any affine recursion `x (n + 1) = A (x n) + B n` into an operator-power sum. -/
private theorem affine_rollout_eq (A : V →ₗ[ℝ] V) (B : ℕ → V) (x : ℕ → V)
    (hx : ∀ n, x (n + 1) = affineProp A B n (x n)) (n : ℕ) :
    x n = (A ^ n) (x 0) + ∑ p ∈ Finset.Icc 1 n, (A ^ (p - 1)) (B (n - p)) := by
  induction n with
  | zero => simp
  | succ m ihm =>
      rw [hx m, affineProp_apply, ihm, map_add, map_sum, ← mul_apply_eq_comp, ← pow_succ',
        add_assoc]
      congr 1
      rw [← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_eq_sum_range,
        ← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_eq_sum_range]
      simp only [Nat.add_sub_cancel, Nat.add_sub_cancel_left]
      have hcongr : ∑ j ∈ Finset.range (m + 1), (A ^ j) (B (m + 1 - (1 + j))) =
          ∑ j ∈ Finset.range (m + 1), (A ^ j) (B (m - j)) :=
        Finset.sum_congr rfl fun j _ ↦ by rw [(by omega : m + 1 - (1 + j) = m - j)]
      rw [hcongr, Finset.sum_range_succ', pow_zero, one_apply_eq_self]
      congr 1
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [(by omega : m - (1 + j) = m - (j + 1)), pow_succ', mul_apply_eq_comp]

/-- Zeroth-iteration macro rollout formula for an affine coarse propagator:
`X_n^0 = A_C^n X₀ + ∑_{p=1}^n A_C^{p-1} B_C (n - p)`. -/
theorem pararealMacro_affine_zero_eq (A_C : M →ₗ[ℝ] M) (B_C : ℕ → M) (F : ℕ → U → U)
    (R : U → M) (L : M → U) (matchOp : M → U → U) (X₀ : M) (u₀ : U) (n : ℕ) :
    pararealMacro (affineProp A_C B_C) F R L matchOp X₀ u₀ 0 n =
      (A_C ^ n) X₀ + ∑ p ∈ Finset.Icc 1 n, (A_C ^ (p - 1)) (B_C (n - p)) :=
  affine_rollout_eq A_C B_C (pararealMacro (affineProp A_C B_C) F R L matchOp X₀ u₀ 0)
    (pararealMacro_zero_succ (affineProp A_C B_C) F R L matchOp X₀ u₀) n

/-- Exact fine rollout formula for an affine fine propagator:
`u_n = A_F^n u₀ + ∑_{p=1}^n A_F^{p-1} B_F (n - p)`. -/
theorem exactMicro_affine_eq (A_F : V →ₗ[ℝ] V) (B_F : ℕ → V) (u₀ : V) (n : ℕ) :
    exactMicro (affineProp A_F B_F) u₀ n =
      (A_F ^ n) u₀ + ∑ p ∈ Finset.Icc 1 n, (A_F ^ (p - 1)) (B_F (n - p)) :=
  affine_rollout_eq A_F B_F (exactMicro (affineProp A_F B_F) u₀)
    (exactMicro_succ (affineProp A_F B_F) u₀) n

end AffineCoarse

section AffineCoupled

variable {M U : Type*} [AddCommGroup M] [Module ℝ M] [AddCommGroup U] [Module ℝ U]

/-- One-step coarse-forcing cancellation for affine propagators: in the macro update from step `n`
to `n + 1` at iteration `k + 1`, the coarse inhomogeneity `B_C n` cancels identically. -/
theorem pararealMacro_affine_succ_succ (A_C : M →ₗ[ℝ] M) (B_C : ℕ → M)
    (A_F : U →ₗ[ℝ] U) (B_F : ℕ → U) (R : U →ₗ[ℝ] M) (L : M → U) (matchOp : M → U → U)
    (X₀ : M) (u₀ : U) (k n : ℕ) :
    let C := affineProp A_C B_C; let F := affineProp A_F B_F
    pararealMacro C F R L matchOp X₀ u₀ (k + 1) (n + 1) =
      R (A_F (pararealMicro C F R L matchOp X₀ u₀ k n) + B_F n) +
        A_C (pararealMacro C F R L matchOp X₀ u₀ (k + 1) n -
          pararealMacro C F R L matchOp X₀ u₀ k n) := by
  dsimp only; rw [pararealMacro_succ_succ]; simp only [affineProp_apply, map_sub]; abel

/-- One-step macro error recursion for affine propagators: both `B_C n` and `B_F n` cancel
identically in the macro error update at iteration `k + 1`. -/
theorem pararealMacroError_affine_succ_succ (A_C : M →ₗ[ℝ] M) (B_C : ℕ → M)
    (A_F : U →ₗ[ℝ] U) (B_F : ℕ → U) (R : U →ₗ[ℝ] M) (L : M → U) (matchOp : M → U → U)
    (X₀ : M) (u₀ : U) (k n : ℕ) :
    let C := affineProp A_C B_C; let F := affineProp A_F B_F
    pararealMacroError C F R L matchOp X₀ u₀ (k + 1) (n + 1) =
      R (A_F (pararealMicroError C F R L matchOp X₀ u₀ k n)) +
        A_C (pararealMacroError C F R L matchOp X₀ u₀ (k + 1) n -
          pararealMacroError C F R L matchOp X₀ u₀ k n) := by
  dsimp only; rw [pararealMacroError_def, pararealMacro_affine_succ_succ, exactMicro_succ]
  simp only [affineProp_apply, pararealMacroError_def, pararealMicroError_def, map_add, map_sub]
  abel

/-- Helper unrolling `X (m + 1) = f m + A_C (X m - Y m)` when `X 0 = Y 0` for `1 ≤ n`. -/
private theorem affine_macro_unroll (A_C : M →ₗ[ℝ] M) (f X Y : ℕ → M) (h0 : X 0 = Y 0)
    (hstep : ∀ m, X (m + 1) = f m + A_C (X m - Y m)) {n : ℕ} (hn : 1 ≤ n) :
    X n = f (n - 1) + ∑ p ∈ Finset.Ico 1 n, (A_C ^ (n - p)) (f (p - 1) - Y p) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  induction m with
  | zero => simp [hstep 0, h0]
  | succ r ihr =>
      have hr1 : 1 ≤ r + 1 := Nat.le_add_left 1 r
      rw [hstep (r + 1), ihr hr1]
      simp only [Nat.add_sub_cancel]
      have hsplit : (f r + ∑ p ∈ Finset.Ico 1 (r + 1), (A_C ^ (r + 1 - p)) (f (p - 1) - Y p)) -
          Y (r + 1) = (∑ p ∈ Finset.Ico 1 (r + 1), (A_C ^ (r + 1 - p)) (f (p - 1) - Y p)) +
            (f r - Y (r + 1)) := by abel
      rw [hsplit, map_add, map_sum, Finset.sum_Ico_succ_top hr1]
      congr 1; congr 1
      · refine Finset.sum_congr rfl fun p hp ↦ ?_
        have hlt : p < r + 1 := (Finset.mem_Ico.mp hp).2
        rw [(by omega : r + 1 + 1 - p = (r + 1 - p) + 1), pow_succ', mul_apply_eq_comp]
      · simp

/-- Repaired macro iterate summation identity for affine propagators (`1 ≤ n`). -/
theorem pararealMacro_affine_succ_eq (A_C : M →ₗ[ℝ] M) (B_C : ℕ → M)
    (A_F : U →ₗ[ℝ] U) (B_F : ℕ → U) (R : U →ₗ[ℝ] M) (L : M → U) (matchOp : M → U → U)
    (X₀ : M) (u₀ : U) (k : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    let C := affineProp A_C B_C; let F := affineProp A_F B_F
    pararealMacro C F R L matchOp X₀ u₀ (k + 1) n =
      R (A_F (pararealMicro C F R L matchOp X₀ u₀ k (n - 1)) + B_F (n - 1)) +
        ∑ p ∈ Finset.Ico 1 n, (A_C ^ (n - p))
          (R (A_F (pararealMicro C F R L matchOp X₀ u₀ k (p - 1)) + B_F (p - 1)) -
            pararealMacro C F R L matchOp X₀ u₀ k p) :=
  affine_macro_unroll A_C
    (fun m ↦ R (A_F (pararealMicro (affineProp A_C B_C) (affineProp A_F B_F) R L matchOp
      X₀ u₀ k m) + B_F m))
    (pararealMacro (affineProp A_C B_C) (affineProp A_F B_F) R L matchOp X₀ u₀ (k + 1))
    (pararealMacro (affineProp A_C B_C) (affineProp A_F B_F) R L matchOp X₀ u₀ k)
    (by simp) (pararealMacro_affine_succ_succ A_C B_C A_F B_F R L matchOp X₀ u₀ k) hn

/-- Repaired macro error summation identity (first form) for affine propagators (`1 ≤ n`). -/
theorem pararealMacroError_affine_succ_eq_first (A_C : M →ₗ[ℝ] M) (B_C : ℕ → M)
    (A_F : U →ₗ[ℝ] U) (B_F : ℕ → U) (R : U →ₗ[ℝ] M) (L : M → U) (matchOp : M → U → U)
    (X₀ : M) (u₀ : U) (k : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    let C := affineProp A_C B_C; let F := affineProp A_F B_F
    pararealMacroError C F R L matchOp X₀ u₀ (k + 1) n =
      R (A_F (pararealMicroError C F R L matchOp X₀ u₀ k (n - 1))) +
        ∑ p ∈ Finset.Ico 1 n, (A_C ^ (n - p))
          (R (A_F (pararealMicroError C F R L matchOp X₀ u₀ k (p - 1))) -
            pararealMacroError C F R L matchOp X₀ u₀ k p) :=
  affine_macro_unroll A_C
    (fun m ↦ R (A_F (pararealMicroError (affineProp A_C B_C) (affineProp A_F B_F) R L matchOp
      X₀ u₀ k m)))
    (pararealMacroError (affineProp A_C B_C) (affineProp A_F B_F) R L matchOp X₀ u₀ (k + 1))
    (pararealMacroError (affineProp A_C B_C) (affineProp A_F B_F) R L matchOp X₀ u₀ k)
    (by simp [pararealMacroError])
    (pararealMacroError_affine_succ_succ A_C B_C A_F B_F R L matchOp X₀ u₀ k) hn

/-- Repaired macro error summation identity in split difference form (`1 ≤ n`). -/
theorem pararealMacroError_affine_succ_eq_second_sub (A_C : M →ₗ[ℝ] M) (B_C : ℕ → M)
    (A_F : U →ₗ[ℝ] U) (B_F : ℕ → U) (R : U →ₗ[ℝ] M) (L : M → U) (matchOp : M → U → U)
    (X₀ : M) (u₀ : U) (k : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    let C := affineProp A_C B_C; let F := affineProp A_F B_F
    pararealMacroError C F R L matchOp X₀ u₀ (k + 1) n =
      (∑ p ∈ Finset.Ico 1 n, (A_C ^ (n - 1 - p))
        (R (A_F (pararealMicroError C F R L matchOp X₀ u₀ k p)))) -
      ∑ p ∈ Finset.Ico 1 n, (A_C ^ (n - p))
        (pararealMacroError C F R L matchOp X₀ u₀ k p) := by
  dsimp only
  rw [pararealMacroError_affine_succ_eq_first A_C B_C A_F B_F R L matchOp X₀ u₀ k hn]
  set g : ℕ → M := fun q ↦
    R (A_F (pararealMicroError (affineProp A_C B_C) (affineProp A_F B_F) R L matchOp X₀ u₀ k q))
  set E_k : ℕ → M := pararealMacroError (affineProp A_C B_C) (affineProp A_F B_F) R L matchOp
    X₀ u₀ k
  change g (n - 1) + ∑ p ∈ Finset.Ico 1 n, (A_C ^ (n - p)) (g (p - 1) - E_k p) =
    (∑ p ∈ Finset.Ico 1 n, (A_C ^ (n - 1 - p)) (g p)) -
      ∑ p ∈ Finset.Ico 1 n, (A_C ^ (n - p)) (E_k p)
  have hsplit : ∑ p ∈ Finset.Ico 1 n, (A_C ^ (n - p)) (g (p - 1) - E_k p) =
      (∑ p ∈ Finset.Ico 1 n, (A_C ^ (n - p)) (g (p - 1))) -
        ∑ p ∈ Finset.Ico 1 n, (A_C ^ (n - p)) (E_k p) := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun p _ ↦ map_sub (A_C ^ (n - p)) (g (p - 1)) (E_k p)
  rw [hsplit, ← add_sub_assoc]; congr 1
  have hg0 : g 0 = 0 := by simp [g]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  simp only [Nat.add_sub_cancel]
  cases m with
  | zero => simp [hg0]
  | succ r =>
      rw [Finset.sum_Ico_eq_sum_range, Finset.sum_Ico_eq_sum_range]
      simp only [Nat.add_sub_cancel, Nat.add_sub_cancel_left]
      have hleft : ∑ x ∈ Finset.range (r + 1), (A_C ^ (r + 1 + 1 - (1 + x))) (g x) =
          ∑ x ∈ Finset.range (r + 1), (A_C ^ (r + 1 - x)) (g x) :=
        Finset.sum_congr rfl fun x _ ↦ by rw [(by omega : r + 1 + 1 - (1 + x) = r + 1 - x)]
      rw [hleft, Finset.sum_range_succ']
      simp only [Nat.sub_zero, hg0, map_zero, add_zero]
      rw [Finset.sum_range_succ]
      have hright : ∑ x ∈ Finset.range r, (A_C ^ (r + 1 - (x + 1))) (g (x + 1)) =
          ∑ x ∈ Finset.range r, (A_C ^ (r + 1 - (1 + x))) (g (1 + x)) :=
        Finset.sum_congr rfl fun x _ ↦ by rw [Nat.add_comm x 1]
      rw [hright, (by omega : r + 1 - (1 + r) = 0), pow_zero, one_apply_eq_self,
        Nat.add_comm 1 r, add_comm]

/-- Repaired macro error summation identity (second form) for affine propagators (`1 ≤ n`). -/
theorem pararealMacroError_affine_succ_eq_second (A_C : M →ₗ[ℝ] M) (B_C : ℕ → M)
    (A_F : U →ₗ[ℝ] U) (B_F : ℕ → U) (R : U →ₗ[ℝ] M) (L : M → U) (matchOp : M → U → U)
    (X₀ : M) (u₀ : U) (k : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    let C := affineProp A_C B_C; let F := affineProp A_F B_F
    pararealMacroError C F R L matchOp X₀ u₀ (k + 1) n =
      ∑ p ∈ Finset.Ico 1 n, (A_C ^ (n - 1 - p))
        (R (A_F (pararealMicroError C F R L matchOp X₀ u₀ k p)) -
          A_C (pararealMacroError C F R L matchOp X₀ u₀ k p)) := by
  dsimp only
  rw [pararealMacroError_affine_succ_eq_second_sub A_C B_C A_F B_F R L matchOp X₀ u₀ k hn,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  have hlt : p < n := (Finset.mem_Ico.mp hp).2
  rw [map_sub, (by omega : n - p = (n - 1 - p) + 1), pow_succ, mul_apply_eq_comp]

/-- One-step micro error recursion for affine propagators under a jointly `ℝ`-linear matching
operator `matchOpLin : (M × U) →ₗ[ℝ] U` satisfying `matchOp (R w) w = w`. -/
theorem pararealMicroError_affine_succ_succ (A_C : M →ₗ[ℝ] M) (B_C : ℕ → M)
    (A_F : U →ₗ[ℝ] U) (B_F : ℕ → U) (R : U →ₗ[ℝ] M) (L : M → U) (matchOp : M → U → U)
    (matchOpLin : (M × U) →ₗ[ℝ] U) (hMatch : ∀ X v, matchOp X v = matchOpLin (X, v))
    (hMR : ∀ w, matchOp (R w) w = w) (X₀ : M) (u₀ : U) (k n : ℕ) :
    let C := affineProp A_C B_C; let F := affineProp A_F B_F
    pararealMicroError C F R L matchOp X₀ u₀ (k + 1) (n + 1) =
      matchOp (pararealMacroError C F R L matchOp X₀ u₀ (k + 1) (n + 1))
        (A_F (pararealMicroError C F R L matchOp X₀ u₀ k n)) := by
  dsimp only
  rw [pararealMicroError_def, pararealMicro_succ_succ]
  have hexact : exactMicro (affineProp A_F B_F) u₀ (n + 1) =
      matchOp (R (exactMicro (affineProp A_F B_F) u₀ (n + 1)))
        (affineProp A_F B_F n (exactMicro (affineProp A_F B_F) u₀ n)) := by
    rw [exactMicro_succ, hMR]
  rw [hexact, hMatch, hMatch, ← map_sub, hMatch]
  congr 1; ext
  · rfl
  · simp only [affineProp_apply, Prod.snd_sub, pararealMicroError_def, map_sub]
    exact add_sub_add_right_eq_sub _ _ _

/-- Exact homogeneous-sweep equivalence for affine Parareal errors: when `X₀ = R u₀` and `matchOp`
is jointly `ℝ`-linear with `matchOp (R w) w = w`, `(E^{k+1}, e^{k+1})` satisfies the exact same
`pararealStep` recursion as `(affineProp A_C 0, affineProp A_F 0)` from `(0, 0)`. -/
theorem pararealError_affine_succ_eq_homogeneous_step (A_C : M →ₗ[ℝ] M) (B_C : ℕ → M)
    (A_F : U →ₗ[ℝ] U) (B_F : ℕ → U) (R : U →ₗ[ℝ] M) (L : M → U) (matchOp : M → U → U)
    (matchOpLin : (M × U) →ₗ[ℝ] U) (hMatch : ∀ X v, matchOp X v = matchOpLin (X, v))
    (hMR : ∀ w, matchOp (R w) w = w) (X₀ : M) (u₀ : U) (hX₀ : X₀ = R u₀) (k n : ℕ) :
    let C := affineProp A_C B_C; let F := affineProp A_F B_F
    (pararealMacroError C F R L matchOp X₀ u₀ (k + 1) n,
      pararealMicroError C F R L matchOp X₀ u₀ (k + 1) n) =
      pararealStep (affineProp A_C 0) (affineProp A_F 0) R matchOp 0 0
        (fun m ↦ (pararealMacroError C F R L matchOp X₀ u₀ k m,
          pararealMicroError C F R L matchOp X₀ u₀ k m)) n := by
  dsimp only
  induction n with
  | zero => simp [hX₀]
  | succ m ihm =>
      have hMacroStep := pararealMacroError_affine_succ_succ A_C B_C A_F B_F R L matchOp X₀ u₀ k m
      have hMicroStep := pararealMicroError_affine_succ_succ A_C B_C A_F B_F R L matchOp matchOpLin
        hMatch hMR X₀ u₀ k m
      dsimp only at hMacroStep hMicroStep
      rw [pararealStep_succ, ← ihm]
      simp only [affineProp_zero_forcing]
      have hXeq : A_C (pararealMacroError (affineProp A_C B_C) (affineProp A_F B_F) (⇑R) L matchOp
            X₀ u₀ (k + 1) m) +
          R (A_F (pararealMicroError (affineProp A_C B_C) (affineProp A_F B_F) (⇑R) L matchOp
            X₀ u₀ k m)) -
          A_C (pararealMacroError (affineProp A_C B_C) (affineProp A_F B_F) (⇑R) L matchOp
            X₀ u₀ k m) =
          pararealMacroError (affineProp A_C B_C) (affineProp A_F B_F) (⇑R) L matchOp
            X₀ u₀ (k + 1) (m + 1) := by rw [hMacroStep, map_sub]; abel
      ext
      · exact hXeq.symm
      · rw [hMicroStep, hXeq]

/-- Zeroth-iteration macro error formula for affine coarse and fine propagators, explicitly showing
how `E_n^0` depends on the inhomogeneous forcing sequences `B_C` and `B_F`. -/
theorem pararealMacroError_affine_zero_eq (A_C : M →ₗ[ℝ] M) (B_C : ℕ → M)
    (A_F : U →ₗ[ℝ] U) (B_F : ℕ → U) (R : U →ₗ[ℝ] M) (L : M → U) (matchOp : M → U → U)
    (X₀ : M) (u₀ : U) (n : ℕ) :
    pararealMacroError (affineProp A_C B_C) (affineProp A_F B_F) R L matchOp X₀ u₀ 0 n =
      ((A_C ^ n) X₀ - R ((A_F ^ n) u₀)) +
        ∑ p ∈ Finset.Icc 1 n,
          ((A_C ^ (p - 1)) (B_C (n - p)) - R ((A_F ^ (p - 1)) (B_F (n - p)))) := by
  rw [pararealMacroError_def, pararealMacro_affine_zero_eq, exactMicro_affine_eq,
    map_add, map_sum, Finset.sum_sub_distrib]
  abel

/-! #### Errata Counterexamples on Dissipative Scalar Linear Propagators -/

/-- Exact rational values of the dissipative scalar benchmark (`A_C = 1/2`, `A_F = 1/4`,
`B_C = B_F = 0`, `R = id`, `L = id`, `matchOp X _ = X`, `X₀ = u₀ = 1`) across small `(k, n)`. -/
private theorem errata_scalar_benchmark_eval :
    let A_C : ℝ →ₗ[ℝ] ℝ := (1 / 2 : ℝ) • LinearMap.id
    let A_F : ℝ →ₗ[ℝ] ℝ := (1 / 4 : ℝ) • LinearMap.id; let R : ℝ →ₗ[ℝ] ℝ := LinearMap.id
    pararealMacro (affineProp A_C 0) (affineProp A_F 0) R id (fun X _ ↦ X) 1 1 0 1 = 1 / 2 ∧
    pararealMicro (affineProp A_C 0) (affineProp A_F 0) R id (fun X _ ↦ X) 1 1 0 0 = 1 ∧
    pararealMicro (affineProp A_C 0) (affineProp A_F 0) R id (fun X _ ↦ X) 1 1 0 1 = 1 / 2 ∧
    pararealMacro (affineProp A_C 0) (affineProp A_F 0) R id (fun X _ ↦ X) 1 1 1 1 = 1 / 4 ∧
    pararealMacro (affineProp A_C 0) (affineProp A_F 0) R id (fun X _ ↦ X) 1 1 1 2 = 0 ∧
    pararealMicro (affineProp A_C 0) (affineProp A_F 0) R id (fun X _ ↦ X) 1 1 1 0 = 1 ∧
    pararealMicro (affineProp A_C 0) (affineProp A_F 0) R id (fun X _ ↦ X) 1 1 1 1 = 1 / 4 ∧
    pararealMacro (affineProp A_C 0) (affineProp A_F 0) R id (fun X _ ↦ X) 1 1 2 2 = 1 / 16 ∧
    pararealMicroError (affineProp A_C 0) (affineProp A_F 0) R id (fun X _ ↦ X) 1 1 0 0 = 0 ∧
    pararealMicroError (affineProp A_C 0) (affineProp A_F 0) R id (fun X _ ↦ X) 1 1 0 1 = 1 / 4 ∧
    pararealMicroError (affineProp A_C 0) (affineProp A_F 0) R id (fun X _ ↦ X) 1 1 0 2 = 3 / 16 ∧
    pararealMacroError (affineProp A_C 0) (affineProp A_F 0) R id (fun X _ ↦ X) 1 1 0 1 = 1 / 4 ∧
    pararealMacroError (affineProp A_C 0) (affineProp A_F 0) R id (fun X _ ↦ X) 1 1 0 2 = 3 / 16 ∧
    pararealMacroError (affineProp A_C 0) (affineProp A_F 0) R id (fun X _ ↦ X) 1 1 1 1 = 0 ∧
    pararealMacroError (affineProp A_C 0) (affineProp A_F 0) R id (fun X _ ↦ X) 1 1 1 2 =
      -1 / 16 ∧
    pararealMacroError (affineProp A_C 0) (affineProp A_F 0) R id (fun X _ ↦ X) 1 1 1 3 =
      -5 / 64 ∧
    pararealMicroError (affineProp A_C 0) (affineProp A_F 0) R id (fun X _ ↦ X) 1 1 1 0 = 0 ∧
    pararealMicroError (affineProp A_C 0) (affineProp A_F 0) R id (fun X _ ↦ X) 1 1 1 1 = 0 ∧
    pararealMicroError (affineProp A_C 0) (affineProp A_F 0) R id (fun X _ ↦ X) 1 1 1 2 =
      -1 / 16 ∧
    pararealMacroError (affineProp A_C 0) (affineProp A_F 0) R id (fun X _ ↦ X) 1 1 2 3 =
      1 / 64 := by
  dsimp only
  simp only [pararealMacroError_def, pararealMicroError_def, pararealMacro_succ_succ,
    pararealMicro_succ_succ, pararealMacro_zero_succ, pararealMicro_zero_succ,
    pararealMacro_zero_right, pararealMicro_zero_right, exactMicro_succ, exactMicro_zero,
    affineProp_zero_forcing, LinearMap.smul_apply, LinearMap.id_apply, smul_eq_mul]
  norm_num

/-- Counterexample to the printed macro iterate formula in `arXiv:2501.19210v1` (which writes
`- A_C U_p^k` instead of `- U_p^k` inside `A_C^{n-p} (...)`): on the dissipative scalar benchmark
(`A_C = 1/2`, `A_F = 1/4`, `B_C = B_F = 0`, `X₀ = u₀ = 1`), the printed formula fails at both
`k = 0, n = 2` (`0 ≠ 1/8`) and `k = 1, n = 2` (`1/16 ≠ 3/16`). -/
theorem errata_eq13_counterexample :
    let A_C : ℝ →ₗ[ℝ] ℝ := (1 / 2 : ℝ) • LinearMap.id
    let A_F : ℝ →ₗ[ℝ] ℝ := (1 / 4 : ℝ) • LinearMap.id
    let C := affineProp A_C 0; let F := affineProp A_F 0
    let R : ℝ →ₗ[ℝ] ℝ := LinearMap.id; let matchOp : ℝ → ℝ → ℝ := fun X _ ↦ X
    pararealMacro C F R id matchOp 1 1 1 2 ≠
      R (A_F (pararealMicro C F R id matchOp 1 1 0 1) + (0 : ℕ → ℝ) 1) +
        ∑ p ∈ Finset.Ico 1 2, (A_C ^ (2 - p))
          (R (A_F (pararealMicro C F R id matchOp 1 1 0 (p - 1)) + (0 : ℕ → ℝ) (p - 1)) -
            A_C (pararealMacro C F R id matchOp 1 1 0 p)) ∧
    pararealMacro C F R id matchOp 1 1 2 2 ≠
      R (A_F (pararealMicro C F R id matchOp 1 1 1 1) + (0 : ℕ → ℝ) 1) +
        ∑ p ∈ Finset.Ico 1 2, (A_C ^ (2 - p))
          (R (A_F (pararealMicro C F R id matchOp 1 1 1 (p - 1)) + (0 : ℕ → ℝ) (p - 1)) -
            A_C (pararealMacro C F R id matchOp 1 1 1 p)) := by
  obtain ⟨hM01, hm00, hm01, hM11, hM12, hm10, hm11, hM22, _⟩ := errata_scalar_benchmark_eval
  dsimp only at *; rw [(by decide : Finset.Ico 1 2 = {1})]
  simp only [Finset.sum_singleton, Nat.reduceSub, pow_one, hM01, hm00, hm01, hM11, hM12, hm10,
    hm11, hM22, Pi.zero_apply, add_zero, LinearMap.smul_apply, LinearMap.id_apply, smul_eq_mul]
  norm_num

/-- Counterexample to the printed first macro error formula in `arXiv:2501.19210v1` (which writes
`- A_C E_p^k` instead of `- E_p^k` inside `A_C^{n-p} (...)`): on the dissipative scalar benchmark,
`E_2^1 = -1/16 ≠ 0` at `k = 0, n = 2` and `E_3^2 = 1/64 ≠ 0` at `k = 1, n = 3`. -/
theorem errata_eq14_first_counterexample :
    let A_C : ℝ →ₗ[ℝ] ℝ := (1 / 2 : ℝ) • LinearMap.id
    let A_F : ℝ →ₗ[ℝ] ℝ := (1 / 4 : ℝ) • LinearMap.id
    let C := affineProp A_C 0; let F := affineProp A_F 0
    let R : ℝ →ₗ[ℝ] ℝ := LinearMap.id; let matchOp : ℝ → ℝ → ℝ := fun X _ ↦ X
    pararealMacroError C F R id matchOp 1 1 1 2 ≠
      R (A_F (pararealMicroError C F R id matchOp 1 1 0 1)) +
        ∑ p ∈ Finset.Ico 1 2, (A_C ^ (2 - p))
          (R (A_F (pararealMicroError C F R id matchOp 1 1 0 (p - 1))) -
            A_C (pararealMacroError C F R id matchOp 1 1 0 p)) ∧
    pararealMacroError C F R id matchOp 1 1 2 3 ≠
      R (A_F (pararealMicroError C F R id matchOp 1 1 1 2)) +
        ∑ p ∈ Finset.Ico 1 3, (A_C ^ (3 - p))
          (R (A_F (pararealMicroError C F R id matchOp 1 1 1 (p - 1))) -
            A_C (pararealMacroError C F R id matchOp 1 1 1 p)) := by
  obtain ⟨_, _, _, _, _, _, _, _, he00, he01, _, hE01, _, hE11, hE12, _, he10, he11, he12, hE23⟩ :=
    errata_scalar_benchmark_eval
  dsimp only at *
  rw [(by decide : Finset.Ico 1 2 = {1}), (by decide : Finset.Ico 1 3 = {1, 2}),
    Finset.sum_singleton, Finset.sum_pair (by decide)]
  simp only [Nat.reduceSub, pow_one, sq, mul_apply_eq_comp, he00, he01, hE01, hE11, hE12,
    he10, he11, he12, hE23, LinearMap.smul_apply, LinearMap.id_apply, smul_eq_mul]
  norm_num

/-- Counterexample to the printed nested-sum second macro error formula in `arXiv:2501.19210v1`
(which nests `- ∑_{q=1}^{n-1} A_C^{n-q} E_q^k` inside `∑_{p=1}^{n-1} A_C^{n-1-p} (...)`): on the
dissipative scalar benchmark at `k = 0, n = 3`, `E_3^1 = -5/64` while the printed nested sum
evaluates to `-15/64`. -/
theorem errata_eq14_nested_sum_counterexample :
    let A_C : ℝ →ₗ[ℝ] ℝ := (1 / 2 : ℝ) • LinearMap.id
    let A_F : ℝ →ₗ[ℝ] ℝ := (1 / 4 : ℝ) • LinearMap.id
    let C := affineProp A_C 0; let F := affineProp A_F 0
    let R : ℝ →ₗ[ℝ] ℝ := LinearMap.id; let matchOp : ℝ → ℝ → ℝ := fun X _ ↦ X
    pararealMacroError C F R id matchOp 1 1 1 3 ≠
      ∑ p ∈ Finset.Ico 1 3, (A_C ^ (3 - 1 - p))
        (R (A_F (pararealMicroError C F R id matchOp 1 1 0 p)) -
          ∑ q ∈ Finset.Ico 1 3, (A_C ^ (3 - q))
            (pararealMacroError C F R id matchOp 1 1 0 q)) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, he01, he02, hE01, hE02, _, _, hE13, _⟩ :=
    errata_scalar_benchmark_eval
  dsimp only at *; rw [(by decide : Finset.Ico 1 3 = {1, 2}), Finset.sum_pair (by decide)]
  simp only [Nat.reduceSub, pow_zero, pow_one, sq, one_apply_eq_self, mul_apply_eq_comp,
    Finset.sum_pair (by decide : (1 : ℕ) ≠ 2),
    he01, he02, hE01, hE02, hE13, LinearMap.smul_apply, LinearMap.id_apply, smul_eq_mul]
  norm_num

end AffineCoupled

/-! ### Part 3: Coupled Error Recursion & Even/Odd Scale-Separation Induction Engine -/

section CoupledErrorEngine

/-- Arithmetic bridge: for `k : ℕ`, `⌈(k : ℝ) / 2⌉₊ = (k + 1) / 2`. -/
@[simp, grind =]
theorem natCeil_div_two (k : ℕ) : ⌈(k : ℝ) / 2⌉₊ = (k + 1) / 2 := by
  have hk : k = 2 * (k / 2) ∨ k = 2 * (k / 2) + 1 := by omega
  set m := k / 2
  rcases hk with h | h
  · rw [(by rw [h]; push_cast; ring : (k : ℝ) / 2 = (m : ℝ)), Nat.ceil_natCast]; omega
  · rw [(by omega : (k + 1) / 2 = m + 1), Nat.ceil_eq_iff (Nat.succ_ne_zero m), h]
    push_cast; constructor <;> linarith

/-- Arithmetic bridge: for `k : ℕ`, `⌊(k : ℝ) / 2⌋₊ = k / 2`. -/
@[simp, grind =]
theorem natFloor_div_two (k : ℕ) : ⌊(k : ℝ) / 2⌋₊ = k / 2 := by
  have hk : k = 2 * (k / 2) ∨ k = 2 * (k / 2) + 1 := by omega
  set m := k / 2
  rcases hk with h | h
  · rw [(by rw [h]; push_cast; ring : (k : ℝ) / 2 = (m : ℝ)), Nat.floor_natCast]
  · rw [Nat.floor_eq_iff (by positivity), h]; push_cast; constructor <;> linarith

/-- Arithmetic bridge: for `k : ℕ`, `⌈((k : ℝ) + 1) / 2⌉₊ = k / 2 + 1`. -/
@[simp, grind =]
theorem natCeil_add_one_div_two (k : ℕ) : ⌈((k : ℝ) + 1) / 2⌉₊ = k / 2 + 1 := by
  rw [(by push_cast; rfl : ((k : ℝ) + 1) / 2 = ((k + 1 : ℕ) : ℝ) / 2), natCeil_div_two]; omega

/-- Arithmetic bridge: for `k : ℕ`, `⌊((k : ℝ) + 1) / 2⌋₊ = (k + 1) / 2`. -/
@[simp, grind =]
theorem natFloor_add_one_div_two (k : ℕ) : ⌊((k : ℝ) + 1) / 2⌋₊ = (k + 1) / 2 := by
  rw [(by push_cast; rfl : ((k : ℝ) + 1) / 2 = ((k + 1 : ℕ) : ℝ) / 2), natFloor_div_two]

/-- Explicit $\epsilon$-independent per-iteration amplification factor over `N` steps. -/
def pararealStepFactor (K₁ K₂ : ℝ) (N : ℕ) (A_pow : ℝ) : ℝ :=
  let W := 1 + (N : ℝ) * max A_pow 1 ^ N
  2 * K₁ * W + K₂ * (2 + 2 * K₁ * W)

/-- Unfolding lemma for `pararealStepFactor`. -/
theorem pararealStepFactor_def (K₁ K₂ : ℝ) (N : ℕ) (A_pow : ℝ) :
    pararealStepFactor K₁ K₂ N A_pow =
      2 * K₁ * (1 + (N : ℝ) * max A_pow 1 ^ N) +
        K₂ * (2 + 2 * K₁ * (1 + (N : ℝ) * max A_pow 1 ^ N)) := by rfl

/-- Strict positivity of `pararealStepFactor` for `0 < K₁` and `0 < K₂`. -/
theorem pararealStepFactor_pos {K₁ K₂ : ℝ} (hK₁ : 0 < K₁) (hK₂ : 0 < K₂)
    (N : ℕ) (A_pow : ℝ) : 0 < pararealStepFactor K₁ K₂ N A_pow := by
  rw [pararealStepFactor_def]
  have : 0 < max A_pow 1 := lt_of_lt_of_le zero_lt_one (le_max_right A_pow 1)
  positivity

/-- Explicit $\epsilon$-independent constant sequence `C_k` under conditional-equilibrium lifting.
-/
def pararealEqConst (C₀ K₁ K₂ : ℝ) (N : ℕ) (A_pow : ℝ) (k : ℕ) : ℝ :=
  C₀ * pararealStepFactor K₁ K₂ N A_pow ^ k

/-- Unfolding lemma for `pararealEqConst`. -/
theorem pararealEqConst_def (C₀ K₁ K₂ : ℝ) (N : ℕ) (A_pow : ℝ) (k : ℕ) :
    pararealEqConst C₀ K₁ K₂ N A_pow k = C₀ * pararealStepFactor K₁ K₂ N A_pow ^ k := by rfl

/-- Explicit $\epsilon$-independent constant sequence `C_k` under initial-condition lifting. -/
def pararealInitConst (C₀ K₁ K₂ : ℝ) (N : ℕ) (A_pow : ℝ) (k : ℕ) : ℝ :=
  C₀ * pararealStepFactor K₁ K₂ N A_pow ^ k

/-- Unfolding lemma for `pararealInitConst`. -/
theorem pararealInitConst_def (C₀ K₁ K₂ : ℝ) (N : ℕ) (A_pow : ℝ) (k : ℕ) :
    pararealInitConst C₀ K₁ K₂ N A_pow k = C₀ * pararealStepFactor K₁ K₂ N A_pow ^ k := by rfl

/-- Strict positivity of `pararealEqConst` when `0 < C₀`, `0 < K₁`, and `0 < K₂`. -/
theorem pararealEqConst_pos {C₀ K₁ K₂ : ℝ} (hC₀ : 0 < C₀) (hK₁ : 0 < K₁) (hK₂ : 0 < K₂)
    (N : ℕ) (A_pow : ℝ) (k : ℕ) : 0 < pararealEqConst C₀ K₁ K₂ N A_pow k := by
  rw [pararealEqConst_def]; have := pararealStepFactor_pos hK₁ hK₂ N A_pow; positivity

/-- Strict positivity of `pararealInitConst` when `0 < C₀`, `0 < K₁`, and `0 < K₂`. -/
theorem pararealInitConst_pos {C₀ K₁ K₂ : ℝ} (hC₀ : 0 < C₀) (hK₁ : 0 < K₁) (hK₂ : 0 < K₂)
    (N : ℕ) (A_pow : ℝ) (k : ℕ) : 0 < pararealInitConst C₀ K₁ K₂ N A_pow k := by
  rw [pararealInitConst_def]; have := pararealStepFactor_pos hK₁ hK₂ N A_pow; positivity

/-- Unified private induction core for coupled macro/micro error recursions whose target exponent
pairs `(a k, b k)` satisfy `b k ≤ a k`, `a (k + 1) = 1 + b k`, and `b (k + 1) = a k`. -/
private theorem coupled_error_bound_core
    {C₀ K₁ K₂ A_pow ε : ℝ} {N : ℕ} {E e : ℕ → ℕ → ℝ} {a b : ℕ → ℕ}
    (hC₀ : 0 < C₀) (hK₁ : 0 < K₁) (hK₂ : 0 < K₂) (hA : 0 ≤ A_pow)
    (hε₀ : 0 < ε) (hε₁ : ε < 1) (hba : ∀ k, b k ≤ a k)
    (ha_succ : ∀ k, a (k + 1) = 1 + b k) (hb_succ : ∀ k, b (k + 1) = a k)
    (hE0 : ∀ n ≤ N, E 0 n ≤ C₀ * ε ^ a 0) (he0 : ∀ n ≤ N, e 0 n ≤ C₀ * ε ^ b 0)
    (hZero : ∀ k, E (k + 1) 0 = 0 ∧ e (k + 1) 0 = 0)
    (hMacro : ∀ k n, 1 ≤ n → n ≤ N →
      E (k + 1) n ≤ K₁ * ε * ∑ p ∈ Finset.Ico 1 n, A_pow ^ (n - 1 - p) * (E k p + e k p))
    (hMicro : ∀ k n, 1 ≤ n → n ≤ N →
      e (k + 1) n ≤ K₂ * (E k (n - 1) + ε * e k (n - 1) + E (k + 1) n)) :
    ∀ k n, n ≤ N →
      E k n ≤ (C₀ * pararealStepFactor K₁ K₂ N A_pow ^ k) * ε ^ a k ∧
      e k n ≤ (C₀ * pararealStepFactor K₁ K₂ N A_pow ^ k) * ε ^ b k := by
  intro k
  induction k with
  | zero => intro n hn; rw [pow_zero, mul_one]; exact ⟨hE0 n hn, he0 n hn⟩
  | succ k ih =>
      set Ck := C₀ * pararealStepFactor K₁ K₂ N A_pow ^ k
      have hfac_pos : 0 < pararealStepFactor K₁ K₂ N A_pow :=
        pararealStepFactor_pos hK₁ hK₂ N A_pow
      have hCk_pos : 0 < Ck := by positivity
      set W := 1 + (N : ℝ) * max A_pow 1 ^ N
      set M₁ := 2 * K₁ * W
      have hmax1 : 1 ≤ max A_pow 1 := le_max_right A_pow 1
      have hmax_pos : 0 < max A_pow 1 := lt_of_lt_of_le zero_lt_one hmax1
      have hW_pos : 0 < W := by positivity
      have hM₁_pos : 0 < M₁ := by positivity
      have hCnext_eq : C₀ * pararealStepFactor K₁ K₂ N A_pow ^ (k + 1) =
          (M₁ + K₂ * (2 + M₁)) * Ck := by
        simp only [Ck, pow_succ, pararealStepFactor_def, M₁, W]; ring
      intro n hn
      cases n with
      | zero =>
          rcases hZero k with ⟨hE_zero, he_zero⟩
          rw [hE_zero, he_zero, hCnext_eq]; constructor <;> positivity
      | succ m =>
          have hm1 : 1 ≤ m + 1 := Nat.le_add_left 1 m
          have hpow_ba : ε ^ a k ≤ ε ^ b k := pow_le_pow_of_le_one hε₀.le hε₁.le (hba k)
          have hsum_le : ∑ p ∈ Finset.Ico 1 (m + 1), A_pow ^ (m + 1 - 1 - p) * (E k p + e k p) ≤
              W * (2 * Ck * ε ^ b k) := by
            have hterm : ∀ p ∈ Finset.Ico 1 (m + 1),
                A_pow ^ (m + 1 - 1 - p) * (E k p + e k p) ≤
                  max A_pow 1 ^ N * (2 * Ck * ε ^ b k) := by
              intro p hp
              have hplt : p < m + 1 := (Finset.mem_Ico.mp hp).2
              rcases ih p (by omega) with ⟨hEp, hep⟩
              have hEe : E k p + e k p ≤ 2 * Ck * ε ^ b k := by
                have := hEp.trans (mul_le_mul_of_nonneg_left hpow_ba hCk_pos.le); linarith
              have hApow_le : A_pow ^ (m + 1 - 1 - p) ≤ max A_pow 1 ^ N :=
                (pow_le_pow_left₀ hA (le_max_left A_pow 1) _).trans
                  (pow_le_pow_right₀ hmax1 (by omega))
              exact (mul_le_mul_of_nonneg_left hEe (pow_nonneg hA _)).trans
                (mul_le_mul_of_nonneg_right hApow_le (by positivity))
            have hcard : ((Finset.Ico 1 (m + 1)).card : ℝ) ≤ (N : ℝ) := by
              rw [Nat.card_Ico]; exact_mod_cast (by omega : m + 1 - 1 ≤ N)
            calc
              ∑ p ∈ Finset.Ico 1 (m + 1), A_pow ^ (m + 1 - 1 - p) * (E k p + e k p)
                ≤ ((Finset.Ico 1 (m + 1)).card : ℝ) * (max A_pow 1 ^ N * (2 * Ck * ε ^ b k)) := by
                  simpa [Finset.sum_const, nsmul_eq_mul] using Finset.sum_le_sum hterm
              _ ≤ (N : ℝ) * (max A_pow 1 ^ N * (2 * Ck * ε ^ b k)) :=
                  mul_le_mul_of_nonneg_right hcard (by positivity)
              _ ≤ W * (2 * Ck * ε ^ b k) := by
                  have : 0 ≤ 2 * Ck * ε ^ b k := by positivity
                  simp only [W]; nlinarith
          have hexp : ε * ε ^ b k = ε ^ a (k + 1) := by rw [ha_succ k, pow_add, pow_one]
          have hE_tight : E (k + 1) (m + 1) ≤ (M₁ * Ck) * ε ^ a (k + 1) := by
            calc
              E (k + 1) (m + 1) ≤ K₁ * ε * (W * (2 * Ck * ε ^ b k)) :=
                (hMacro k (m + 1) hm1 hn).trans (mul_le_mul_of_nonneg_left hsum_le (by positivity))
              _ = (M₁ * Ck) * ε ^ a (k + 1) := by rw [← hexp]; simp only [M₁]; ring
          have hE_final : E (k + 1) (m + 1) ≤
              (C₀ * pararealStepFactor K₁ K₂ N A_pow ^ (k + 1)) * ε ^ a (k + 1) := by
            rw [hCnext_eq]
            have : 0 ≤ (K₂ * (2 + M₁) * Ck) * ε ^ a (k + 1) := by positivity
            linarith
          have he_final : e (k + 1) (m + 1) ≤
              (C₀ * pararealStepFactor K₁ K₂ N A_pow ^ (k + 1)) * ε ^ b (k + 1) := by
            have hm_micro := hMicro k (m + 1) hm1 hn
            simp only [Nat.add_sub_cancel] at hm_micro
            rcases ih m (Nat.le_of_succ_le hn) with ⟨hEm, hem⟩
            have hEm' : E k m ≤ Ck * ε ^ b (k + 1) := by rw [hb_succ k]; exact hEm
            have hpow_next : ε ^ a (k + 1) ≤ ε ^ b (k + 1) :=
              pow_le_pow_of_le_one hε₀.le hε₁.le (hba (k + 1))
            have hem' : ε * e k m ≤ Ck * ε ^ b (k + 1) := by
              have hstep : ε * e k m ≤ Ck * ε ^ a (k + 1) := by
                calc
                  ε * e k m ≤ ε * (Ck * ε ^ b k) := mul_le_mul_of_nonneg_left hem hε₀.le
                  _ = Ck * ε ^ a (k + 1) := by rw [← hexp]; ring
              exact hstep.trans (mul_le_mul_of_nonneg_left hpow_next hCk_pos.le)
            have hEnext' : E (k + 1) (m + 1) ≤ (M₁ * Ck) * ε ^ b (k + 1) :=
              hE_tight.trans (mul_le_mul_of_nonneg_left hpow_next (by positivity))
            have he_tight : e (k + 1) (m + 1) ≤ (K₂ * (2 + M₁) * Ck) * ε ^ b (k + 1) := by
              calc
                e (k + 1) (m + 1) ≤ K₂ * (((2 + M₁) * Ck) * ε ^ b (k + 1)) :=
                  hm_micro.trans (mul_le_mul_of_nonneg_left (by linarith) hK₂.le)
                _ = (K₂ * (2 + M₁) * Ck) * ε ^ b (k + 1) := by ring
            rw [hCnext_eq]
            have : 0 ≤ (M₁ * Ck) * ε ^ b (k + 1) := by positivity
            linarith
          exact ⟨hE_final, he_final⟩

/-- Coupled micro-macro Parareal convergence bound under conditional-equilibrium lifting. -/
theorem coupled_error_bound_equilibrium
    {C₀ K₁ K₂ A_pow ε : ℝ} {N : ℕ} {E e : ℕ → ℕ → ℝ}
    (hC₀ : 0 < C₀) (hK₁ : 0 < K₁) (hK₂ : 0 < K₂) (hA : 0 ≤ A_pow)
    (hε₀ : 0 < ε) (hε₁ : ε < 1)
    (hE0 : ∀ n ≤ N, E 0 n ≤ C₀ * ε) (he0 : ∀ n ≤ N, e 0 n ≤ C₀ * ε)
    (hZero : ∀ k, E (k + 1) 0 = 0 ∧ e (k + 1) 0 = 0)
    (hMacro : ∀ k n, 1 ≤ n → n ≤ N →
      E (k + 1) n ≤ K₁ * ε * ∑ p ∈ Finset.Ico 1 n, A_pow ^ (n - 1 - p) * (E k p + e k p))
    (hMicro : ∀ k n, 1 ≤ n → n ≤ N →
      e (k + 1) n ≤ K₂ * (E k (n - 1) + ε * e k (n - 1) + E (k + 1) n))
    (k n : ℕ) (hn : n ≤ N) :
    E k n ≤ pararealEqConst C₀ K₁ K₂ N A_pow k * ε ^ (1 + ⌈(k : ℝ) / 2⌉₊) ∧
    e k n ≤ pararealEqConst C₀ K₁ K₂ N A_pow k * ε ^ (1 + ⌊(k : ℝ) / 2⌋₊) := by
  simpa [pararealEqConst_def, natCeil_div_two, natFloor_div_two] using coupled_error_bound_core
    (a := fun m ↦ 1 + (m + 1) / 2) (b := fun m ↦ 1 + m / 2)
    hC₀ hK₁ hK₂ hA hε₀ hε₁ (fun _ ↦ by omega) (fun _ ↦ by omega) (fun _ ↦ rfl)
    (fun m hm ↦ by simpa using hE0 m hm) (fun m hm ↦ by simpa using he0 m hm)
    hZero hMacro hMicro k n hn

/-- Uniform supremum form over `0 ≤ n ≤ N` (`Fin (N + 1)`) of `coupled_error_bound_equilibrium`. -/
theorem coupled_error_bound_equilibrium_sup
    {C₀ K₁ K₂ A_pow ε : ℝ} {N : ℕ} {E e : ℕ → ℕ → ℝ}
    (hC₀ : 0 < C₀) (hK₁ : 0 < K₁) (hK₂ : 0 < K₂) (hA : 0 ≤ A_pow)
    (hε₀ : 0 < ε) (hε₁ : ε < 1)
    (hE0 : ∀ n ≤ N, E 0 n ≤ C₀ * ε) (he0 : ∀ n ≤ N, e 0 n ≤ C₀ * ε)
    (hZero : ∀ k, E (k + 1) 0 = 0 ∧ e (k + 1) 0 = 0)
    (hMacro : ∀ k n, 1 ≤ n → n ≤ N →
      E (k + 1) n ≤ K₁ * ε * ∑ p ∈ Finset.Ico 1 n, A_pow ^ (n - 1 - p) * (E k p + e k p))
    (hMicro : ∀ k n, 1 ≤ n → n ≤ N →
      e (k + 1) n ≤ K₂ * (E k (n - 1) + ε * e k (n - 1) + E (k + 1) n)) (k : ℕ) :
    Finset.univ.sup' Finset.univ_nonempty (fun i : Fin (N + 1) ↦ E k i.1) ≤
      pararealEqConst C₀ K₁ K₂ N A_pow k * ε ^ (1 + ⌈(k : ℝ) / 2⌉₊) ∧
    Finset.univ.sup' Finset.univ_nonempty (fun i : Fin (N + 1) ↦ e k i.1) ≤
      pararealEqConst C₀ K₁ K₂ N A_pow k * ε ^ (1 + ⌊(k : ℝ) / 2⌋₊) :=
  ⟨Finset.sup'_le _ _ fun i _ ↦ (coupled_error_bound_equilibrium hC₀ hK₁ hK₂ hA hε₀ hε₁
      hE0 he0 hZero hMacro hMicro k i.1 (Nat.le_of_lt_succ i.2)).1,
    Finset.sup'_le _ _ fun i _ ↦ (coupled_error_bound_equilibrium hC₀ hK₁ hK₂ hA hε₀ hε₁
      hE0 he0 hZero hMacro hMicro k i.1 (Nat.le_of_lt_succ i.2)).2⟩

/-- Unweighted specialization (`A_pow = 1`) of `coupled_error_bound_equilibrium`. -/
theorem coupled_error_bound_equilibrium_unweighted
    {C₀ K₁ K₂ ε : ℝ} {N : ℕ} {E e : ℕ → ℕ → ℝ}
    (hC₀ : 0 < C₀) (hK₁ : 0 < K₁) (hK₂ : 0 < K₂) (hε₀ : 0 < ε) (hε₁ : ε < 1)
    (hE0 : ∀ n ≤ N, E 0 n ≤ C₀ * ε) (he0 : ∀ n ≤ N, e 0 n ≤ C₀ * ε)
    (hZero : ∀ k, E (k + 1) 0 = 0 ∧ e (k + 1) 0 = 0)
    (hMacro : ∀ k n, 1 ≤ n → n ≤ N →
      E (k + 1) n ≤ K₁ * ε * ∑ p ∈ Finset.Ico 1 n, (E k p + e k p))
    (hMicro : ∀ k n, 1 ≤ n → n ≤ N →
      e (k + 1) n ≤ K₂ * (E k (n - 1) + ε * e k (n - 1) + E (k + 1) n))
    (k n : ℕ) (hn : n ≤ N) :
    E k n ≤ pararealEqConst C₀ K₁ K₂ N 1 k * ε ^ (1 + ⌈(k : ℝ) / 2⌉₊) ∧
    e k n ≤ pararealEqConst C₀ K₁ K₂ N 1 k * ε ^ (1 + ⌊(k : ℝ) / 2⌋₊) :=
  coupled_error_bound_equilibrium hC₀ hK₁ hK₂ zero_le_one hε₀ hε₁ hE0 he0 hZero
    (fun j m hm1 hmN ↦ by simpa using hMacro j m hm1 hmN) hMicro k n hn

/-- Coupled micro-macro Parareal convergence bound under initial-condition lifting. -/
theorem coupled_error_bound_initLift
    {C₀ K₁ K₂ A_pow ε : ℝ} {N : ℕ} {E e : ℕ → ℕ → ℝ}
    (hC₀ : 0 < C₀) (hK₁ : 0 < K₁) (hK₂ : 0 < K₂) (hA : 0 ≤ A_pow)
    (hε₀ : 0 < ε) (hε₁ : ε < 1)
    (hE0 : ∀ n ≤ N, E 0 n ≤ C₀ * ε) (he0 : ∀ n ≤ N, e 0 n ≤ C₀)
    (hZero : ∀ k, E (k + 1) 0 = 0 ∧ e (k + 1) 0 = 0)
    (hMacro : ∀ k n, 1 ≤ n → n ≤ N →
      E (k + 1) n ≤ K₁ * ε * ∑ p ∈ Finset.Ico 1 n, A_pow ^ (n - 1 - p) * (E k p + e k p))
    (hMicro : ∀ k n, 1 ≤ n → n ≤ N →
      e (k + 1) n ≤ K₂ * (E k (n - 1) + ε * e k (n - 1) + E (k + 1) n))
    (k n : ℕ) (hn : n ≤ N) :
    E k n ≤ pararealInitConst C₀ K₁ K₂ N A_pow k * ε ^ ⌈((k : ℝ) + 1) / 2⌉₊ ∧
    e k n ≤ pararealInitConst C₀ K₁ K₂ N A_pow k * ε ^ ⌊((k : ℝ) + 1) / 2⌋₊ := by
  simpa [pararealInitConst_def, natCeil_add_one_div_two, natFloor_add_one_div_two] using
    coupled_error_bound_core (a := fun m ↦ m / 2 + 1) (b := fun m ↦ (m + 1) / 2)
      hC₀ hK₁ hK₂ hA hε₀ hε₁ (fun _ ↦ by omega) (fun _ ↦ by omega) (fun _ ↦ by omega)
      (fun m hm ↦ by simpa using hE0 m hm) (fun m hm ↦ by simpa using he0 m hm)
      hZero hMacro hMicro k n hn

/-- Uniform supremum form over `0 ≤ n ≤ N` (`Fin (N + 1)`) of `coupled_error_bound_initLift`. -/
theorem coupled_error_bound_initLift_sup
    {C₀ K₁ K₂ A_pow ε : ℝ} {N : ℕ} {E e : ℕ → ℕ → ℝ}
    (hC₀ : 0 < C₀) (hK₁ : 0 < K₁) (hK₂ : 0 < K₂) (hA : 0 ≤ A_pow)
    (hε₀ : 0 < ε) (hε₁ : ε < 1)
    (hE0 : ∀ n ≤ N, E 0 n ≤ C₀ * ε) (he0 : ∀ n ≤ N, e 0 n ≤ C₀)
    (hZero : ∀ k, E (k + 1) 0 = 0 ∧ e (k + 1) 0 = 0)
    (hMacro : ∀ k n, 1 ≤ n → n ≤ N →
      E (k + 1) n ≤ K₁ * ε * ∑ p ∈ Finset.Ico 1 n, A_pow ^ (n - 1 - p) * (E k p + e k p))
    (hMicro : ∀ k n, 1 ≤ n → n ≤ N →
      e (k + 1) n ≤ K₂ * (E k (n - 1) + ε * e k (n - 1) + E (k + 1) n)) (k : ℕ) :
    Finset.univ.sup' Finset.univ_nonempty (fun i : Fin (N + 1) ↦ E k i.1) ≤
      pararealInitConst C₀ K₁ K₂ N A_pow k * ε ^ ⌈((k : ℝ) + 1) / 2⌉₊ ∧
    Finset.univ.sup' Finset.univ_nonempty (fun i : Fin (N + 1) ↦ e k i.1) ≤
      pararealInitConst C₀ K₁ K₂ N A_pow k * ε ^ ⌊((k : ℝ) + 1) / 2⌋₊ :=
  ⟨Finset.sup'_le _ _ fun i _ ↦ (coupled_error_bound_initLift hC₀ hK₁ hK₂ hA hε₀ hε₁
      hE0 he0 hZero hMacro hMicro k i.1 (Nat.le_of_lt_succ i.2)).1,
    Finset.sup'_le _ _ fun i _ ↦ (coupled_error_bound_initLift hC₀ hK₁ hK₂ hA hε₀ hε₁
      hE0 he0 hZero hMacro hMicro k i.1 (Nat.le_of_lt_succ i.2)).2⟩

/-- Unweighted specialization (`A_pow = 1`) of `coupled_error_bound_initLift`. -/
theorem coupled_error_bound_initLift_unweighted
    {C₀ K₁ K₂ ε : ℝ} {N : ℕ} {E e : ℕ → ℕ → ℝ}
    (hC₀ : 0 < C₀) (hK₁ : 0 < K₁) (hK₂ : 0 < K₂) (hε₀ : 0 < ε) (hε₁ : ε < 1)
    (hE0 : ∀ n ≤ N, E 0 n ≤ C₀ * ε) (he0 : ∀ n ≤ N, e 0 n ≤ C₀)
    (hZero : ∀ k, E (k + 1) 0 = 0 ∧ e (k + 1) 0 = 0)
    (hMacro : ∀ k n, 1 ≤ n → n ≤ N →
      E (k + 1) n ≤ K₁ * ε * ∑ p ∈ Finset.Ico 1 n, (E k p + e k p))
    (hMicro : ∀ k n, 1 ≤ n → n ≤ N →
      e (k + 1) n ≤ K₂ * (E k (n - 1) + ε * e k (n - 1) + E (k + 1) n))
    (k n : ℕ) (hn : n ≤ N) :
    E k n ≤ pararealInitConst C₀ K₁ K₂ N 1 k * ε ^ ⌈((k : ℝ) + 1) / 2⌉₊ ∧
    e k n ≤ pararealInitConst C₀ K₁ K₂ N 1 k * ε ^ ⌊((k : ℝ) + 1) / 2⌋₊ :=
  coupled_error_bound_initLift hC₀ hK₁ hK₂ zero_le_one hε₀ hε₁ hE0 he0 hZero
    (fun j m hm1 hmN ↦ by simpa using hMacro j m hm1 hmN) hMicro k n hn

end CoupledErrorEngine

end Papers.arxiv_2501_19210
