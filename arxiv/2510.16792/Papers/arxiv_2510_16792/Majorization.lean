module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhi Gu, Wai Ho Mow, "Non-Orthogonal Pilot
   Sequence Design for Multi-Cells Interference Networks", arXiv:2510.16792 (v1),
   https://arxiv.org/abs/2510.16792v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.Kronecker
public import PaperLib.Optimization.Nonconvex.MajorizationMinimization.Basic
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.Vec
public import Mathlib.Topology.Order.MonotoneConvergence
import PaperLib.Algebra.CentralSimple.ReducedCharpoly
import PaperLib.LinearAlgebra.Charpoly.SylvesterResultant.Splits
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.FieldTheory.IsAlgClosed.Spectrum
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs

/-!
# Majorization-Minimization Framework, Quadratic Majorization, and Spectral Bounds

This module formalizes the general majorization-minimization (MM) optimization framework (bridged
to `Optimization.IsMajorizerOn`), the Hermitian quadratic majorization lemma, the block selection
and rank-one cross-block operators $\mathbf{T}_n$, $\mathbf{U}_{ij}$, and $\mathbf{\Lambda}_1$,
the analytical spectrum and maximum eigenvalue $\lambda_1 = \tau$ of $\mathbf{\Lambda}_1$
(Theorem 3), and the full Kronecker product characteristic polynomial, eigenvalue multiset,
spectrum, conjugation invariance, and Loewner order transfer properties (Lemma 2) from Section IV
of Zhi Gu and Wai Ho Mow, *"Non-Orthogonal Pilot Sequence Design for Multi-Cells Interference
Networks"* (`arXiv:2510.16792v1`).

All results in this module are proved under standard Lean axioms.

## Main declarations

* `IsMajorizerOn`, `IsGlobalMajorizer`, `optimization_isMajorizerOn_iff_forall`,
  `isGlobalMajorizer_iff_optimization_isMajorizerOn`, `mm_step_chain`, `mm_step_objective_le`,
  `mm_trajectory_antitone`, `mm_trajectory_tendsto_iInf`,
  `mm_trajectory_antitone_of_optimization`, `mm_trajectory_tendsto_of_optimization`:
  majorization-minimization surrogates bridged to `Optimization.IsMajorizerOn`, monotone descent,
  and convergence of bounded-below trajectories to their infimum.
* `quadForm`, `quadMajorizer`, `quadMajorizer_sub_quadForm`, `quadMajorizer_isGlobalMajorizer`,
  `quadMajorizerUnscaled`, `quadMajorizerUnscaled_not_majorizer`:
  Hermitian quadratic majorization surrogate (Lemma 1) and counterexample to the unscaled variant.
* `UserIdx`, `weightMatrix`, `blockSelectMatrix`, `crossBlockMatrix`, `lambda1Matrix`:
  flattened cell-user index, expanded weight matrix $\mathbf{W} = \mathbf{B} \otimes \mathbf{1}_K$,
  block selection $\mathbf{T}_n$, cross-block $\mathbf{U}_{ij} = \mathbf{T}_i^H \mathbf{T}_j$, and
  $\mathbf{\Lambda}_1 = \sum_{i,j} w_{i,j} \mathrm{vec}(\mathbf{U}_{ij})
  \mathrm{vec}(\mathbf{U}_{ij})^H$.
* `isHermitian_eigenvalues₀_zero_smul_one_sub_posSemidef`,
  `isHermitian_eigenvalues₀_zero_eq_of_posSemidef_of_eigenvector`, `lambda1Matrix_max_eigenvalue`,
  `lambda1Matrix_mem_spectrum_iff`, `lambda1Matrix_mem_spectrum_zero_or`:
  Hermitian maximum-eigenvalue characterization, real spectrum of $\mathbf{\Lambda}_1$, and
  Theorem 3 ($\lambda_{\max}(\mathbf{\Lambda}_1) = \tau$).
* `charpoly_kronecker_complex`, `roots_charpoly_kronecker_complex`, `spectrum_kronecker_complex`,
  `isHermitian_kronecker_spectrum_real`, `isHermitian_kronecker_one_spectrum_real`,
  `isHermitian_kronecker_one_max_eigenvalue`, `isHermitian_map_star_eigenvalues₀`,
  `isHermitian_map_star_max_eigenvalue`:
  full Lemma 2 (Kronecker characteristic polynomial, eigenvalue multiset, complex and Hermitian
  real spectra, identity-factor invariance, and entrywise-conjugation invariance).

## Source correspondence

* Section IV-A, Problem $\mathcal{P}3$ (Eq. 27), surrogate conditions (1)–(2), and monotone
  descent chain (Eq. 29): `IsMajorizerOn`, `IsGlobalMajorizer`,
  `optimization_isMajorizerOn_iff_forall`, `isGlobalMajorizer_iff_optimization_isMajorizerOn`,
  `mm_step_chain`, `mm_step_objective_le`, `mm_trajectory_antitone`,
  `mm_trajectory_antitone_of_optimization`.
* Section IV-D, Convergence Analysis: `mm_trajectory_iInf_nonneg`,
  `mm_trajectory_tendsto_iInf`, `mm_trajectory_tendsto_of_optimization`.
* Section IV-B, Lemma 1: `quadForm`, `quadMajorizer`,
  `quadMajorizer_sub_quadForm`, `quadMajorizer_self`, `quadMajorizer_isGlobalMajorizer`.
* Section IV-B, Eqs. (30)–(37): `UserIdx`, `weightMatrix`, `blockSelectMatrix`,
  `blockSelectMatrix_mulVec`, `crossBlockMatrix`, `star_dotProduct_crossBlockMatrix_mulVec`,
  `lambda1Matrix`.
* Section IV-C, Theorem 3: `star_vec_crossBlockMatrix_dotProduct_vec`,
  `lambda1Matrix_mulVec_vec_crossBlockMatrix`, `tau_smul_one_sub_lambda1Matrix_posSemidef`,
  `lambda1Matrix_quadForm_le_tau`, `lambda1Matrix_achieves_tau`,
  `lambda1Matrix_max_eigenvalue`, `lambda1Matrix_max_eigenvalue_of_diag_zero`,
  `lambda1Matrix_mem_spectrum_iff`, `lambda1Matrix_mem_spectrum_zero_or`.
* Section IV-C, Lemma 2 and Eq. (49): `weightMatrix_eq_kronecker_ones`,
  `kronecker_mulVec_eigenvector`, `star_dotProduct_kronecker_one_mulVec`,
  `kronecker_one_posSemidef`, `smul_one_sub_kronecker_one_posSemidef`,
  `charpoly_kronecker_complex`, `roots_charpoly_kronecker_complex`,
  `spectrum_kronecker_complex`, `isHermitian_kronecker_spectrum_real`,
  `isHermitian_kronecker_one_spectrum_real`, `isHermitian_kronecker_one_max_eigenvalue`,
  `isHermitian_map_star_eigenvalues₀`, `isHermitian_map_star_max_eigenvalue`.

## Formalization notes

* In Section IV-B, Lemma 1 (`\label{lemma1}`, line 478 of `Manuscript_v6.tex`), the quadratic
  surrogate for $\mathbf{x}^H \mathbf{L} \mathbf{x}$ is printed without the factor of $2$ on the
  real linear term:
  $\mathbf{x}^H \mathbf{M} \mathbf{x} + \mathrm{Re}(\mathbf{x}^H(\mathbf{L} - \mathbf{M})
  \mathbf{x}_0) + \mathbf{x}_0^H(\mathbf{M} - \mathbf{L})\mathbf{x}_0$.
  At $\mathbf{x} = \mathbf{x}_0$, this unscaled expression evaluates to
  $\mathbf{x}_0^H \mathbf{M} \mathbf{x}_0$ rather than $\mathbf{x}_0^H \mathbf{L} \mathbf{x}_0$
  (`quadMajorizerUnscaled_self`), violating the tangency condition $u(\mathbf{x}_0, \mathbf{x}_0) =
  f(\mathbf{x}_0)$ whenever $\mathbf{x}_0^H (\mathbf{M} - \mathbf{L}) \mathbf{x}_0 \ne 0$
  (`quadMajorizerUnscaled_not_majorizer`). The paper's subsequent applications of Lemma 1 in
  Eq. (38) (line 532) and Eq. (43) (line 575) include the factor of $2$, matching the cited
  source Song, Babu, and Palomar (`\cite{song2015optimization}`, Lemma 1). We formalize both the
  repaired majorizer `quadMajorizer` (with the factor of $2$) and the counterexample to the
  unscaled expression `quadMajorizerUnscaled`.
-/

@[expose] public section

namespace Papers.arxiv_2510_16792

open Matrix
open scoped ComplexOrder Kronecker

/-! ### Section IV-A: The Majorization-Minimization (MM) Framework -/

/-- A function `u : α → α → ℝ` majorizes `f : α → ℝ` on a constraint set `X : Set α` at an anchor
point `x₀ : α` if `f x ≤ u x x₀` for all `x ∈ X` and `u x₀ x₀ = f x₀`. -/
def IsMajorizerOn {α : Type*} (f : α → ℝ) (u : α → α → ℝ) (X : Set α) (x₀ : α) : Prop :=
  (∀ x ∈ X, f x ≤ u x x₀) ∧ u x₀ x₀ = f x₀

/-- Definitional expansion of `IsMajorizerOn`. -/
theorem isMajorizerOn_def {α : Type*} (f : α → ℝ) (u : α → α → ℝ) (X : Set α) (x₀ : α) :
    IsMajorizerOn f u X x₀ = ((∀ x ∈ X, f x ≤ u x x₀) ∧ u x₀ x₀ = f x₀) :=
  rfl

/-- Characterization of `IsMajorizerOn` in terms of upper-bound and tangency conditions. -/
@[simp, grind =]
theorem isMajorizerOn_iff {α : Type*} {f : α → ℝ} {u : α → α → ℝ} {X : Set α} {x₀ : α} :
    IsMajorizerOn f u X x₀ ↔ (∀ x ∈ X, f x ≤ u x x₀) ∧ u x₀ x₀ = f x₀ :=
  Iff.rfl

/-- A majorizer `u` of `f` on `X` at `x₀` upper-bounds `f` at every feasible point `x ∈ X`. -/
theorem IsMajorizerOn.le {α : Type*} {f : α → ℝ} {u : α → α → ℝ} {X : Set α} {x₀ x : α}
    (h : IsMajorizerOn f u X x₀) (hx : x ∈ X) : f x ≤ u x x₀ :=
  h.1 x hx

/-- A majorizer `u` of `f` on `X` at `x₀` coincides with `f` at the anchor point `x₀`. -/
theorem IsMajorizerOn.self_eq {α : Type*} {f : α → ℝ} {u : α → α → ℝ} {X : Set α} {x₀ : α}
    (h : IsMajorizerOn f u X x₀) : u x₀ x₀ = f x₀ :=
  h.2

/-- Majorization on a larger constraint set `Y` restricts to any subset `X ⊆ Y`. -/
theorem IsMajorizerOn.mono {α : Type*} {f : α → ℝ} {u : α → α → ℝ} {X Y : Set α} {x₀ : α}
    (h : IsMajorizerOn f u Y x₀) (hXY : X ⊆ Y) : IsMajorizerOn f u X x₀ :=
  ⟨fun x hx ↦ h.1 x (hXY hx), h.2⟩

/-- Transitivity of majorization at a fixed anchor point `x₀`: if `u₁` majorizes `f` on `X` at
`x₀` and `u₂` majorizes `fun x ↦ u₁ x x₀` on `X` at `x₀`, then `u₂` majorizes `f` on `X` at `x₀`. -/
theorem IsMajorizerOn.trans {α : Type*} {f : α → ℝ} {u₁ u₂ : α → α → ℝ} {X : Set α} {x₀ : α}
    (h₁ : IsMajorizerOn f u₁ X x₀) (h₂ : IsMajorizerOn (fun x ↦ u₁ x x₀) u₂ X x₀) :
    IsMajorizerOn f u₂ X x₀ :=
  ⟨fun x hx ↦ (h₁.1 x hx).trans (h₂.1 x hx), h₂.2.trans h₁.2⟩

/-- Positive scalar multiplication preserves `IsMajorizerOn`. -/
theorem IsMajorizerOn.smul {α : Type*} {f : α → ℝ} {u : α → α → ℝ} {X : Set α} {x₀ : α}
    (h : IsMajorizerOn f u X x₀) {c : ℝ} (hc : 0 ≤ c) :
    IsMajorizerOn (fun x ↦ c * f x) (fun x y ↦ c * u x y) X x₀ :=
  ⟨fun x hx ↦ mul_le_mul_of_nonneg_left (h.1 x hx) hc, by dsimp; rw [h.2]⟩

/-- A function `u : α → α → ℝ` is a global majorizer of `f : α → ℝ` if it majorizes `f` on
`Set.univ` at every anchor point `x₀ : α`. -/
def IsGlobalMajorizer {α : Type*} (f : α → ℝ) (u : α → α → ℝ) : Prop :=
  ∀ x₀ : α, IsMajorizerOn f u Set.univ x₀

/-- Definitional expansion of `IsGlobalMajorizer`. -/
theorem isGlobalMajorizer_def {α : Type*} (f : α → ℝ) (u : α → α → ℝ) :
    IsGlobalMajorizer f u = ∀ x₀ : α, IsMajorizerOn f u Set.univ x₀ :=
  rfl

/-- Characterization of `IsGlobalMajorizer` by global upper-bound and tangency conditions at every
anchor point. -/
@[simp, grind =]
theorem isGlobalMajorizer_iff {α : Type*} {f : α → ℝ} {u : α → α → ℝ} :
    IsGlobalMajorizer f u ↔ ∀ x₀ : α, (∀ x : α, f x ≤ u x x₀) ∧ u x₀ x₀ = f x₀ := by
  simp [IsGlobalMajorizer]

/-- A global majorizer restricts to a majorizer on any constraint set `X` at any anchor `x₀`. -/
theorem IsGlobalMajorizer.isMajorizerOn {α : Type*} {f : α → ℝ} {u : α → α → ℝ}
    (h : IsGlobalMajorizer f u) (X : Set α) (x₀ : α) : IsMajorizerOn f u X x₀ :=
  (h x₀).mono (Set.subset_univ X)

/-- A global majorizer `u` of `f` satisfies `f x ≤ u x x₀` for all `x, x₀ : α`. -/
theorem IsGlobalMajorizer.le {α : Type*} {f : α → ℝ} {u : α → α → ℝ}
    (h : IsGlobalMajorizer f u) (x x₀ : α) : f x ≤ u x x₀ :=
  (h x₀).1 x (Set.mem_univ x)

/-- A global majorizer `u` of `f` satisfies `u x₀ x₀ = f x₀` for all `x₀ : α`. -/
theorem IsGlobalMajorizer.self_eq {α : Type*} {f : α → ℝ} {u : α → α → ℝ}
    (h : IsGlobalMajorizer f u) (x₀ : α) : u x₀ x₀ = f x₀ :=
  (h x₀).2

/-- Pulling back a global majorizer along any map `g : α → β` yields a global majorizer of
`f ∘ g`. -/
theorem IsGlobalMajorizer.comp {α β : Type*} {f : β → ℝ} {u : β → β → ℝ}
    (h : IsGlobalMajorizer f u) (g : α → β) :
    IsGlobalMajorizer (fun x ↦ f (g x)) (fun x x₀ ↦ u (g x) (g x₀)) :=
  fun x₀ ↦ ⟨fun x _ ↦ h.le (g x) (g x₀), h.self_eq (g x₀)⟩

/-- The fundamental MM descent chain
$f(x_1) \le u(x_1, x_0) \le u(x_0, x_0) = f(x_0)$ for a single majorization-minimization step. -/
theorem mm_step_chain {α : Type*} {f : α → ℝ} {u : α → α → ℝ} {X : Set α} {x₀ x₁ : α}
    (hmaj : IsMajorizerOn f u X x₀) (hx₁ : x₁ ∈ X) (hmin : u x₁ x₀ ≤ u x₀ x₀) :
    f x₁ ≤ u x₁ x₀ ∧ u x₁ x₀ ≤ u x₀ x₀ ∧ u x₀ x₀ = f x₀ :=
  ⟨hmaj.1 x₁ hx₁, hmin, hmaj.2⟩

/-- A single MM step decreasing the surrogate value at `x₀` monotonically decreases the objective
value: $f(x_1) \le f(x_0)$. -/
theorem mm_step_objective_le {α : Type*} {f : α → ℝ} {u : α → α → ℝ} {X : Set α} {x₀ x₁ : α}
    (hmaj : IsMajorizerOn f u X x₀) (hx₁ : x₁ ∈ X) (hmin : u x₁ x₀ ≤ u x₀ x₀) :
    f x₁ ≤ f x₀ :=
  (hmaj.1 x₁ hx₁).trans (hmin.trans hmaj.2.le)

/-- If `x₁ ∈ X` minimizes `x ↦ u x x₀` over `X` and `x₀ ∈ X`, then `f x₁ ≤ f x₀`. -/
theorem mm_step_objective_le_of_forall_le {α : Type*} {f : α → ℝ} {u : α → α → ℝ} {X : Set α}
    {x₀ x₁ : α} (hmaj : IsMajorizerOn f u X x₀) (hx₀ : x₀ ∈ X) (hx₁ : x₁ ∈ X)
    (hmin : ∀ x ∈ X, u x₁ x₀ ≤ u x x₀) :
    f x₁ ≤ f x₀ :=
  mm_step_objective_le hmaj hx₁ (hmin x₀ hx₀)

/-- Along any feasible MM trajectory `xSeq : ℕ → α` satisfying the surrogate descent condition
$u(x^{(l+1)}, x^{(l)}) \le u(x^{(l)}, x^{(l)})$, the sequence of objective values
$l \mapsto f(x^{(l)})$ is monotone nonincreasing (`Antitone`). -/
theorem mm_trajectory_antitone {α : Type*} {f : α → ℝ} {u : α → α → ℝ} {X : Set α}
    (xSeq : ℕ → α) (hmem : ∀ l, xSeq l ∈ X) (hmaj : ∀ l, IsMajorizerOn f u X (xSeq l))
    (hstep : ∀ l, u (xSeq (l + 1)) (xSeq l) ≤ u (xSeq l) (xSeq l)) :
    Antitone (fun l ↦ f (xSeq l)) :=
  antitone_nat_of_succ_le fun l ↦ mm_step_objective_le (hmaj l) (hmem (l + 1)) (hstep l)

/-- Along any feasible MM trajectory, every iterate has objective value bounded above by the
initial objective value $f(x^{(0)})$. -/
theorem mm_trajectory_le_initial {α : Type*} {f : α → ℝ} {u : α → α → ℝ} {X : Set α}
    (xSeq : ℕ → α) (hmem : ∀ l, xSeq l ∈ X) (hmaj : ∀ l, IsMajorizerOn f u X (xSeq l))
    (hstep : ∀ l, u (xSeq (l + 1)) (xSeq l) ≤ u (xSeq l) (xSeq l)) (l : ℕ) :
    f (xSeq l) ≤ f (xSeq 0) :=
  mm_trajectory_antitone xSeq hmem hmaj hstep (Nat.zero_le l)

/-- If the objective `f` is nonnegative on `X`, the range of objective values along any feasible
trajectory in `X` is bounded below by `0`. -/
theorem mm_trajectory_bddBelow {α : Type*} {f : α → ℝ} {X : Set α}
    (xSeq : ℕ → α) (hmem : ∀ l, xSeq l ∈ X) (hbdd : ∀ x ∈ X, 0 ≤ f x) :
    BddBelow (Set.range (fun l ↦ f (xSeq l))) := by
  refine ⟨0, ?_⟩
  rintro _ ⟨l, rfl⟩
  exact hbdd (xSeq l) (hmem l)

/-- If `f` is nonnegative on `X`, the infimum of objective values along a feasible trajectory is
nonnegative. -/
theorem mm_trajectory_iInf_nonneg {α : Type*} {f : α → ℝ} {X : Set α}
    (xSeq : ℕ → α) (hmem : ∀ l, xSeq l ∈ X) (hbdd : ∀ x ∈ X, 0 ≤ f x) :
    0 ≤ ⨅ l, f (xSeq l) :=
  Real.iInf_nonneg fun l ↦ hbdd (xSeq l) (hmem l)

/-- If `f` is nonnegative on `X`, the infimum of objective values along a feasible trajectory is a
lower bound for every iterate's objective value. -/
theorem mm_trajectory_iInf_le {α : Type*} {f : α → ℝ} {X : Set α}
    (xSeq : ℕ → α) (hmem : ∀ l, xSeq l ∈ X) (hbdd : ∀ x ∈ X, 0 ≤ f x) (l : ℕ) :
    (⨅ k, f (xSeq k)) ≤ f (xSeq l) :=
  ciInf_le (mm_trajectory_bddBelow xSeq hmem hbdd) l

/-- Along any feasible MM trajectory for a nonnegative objective `f` on `X`, the sequence of
objective values $l \mapsto f(x^{(l)})$ converges to its finite infimum $\inf_l f(x^{(l)})$. -/
theorem mm_trajectory_tendsto_iInf {α : Type*} {f : α → ℝ} {u : α → α → ℝ} {X : Set α}
    (xSeq : ℕ → α) (hmem : ∀ l, xSeq l ∈ X) (hmaj : ∀ l, IsMajorizerOn f u X (xSeq l))
    (hstep : ∀ l, u (xSeq (l + 1)) (xSeq l) ≤ u (xSeq l) (xSeq l))
    (hbdd : ∀ x ∈ X, 0 ≤ f x) :
    Filter.Tendsto (fun l ↦ f (xSeq l)) Filter.atTop (nhds (⨅ l, f (xSeq l))) :=
  tendsto_atTop_ciInf (mm_trajectory_antitone xSeq hmem hmaj hstep)
    (mm_trajectory_bddBelow xSeq hmem hbdd)

section
open PaperLib

/-- Equivalence between the canonical set-level majorization predicate `Optimization.IsMajorizerOn`
and pointwise `IsMajorizerOn` at every anchor point `x₀ ∈ X`. -/
theorem optimization_isMajorizerOn_iff_forall {α : Type*} {f : α → ℝ} {u : α → α → ℝ} {X : Set α} :
    Optimization.IsMajorizerOn f u X ↔ ∀ x₀ ∈ X, IsMajorizerOn f u X x₀ := by
  rw [Optimization.isMajorizerOn_iff]
  exact ⟨fun h x₀ hx₀ ↦ ⟨(h x₀ hx₀).2, (h x₀ hx₀).1⟩,
    fun h x₀ hx₀ ↦ ⟨(h x₀ hx₀).2, (h x₀ hx₀).1⟩⟩

/-- Equivalence between `IsGlobalMajorizer f u` and `Optimization.IsMajorizerOn f u Set.univ`. -/
theorem isGlobalMajorizer_iff_optimization_isMajorizerOn {α : Type*} {f : α → ℝ}
    {u : α → α → ℝ} :
    IsGlobalMajorizer f u ↔ Optimization.IsMajorizerOn f u Set.univ := by
  rw [optimization_isMajorizerOn_iff_forall, IsGlobalMajorizer]
  simp

/-- Monotone descent along an MM trajectory via `Optimization.IsMajorizerOn.antitone_of_step`. -/
theorem mm_trajectory_antitone_of_optimization {α : Type*} {f : α → ℝ} {u : α → α → ℝ} {X : Set α}
    (hmaj : Optimization.IsMajorizerOn f u X) (xSeq : ℕ → α) (hmem : ∀ l, xSeq l ∈ X)
    (hstep : ∀ l, u (xSeq (l + 1)) (xSeq l) ≤ u (xSeq l) (xSeq l)) :
    Antitone (fun l ↦ f (xSeq l)) :=
  hmaj.antitone_of_step hmem hstep

/-- Convergence of a bounded-below MM trajectory to its infimum via
`Optimization.IsMajorizerOn.tendsto_atTop_ciInf_of_step`. -/
theorem mm_trajectory_tendsto_of_optimization {α : Type*} {f : α → ℝ} {u : α → α → ℝ} {X : Set α}
    (hmaj : Optimization.IsMajorizerOn f u X) (xSeq : ℕ → α) (hmem : ∀ l, xSeq l ∈ X)
    (hstep : ∀ l, u (xSeq (l + 1)) (xSeq l) ≤ u (xSeq l) (xSeq l))
    {fstar : ℝ} (hbdd : ∀ x ∈ X, fstar ≤ f x) :
    fstar ≤ ⨅ l, f (xSeq l) ∧
      Filter.Tendsto (fun l ↦ f (xSeq l)) Filter.atTop (nhds (⨅ l, f (xSeq l))) :=
  hmaj.tendsto_atTop_ciInf_of_step hmem hstep hbdd

end

/-! ### Section IV-B: Quadratic Majorization Lemma and Unscaled-Variant Analysis -/

/-- The real quadratic form $\mathrm{Re}(\mathbf{x}^H \mathbf{L} \mathbf{x})$ associated with a
complex matrix $\mathbf{L} \in \mathbb{C}^{n \times n}$ and vector $\mathbf{x} \in \mathbb{C}^n$. -/
def quadForm {n : Type*} [Fintype n] (L : Matrix n n ℂ) (x : n → ℂ) : ℝ :=
  (star x ⬝ᵥ (L *ᵥ x)).re

/-- Definitional evaluation of `quadForm`. -/
@[simp, grind =]
theorem quadForm_apply {n : Type*} [Fintype n] (L : Matrix n n ℂ) (x : n → ℂ) :
    quadForm L x = (star x ⬝ᵥ (L *ᵥ x)).re :=
  rfl

/-- A quadratic form evaluated at the zero vector vanishes. -/
theorem quadForm_zero {n : Type*} [Fintype n] (L : Matrix n n ℂ) :
    quadForm L 0 = 0 := by
  simp [quadForm]

/-- The quadratic form of the zero matrix vanishes identically. -/
theorem quadForm_zero_matrix {n : Type*} [Fintype n] (x : n → ℂ) :
    quadForm (0 : Matrix n n ℂ) x = 0 := by
  simp [quadForm]

/-- The quadratic form of the identity matrix equals `(star x ⬝ᵥ x).re`. -/
theorem quadForm_one {n : Type*} [Fintype n] [DecidableEq n] (x : n → ℂ) :
    quadForm (1 : Matrix n n ℂ) x = (star x ⬝ᵥ x).re := by
  simp [quadForm]

/-- Linearity of `quadForm` in the matrix argument under addition. -/
theorem quadForm_add {n : Type*} [Fintype n] (A B : Matrix n n ℂ) (x : n → ℂ) :
    quadForm (A + B) x = quadForm A x + quadForm B x := by
  simp [quadForm, add_mulVec, dotProduct_add]

/-- Linearity of `quadForm` in the matrix argument under subtraction. -/
theorem quadForm_sub {n : Type*} [Fintype n] (A B : Matrix n n ℂ) (x : n → ℂ) :
    quadForm (A - B) x = quadForm A x - quadForm B x := by
  simp [quadForm, sub_mulVec, dotProduct_sub]

/-- Real scalar homogeneity of `quadForm` in the matrix argument. -/
theorem quadForm_smul_real {n : Type*} [Fintype n] (c : ℝ) (L : Matrix n n ℂ) (x : n → ℂ) :
    quadForm ((c : ℂ) • L) x = c * quadForm L x := by
  simp [quadForm, smul_mulVec, dotProduct_smul, Complex.mul_re]

/-- For a scalar multiple of the identity matrix `(c : ℂ) • 1`, the quadratic form equals
`c * (star x ⬝ᵥ x).re`. -/
theorem quadForm_smul_one {n : Type*} [Fintype n] [DecidableEq n] (c : ℝ) (x : n → ℂ) :
    quadForm ((c : ℂ) • (1 : Matrix n n ℂ)) x = c * (star x ⬝ᵥ x).re := by
  rw [quadForm_smul_real, quadForm_one]

/-- For a Hermitian matrix `L`, the complex quadratic form `star x ⬝ᵥ (L *ᵥ x)` is purely real and
equals `(quadForm L x : ℂ)`. -/
theorem coe_quadForm_eq_of_isHermitian {n : Type*} [Fintype n] {L : Matrix n n ℂ}
    (hL : L.IsHermitian) (x : n → ℂ) :
    (quadForm L x : ℂ) = star x ⬝ᵥ (L *ᵥ x) := by
  apply Complex.ext
  · rfl
  · exact (hL.im_star_dotProduct_mulVec_self x).symm

/-- For a Hermitian matrix `L`, the real part of the sesquilinear pairing `star x₀ ⬝ᵥ (L *ᵥ x)` is
symmetric in `x` and `x₀`. -/
private theorem re_star_dotProduct_mulVec_comm_of_isHermitian {n : Type*} [Fintype n]
    {L : Matrix n n ℂ} (hL : L.IsHermitian) (x x₀ : n → ℂ) :
    (star x₀ ⬝ᵥ (L *ᵥ x)).re = (star x ⬝ᵥ (L *ᵥ x₀)).re := by
  rw [← hL.star_dotProduct_mulVec_comm x x₀, Complex.star_def, Complex.conj_re]

/-- Second-order expansion of `quadForm L (x - x₀)` for a Hermitian matrix `L`. -/
theorem quadForm_sub_vec_of_isHermitian {n : Type*} [Fintype n] {L : Matrix n n ℂ}
    (hL : L.IsHermitian) (x x₀ : n → ℂ) :
    quadForm L (x - x₀) = quadForm L x - 2 * (star x ⬝ᵥ (L *ᵥ x₀)).re + quadForm L x₀ := by
  have hcomm := re_star_dotProduct_mulVec_comm_of_isHermitian hL x x₀
  simp only [quadForm, mulVec_sub, star_sub, dotProduct_sub, sub_dotProduct, Complex.sub_re]
  linarith

/-- The quadratic form of a positive semidefinite complex matrix is nonnegative everywhere. -/
theorem quadForm_nonneg_of_posSemidef {n : Type*} [Fintype n] {M : Matrix n n ℂ}
    (hM : M.PosSemidef) (x : n → ℂ) : 0 ≤ quadForm M x :=
  hM.re_dotProduct_nonneg x

/-- If `M - L` is positive semidefinite, then `quadForm L x ≤ quadForm M x` for all `x`. -/
theorem quadForm_le_of_sub_posSemidef {n : Type*} [Fintype n] {L M : Matrix n n ℂ}
    (hML : (M - L).PosSemidef) (x : n → ℂ) : quadForm L x ≤ quadForm M x := by
  have h := quadForm_nonneg_of_posSemidef hML x
  rw [quadForm_sub] at h
  linarith

/-- The quadratic majorization surrogate
$u(\mathbf{x}, \mathbf{x}_0) = \mathrm{Re}(\mathbf{x}^H \mathbf{M} \mathbf{x}) +
2\,\mathrm{Re}(\mathbf{x}^H (\mathbf{L} - \mathbf{M}) \mathbf{x}_0) +
\mathrm{Re}(\mathbf{x}_0^H (\mathbf{M} - \mathbf{L}) \mathbf{x}_0)$
for the quadratic objective $\mathbf{x} \mapsto \mathrm{Re}(\mathbf{x}^H \mathbf{L} \mathbf{x})$. -/
def quadMajorizer {n : Type*} [Fintype n] (L M : Matrix n n ℂ) (x x₀ : n → ℂ) : ℝ :=
  (star x ⬝ᵥ (M *ᵥ x)).re + 2 * (star x ⬝ᵥ ((L - M) *ᵥ x₀)).re +
    (star x₀ ⬝ᵥ ((M - L) *ᵥ x₀)).re

/-- Definitional expansion of `quadMajorizer`. -/
theorem quadMajorizer_def {n : Type*} [Fintype n] (L M : Matrix n n ℂ) (x x₀ : n → ℂ) :
    quadMajorizer L M x x₀ =
      (star x ⬝ᵥ (M *ᵥ x)).re + 2 * (star x ⬝ᵥ ((L - M) *ᵥ x₀)).re +
        (star x₀ ⬝ᵥ ((M - L) *ᵥ x₀)).re :=
  rfl

/-- At `x = x₀`, the majorizer `quadMajorizer L M x₀ x₀` coincides with `quadForm L x₀`. -/
@[simp]
theorem quadMajorizer_self {n : Type*} [Fintype n] (L M : Matrix n n ℂ) (x₀ : n → ℂ) :
    quadMajorizer L M x₀ x₀ = quadForm L x₀ := by
  simp only [quadMajorizer, quadForm, sub_mulVec, dotProduct_sub, Complex.sub_re]
  ring

/-- For Hermitian matrices `L` and `M`, the surrogate gap `quadMajorizer L M x x₀ - quadForm L x`
equals the quadratic form `quadForm (M - L) (x - x₀)`. -/
theorem quadMajorizer_sub_quadForm {n : Type*} [Fintype n] {L M : Matrix n n ℂ}
    (hL : L.IsHermitian) (hM : M.IsHermitian) (x x₀ : n → ℂ) :
    quadMajorizer L M x x₀ - quadForm L x = quadForm (M - L) (x - x₀) := by
  have hML : (M - L).IsHermitian := hM.sub hL
  rw [quadForm_sub_vec_of_isHermitian hML x x₀]
  simp only [quadMajorizer, quadForm, sub_mulVec, dotProduct_sub, Complex.sub_re]
  ring

/-- For Hermitian matrices `L` and `M` with `(M - L).PosSemidef`, `quadForm L x` is bounded above by
`quadMajorizer L M x x₀` for all `x, x₀ : n → ℂ`. -/
theorem quadForm_le_quadMajorizer {n : Type*} [Fintype n] {L M : Matrix n n ℂ}
    (hL : L.IsHermitian) (hM : M.IsHermitian) (hML : (M - L).PosSemidef) (x x₀ : n → ℂ) :
    quadForm L x ≤ quadMajorizer L M x x₀ := by
  have h := quadForm_nonneg_of_posSemidef hML (x - x₀)
  rw [← quadMajorizer_sub_quadForm hL hM x x₀] at h
  linarith

/-- Quadratic Majorization Lemma: if `L` and `M` are Hermitian matrices such that `M - L` is
positive semidefinite, then `quadMajorizer L M` is a global majorizer of `quadForm L`. -/
theorem quadMajorizer_isGlobalMajorizer {n : Type*} [Fintype n] {L M : Matrix n n ℂ}
    (hL : L.IsHermitian) (hM : M.IsHermitian) (hML : (M - L).PosSemidef) :
    IsGlobalMajorizer (quadForm L) (quadMajorizer L M) := by
  intro x₀
  refine ⟨fun x _ ↦ quadForm_le_quadMajorizer hL hM hML x x₀, quadMajorizer_self L M x₀⟩

/-- On any constraint set `X`, `quadMajorizer L M` majorizes `quadForm L` at every anchor point
`x₀` whenever `L` and `M` are Hermitian and `M - L` is positive semidefinite. -/
theorem quadMajorizer_isMajorizerOn {n : Type*} [Fintype n] {L M : Matrix n n ℂ}
    (hL : L.IsHermitian) (hM : M.IsHermitian) (hML : (M - L).PosSemidef)
    (X : Set (n → ℂ)) (x₀ : n → ℂ) :
    IsMajorizerOn (quadForm L) (quadMajorizer L M) X x₀ :=
  (quadMajorizer_isGlobalMajorizer hL hM hML).isMajorizerOn X x₀

/-- The literal unscaled expression printed in line 478 of the manuscript, where the factor of `2`
before the real linear term $\mathrm{Re}(\mathbf{x}^H (\mathbf{L} - \mathbf{M}) \mathbf{x}_0)$ is
omitted. -/
def quadMajorizerUnscaled {n : Type*} [Fintype n] (L M : Matrix n n ℂ) (x x₀ : n → ℂ) : ℝ :=
  (star x ⬝ᵥ (M *ᵥ x)).re + (star x ⬝ᵥ ((L - M) *ᵥ x₀)).re +
    (star x₀ ⬝ᵥ ((M - L) *ᵥ x₀)).re

/-- At the anchor point `x = x₀`, the unscaled formula `quadMajorizerUnscaled L M x₀ x₀` evaluates
to `quadForm M x₀` rather than `quadForm L x₀` because the second and third terms cancel. -/
@[simp]
theorem quadMajorizerUnscaled_self {n : Type*} [Fintype n] (L M : Matrix n n ℂ) (x₀ : n → ℂ) :
    quadMajorizerUnscaled L M x₀ x₀ = quadForm M x₀ := by
  simp only [quadMajorizerUnscaled, quadForm, sub_mulVec, dotProduct_sub, Complex.sub_re]
  ring

/-- Counterexample showing that `quadMajorizerUnscaled` fails to majorize `quadForm L` on
`n = Fin 1` with `L = 0`, `M = 1`, and `x₀ = fun _ ↦ 1` even though `L` and `M` are Hermitian and
`M - L = 1` is positive semidefinite. -/
theorem quadMajorizerUnscaled_not_majorizer :
    ¬ IsMajorizerOn (quadForm (0 : Matrix (Fin 1) (Fin 1) ℂ))
      (quadMajorizerUnscaled (0 : Matrix (Fin 1) (Fin 1) ℂ) (1 : Matrix (Fin 1) (Fin 1) ℂ))
      Set.univ (fun _ ↦ 1) := by
  intro h
  have hself := h.2
  rw [quadMajorizerUnscaled_self, quadForm_one, quadForm_zero_matrix] at hself
  simp [dotProduct] at hself

/-- Complete counterexample witness for the unscaled formula on `Fin 1`: `L = 0` and `M = 1`
satisfy all hypotheses (`L.IsHermitian`, `M.IsHermitian`, and `(M - L).PosSemidef`), yet
`quadMajorizerUnscaled L M` is not a majorizer of `quadForm L` at `x₀ = fun _ ↦ 1`. -/
theorem quadMajorizerUnscaled_counterexample :
    let L : Matrix (Fin 1) (Fin 1) ℂ := 0
    let M : Matrix (Fin 1) (Fin 1) ℂ := 1
    let x₀ : Fin 1 → ℂ := fun _ ↦ 1
    L.IsHermitian ∧ M.IsHermitian ∧ (M - L).PosSemidef ∧
      ¬ IsMajorizerOn (quadForm L) (quadMajorizerUnscaled L M) Set.univ x₀ := by
  refine ⟨isHermitian_zero, isHermitian_one, ?_, quadMajorizerUnscaled_not_majorizer⟩
  simpa using (PosSemidef.one : (1 : Matrix (Fin 1) (Fin 1) ℂ).PosSemidef)

/-! ### Section IV-B: Flattened User Indices, Weight Matrix, and Block Selection Matrices -/

/-- The combined cell-user index type `Fin J × Fin K` of cardinality $N = J K$, identifying user
$k \in \{0, \ldots, K - 1\}$ in cell $j \in \{0, \ldots, J - 1\}$ with the pair $(j, k)$. -/
abbrev UserIdx (J K : ℕ) : Type := Fin J × Fin K

/-- The $N \times N$ expanded weight matrix $\mathbf{W}$ with entries $w_{(j_1, k_1), (j_2, k_2)} =
\beta_{j_1, j_2}$ lifted from the $J \times J$ cell interference matrix $\mathbf{B}$. -/
def weightMatrix {J : ℕ} (B : Matrix (Fin J) (Fin J) ℝ) (K : ℕ) :
    Matrix (UserIdx J K) (UserIdx J K) ℝ :=
  Matrix.of fun p q ↦ B p.1 q.1

/-- Entrywise evaluation of `weightMatrix`. -/
@[simp, grind =]
theorem weightMatrix_apply {J K : ℕ} (B : Matrix (Fin J) (Fin J) ℝ) (p q : UserIdx J K) :
    weightMatrix B K p q = B p.1 q.1 :=
  rfl

/-- If the cell interference matrix `B` is symmetric, then `weightMatrix B K` is symmetric. -/
theorem weightMatrix_isSymm {J K : ℕ} {B : Matrix (Fin J) (Fin J) ℝ} (hB : B.IsSymm) :
    (weightMatrix B K).IsSymm := by
  ext p q
  simp [weightMatrix, hB.apply]

/-- The expanded weight matrix $\mathbf{W}$ equals the Kronecker product
$\mathbf{B} \otimes \mathbf{1}_K$ with the $K \times K$ all-ones matrix $\mathbf{1}_K$. -/
theorem weightMatrix_eq_kronecker_ones {J K : ℕ} (B : Matrix (Fin J) (Fin J) ℝ) :
    weightMatrix B K =
      Matrix.kroneckerMap (· * ·) B (Matrix.of fun (_ _ : Fin K) ↦ (1 : ℝ)) := by
  ext p q
  simp [weightMatrix]

/-- The $\tau \times \tau N$ block selection matrix $\mathbf{T}_n$ that extracts the $n$-th user's
length-$\tau$ sequence $\mathbf{x}_n = \mathbf{T}_n \mathbf{x}$ from the stacked sequence vector
$\mathbf{x} \in \mathbb{C}^{\tau N}$. -/
def blockSelectMatrix {J K τ : ℕ} (n : UserIdx J K) :
    Matrix (Fin τ) (UserIdx J K × Fin τ) ℂ :=
  Matrix.of fun t p ↦ if p.1 = n ∧ t = p.2 then 1 else 0

/-- Entrywise evaluation of `blockSelectMatrix`. -/
@[simp, grind =]
theorem blockSelectMatrix_apply {J K τ : ℕ} (n : UserIdx J K) (t : Fin τ)
    (p : UserIdx J K × Fin τ) :
    blockSelectMatrix n t p = if p.1 = n ∧ t = p.2 then 1 else 0 :=
  rfl

/-- Multiplying the stacked vector `x : UserIdx J K × Fin τ → ℂ` by `blockSelectMatrix n` extracts
the `n`-th user's pilot sequence `fun t ↦ x (n, t)`. -/
@[simp]
theorem blockSelectMatrix_mulVec {J K τ : ℕ} (n : UserIdx J K)
    (x : UserIdx J K × Fin τ → ℂ) :
    blockSelectMatrix n *ᵥ x = fun t ↦ x (n, t) := by
  ext t
  simp only [mulVec, dotProduct, blockSelectMatrix_apply]
  rw [Finset.sum_eq_single (n, t)]
  · simp
  · rintro ⟨m, s⟩ _ hne
    by_cases hmn : m = n
    · subst hmn; simp [show t ≠ s from fun h ↦ hne (by rw [h])]
    · simp [hmn]
  · intro hnt; exact (hnt (Finset.mem_univ (n, t))).elim

/-- The rows of `blockSelectMatrix` form mutually orthogonal partial isometries:
$\mathbf{T}_m \mathbf{T}_n^H = \delta_{m,n} \mathbf{I}_\tau$. -/
theorem blockSelectMatrix_mul_conjTranspose {J K τ : ℕ} (m n : UserIdx J K) :
    blockSelectMatrix (τ := τ) m * (blockSelectMatrix (τ := τ) n)ᴴ =
      if m = n then 1 else 0 := by
  ext t s
  simp only [Matrix.mul_apply, conjTranspose_apply, blockSelectMatrix_apply,
    apply_ite star, star_one, star_zero]
  rw [Finset.sum_eq_single (m, t)]
  · by_cases hmn : m = n <;> by_cases hts : t = s <;>
      simp [hmn, hts, Eq.comm, Matrix.one_apply]
  · rintro ⟨k, r⟩ _ hne
    by_cases hkm : k = m
    · subst hkm; simp [show t ≠ r from fun h ↦ hne (by rw [h])]
    · simp [hkm]
  · intro hmt; exact (hmt (Finset.mem_univ (m, t))).elim

/-- The $\tau N \times \tau N$ cross-block matrix
$\mathbf{U}_{ij} = \mathbf{T}_i^H \mathbf{T}_j$. -/
def crossBlockMatrix {J K τ : ℕ} (i j : UserIdx J K) :
    Matrix (UserIdx J K × Fin τ) (UserIdx J K × Fin τ) ℂ :=
  (blockSelectMatrix i)ᴴ * blockSelectMatrix j

/-- Explicit entrywise formula for $\mathbf{U}_{ij} = \mathbf{T}_i^H \mathbf{T}_j$: its $(p, q)$
entry is $1$ if $p.1 = i$, $q.1 = j$, and $p.2 = q.2$, and $0$ otherwise. -/
theorem crossBlockMatrix_apply {J K τ : ℕ} (i j : UserIdx J K)
    (p q : UserIdx J K × Fin τ) :
    crossBlockMatrix i j p q = if p.1 = i ∧ q.1 = j ∧ p.2 = q.2 then 1 else 0 := by
  simp only [crossBlockMatrix, Matrix.mul_apply, conjTranspose_apply, blockSelectMatrix_apply,
    apply_ite star, star_one, star_zero]
  rw [Finset.sum_eq_single p.2]
  · by_cases hp : p.1 = i <;> by_cases hq : q.1 = j <;> by_cases hpq : p.2 = q.2 <;>
      simp [hp, hq, hpq]
  · intro t _ htp; simp [htp]
  · intro hp; exact (hp (Finset.mem_univ p.2)).elim

/-- Conjugate transposition swaps the user indices of $\mathbf{U}_{ij}$:
$\mathbf{U}_{ij}^H = \mathbf{U}_{ji}$. -/
@[simp]
theorem crossBlockMatrix_conjTranspose {J K τ : ℕ} (i j : UserIdx J K) :
    (crossBlockMatrix (τ := τ) i j)ᴴ = crossBlockMatrix j i := by
  simp [crossBlockMatrix, conjTranspose_mul]

/-- Each diagonal block matrix $\mathbf{U}_{ii} = \mathbf{T}_i^H \mathbf{T}_i$ is Hermitian. -/
theorem crossBlockMatrix_self_isHermitian {J K τ : ℕ} (i : UserIdx J K) :
    (crossBlockMatrix (τ := τ) i i).IsHermitian :=
  crossBlockMatrix_conjTranspose i i

/-- Kronecker product factorization $\mathbf{U}_{ij} = \mathbf{E}_{ij} \otimes \mathbf{I}_\tau$,
where $\mathbf{E}_{ij}$ is the single-entry matrix `Matrix.single i j 1`. -/
theorem crossBlockMatrix_eq_single_kronecker_one {J K τ : ℕ} (i j : UserIdx J K) :
    crossBlockMatrix (τ := τ) i j =
      Matrix.kroneckerMap (· * ·) (Matrix.single i j (1 : ℂ)) (1 : Matrix (Fin τ) (Fin τ) ℂ) := by
  ext p q
  rw [crossBlockMatrix_apply, kroneckerMap_apply, Matrix.single, Matrix.one_apply, of_apply]
  split_ifs <;> simp_all

/-- Action of `crossBlockMatrix i j` on a stacked sequence vector `x`: the `(m, t)` component is
`x (j, t)` when `m = i` and `0` otherwise. -/
theorem crossBlockMatrix_mulVec {J K τ : ℕ} (i j : UserIdx J K)
    (x : UserIdx J K × Fin τ → ℂ) (p : UserIdx J K × Fin τ) :
    (crossBlockMatrix i j *ᵥ x) p = if p.1 = i then x (j, p.2) else 0 := by
  rw [crossBlockMatrix, ← mulVec_mulVec, blockSelectMatrix_mulVec]
  simp only [mulVec, dotProduct, conjTranspose_apply, blockSelectMatrix_apply,
    apply_ite star, star_one, star_zero]
  rw [Finset.sum_eq_single p.2]
  · by_cases hp : p.1 = i <;> simp [hp]
  · intro t _ htp; simp [htp]
  · intro hp; exact (hp (Finset.mem_univ p.2)).elim

/-- The bilinear form $\mathbf{x}^H \mathbf{U}_{ij} \mathbf{x} = \mathbf{x}^H \mathbf{T}_i^H
\mathbf{T}_j \mathbf{x}$ equals the cross-correlation inner product $\mathbf{x}_i^H \mathbf{x}_j =
\sum_{t=0}^{\tau-1} x_{i,t}^* x_{j,t}$. -/
theorem star_dotProduct_crossBlockMatrix_mulVec {J K τ : ℕ} (i j : UserIdx J K)
    (x : UserIdx J K × Fin τ → ℂ) :
    star x ⬝ᵥ (crossBlockMatrix i j *ᵥ x) = ∑ t : Fin τ, star (x (i, t)) * x (j, t) := by
  rw [crossBlockMatrix, ← mulVec_mulVec, dotProduct_mulVec, vecMul_conjTranspose, star_star,
    blockSelectMatrix_mulVec, blockSelectMatrix_mulVec, dotProduct]
  rfl

/-- Multiplication rule for the cross-block matrices:
$\mathbf{U}_{ij} \mathbf{U}_{i'j'} = \delta_{j, i'} \mathbf{U}_{ij'}$. -/
theorem crossBlockMatrix_mul {J K τ : ℕ} (i j i' j' : UserIdx J K) :
    crossBlockMatrix (τ := τ) i j * crossBlockMatrix (τ := τ) i' j' =
      if j = i' then crossBlockMatrix (τ := τ) i j' else 0 := by
  calc
    crossBlockMatrix (τ := τ) i j * crossBlockMatrix (τ := τ) i' j'
      = (blockSelectMatrix i)ᴴ *
          (blockSelectMatrix (τ := τ) j * (blockSelectMatrix (τ := τ) i')ᴴ) *
          blockSelectMatrix j' := by
        simp [crossBlockMatrix, Matrix.mul_assoc]
    _ = if j = i' then crossBlockMatrix (τ := τ) i j' else 0 := by
        rw [blockSelectMatrix_mul_conjTranspose]
        split_ifs <;> simp [crossBlockMatrix]

/-- Trace of the cross-block matrix $\mathbf{U}_{ij}$: $\mathrm{Tr}(\mathbf{U}_{ij}) =
\delta_{i,j} \tau$. -/
theorem crossBlockMatrix_trace {J K τ : ℕ} (i j : UserIdx J K) :
    (crossBlockMatrix (τ := τ) i j).trace = if i = j then (τ : ℂ) else 0 := by
  rw [crossBlockMatrix_eq_single_kronecker_one]
  change trace (Matrix.single i j (1 : ℂ) ⊗ₖ (1 : Matrix (Fin τ) (Fin τ) ℂ)) = _
  rw [trace_kronecker, trace_one, Fintype.card_fin]
  simp only [Matrix.trace, Matrix.diag, Matrix.single, of_apply]
  by_cases hij : i = j
  · subst hij
    rw [ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim), Finset.sum_eq_single i]
    · simp
    · intro k _ hki; simp [Ne.symm hki]
    · intro hi; exact (hi (Finset.mem_univ i)).elim
  · rw [ite_eq_right_iff.mpr (fun h ↦ (hij h).elim), Finset.sum_eq_zero, zero_mul]
    intro k _
    by_cases hik : i = k
    · subst hik; simp [Ne.symm hij]
    · simp [hik]

/-- Orthogonality of the vectorized cross-block matrices $\mathrm{vec}(\mathbf{U}_{ij})$:
$\mathrm{vec}(\mathbf{U}_{ij})^H \mathrm{vec}(\mathbf{U}_{i'j'}) = \tau$ if $(i, j) = (i', j')$
and $0$ otherwise. -/
theorem star_vec_crossBlockMatrix_dotProduct_vec {J K τ : ℕ} (i j i' j' : UserIdx J K) :
    star (Matrix.vec (crossBlockMatrix (τ := τ) i j)) ⬝ᵥ
        Matrix.vec (crossBlockMatrix (τ := τ) i' j') =
      if i = i' ∧ j = j' then (τ : ℂ) else 0 := by
  rw [Matrix.star_vec_dotProduct_vec, crossBlockMatrix_conjTranspose, crossBlockMatrix_mul]
  by_cases hii' : i = i'
  · subst hii'
    by_cases hjj' : j = j'
    · subst hjj'
      simp [crossBlockMatrix_trace]
    · simp [hjj', crossBlockMatrix_trace]
  · simp [hii']

/-- When $0 < \tau$, every vectorized cross-block matrix $\mathrm{vec}(\mathbf{U}_{ij})$ is
nonzero. -/
theorem vec_crossBlockMatrix_ne_zero {J K τ : ℕ} (hτ : 0 < τ) (i j : UserIdx J K) :
    Matrix.vec (crossBlockMatrix (τ := τ) i j) ≠ 0 := by
  intro hzero
  have hdot := star_vec_crossBlockMatrix_dotProduct_vec (τ := τ) i j i j
  have hdot0 : (0 : ℂ) = (τ : ℂ) := by simpa [hzero] using hdot
  have hdot' : 0 = τ := by exact_mod_cast hdot0
  exact hτ.ne hdot'

/-! ### Section IV-B and Section IV-C: The Matrix $\mathbf{\Lambda}_1$ and Theorem 3 -/

/-- The $\tau^2 N^2 \times \tau^2 N^2$ Hermitian matrix
$\mathbf{\Lambda}_1 = \sum_{i=1}^N \sum_{j=1}^N w_{i,j}\,\mathrm{vec}(\mathbf{U}_{ij})
\mathrm{vec}(\mathbf{U}_{ij})^H$ from Eq. (37). -/
def lambda1Matrix {J : ℕ} (B : Matrix (Fin J) (Fin J) ℝ) (K τ : ℕ) :
    Matrix ((UserIdx J K × Fin τ) × (UserIdx J K × Fin τ))
      ((UserIdx J K × Fin τ) × (UserIdx J K × Fin τ)) ℂ :=
  ∑ i : UserIdx J K, ∑ j : UserIdx J K,
    (weightMatrix B K i j : ℂ) •
      Matrix.vecMulVec (Matrix.vec (crossBlockMatrix (τ := τ) i j))
        (star (Matrix.vec (crossBlockMatrix (τ := τ) i j)))

/-- Matrix-vector product of a rank-one outer product `Matrix.vecMulVec u v` with a vector `w`. -/
private theorem vecMulVec_mulVec {ι : Type*} [Fintype ι] (u v w : ι → ℂ) :
    Matrix.vecMulVec u v *ᵥ w = (v ⬝ᵥ w) • u := by
  ext p
  simp only [mulVec, dotProduct, vecMulVec_apply, Pi.smul_apply, smul_eq_mul]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  ring

/-- Left multiplication of a rank-one outer product `Matrix.vecMulVec u v` by a matrix `A`. -/
private theorem mul_vecMulVec {ι : Type*} [Fintype ι] (A : Matrix ι ι ℂ) (u v : ι → ℂ) :
    A * Matrix.vecMulVec u v = Matrix.vecMulVec (A *ᵥ u) v := by
  ext p q
  simp only [Matrix.mul_apply, vecMulVec_apply, mulVec, dotProduct]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  ring

/-- For any vector `u`, the rank-one Hermitian outer product `Matrix.vecMulVec u (star u)` has
quadratic form equal to `Complex.normSq (star u ⬝ᵥ v)`. -/
theorem quadForm_vecMulVec_self_star {ι : Type*} [Fintype ι] (u v : ι → ℂ) :
    quadForm (Matrix.vecMulVec u (star u)) v = Complex.normSq (star u ⬝ᵥ v) := by
  have hcomm : star v ⬝ᵥ u = star (star u ⬝ᵥ v) := by
    rw [star_dotProduct]
  rw [quadForm, vecMulVec_mulVec, dotProduct_smul, smul_eq_mul, hcomm, Complex.star_def,
    Complex.mul_conj, Complex.ofReal_re]

/-- The matrix $\mathbf{\Lambda}_1$ is Hermitian for every real cell matrix $\mathbf{B}$. -/
theorem lambda1Matrix_isHermitian {J : ℕ} (B : Matrix (Fin J) (Fin J) ℝ) (K τ : ℕ) :
    (lambda1Matrix B K τ).IsHermitian := by
  unfold lambda1Matrix
  refine isSelfAdjoint_sum Finset.univ fun i _ ↦ isSelfAdjoint_sum Finset.univ fun j _ ↦ ?_
  exact (posSemidef_vecMulVec_self_star
    (Matrix.vec (crossBlockMatrix (τ := τ) i j))).isHermitian.smul (Complex.conj_ofReal _)

/-- Quadratic form expansion of $\mathbf{\Lambda}_1$:
$\mathrm{Re}(v^H \mathbf{\Lambda}_1 v) =
\sum_{i,j} w_{i,j} |\mathrm{vec}(\mathbf{U}_{ij})^H v|^2$. -/
theorem lambda1Matrix_quadForm_eq {J : ℕ} (B : Matrix (Fin J) (Fin J) ℝ) (K τ : ℕ)
    (v : (UserIdx J K × Fin τ) × (UserIdx J K × Fin τ) → ℂ) :
    quadForm (lambda1Matrix B K τ) v =
      ∑ i : UserIdx J K, ∑ j : UserIdx J K,
        weightMatrix B K i j *
          Complex.normSq (star (Matrix.vec (crossBlockMatrix (τ := τ) i j)) ⬝ᵥ v) := by
  simp only [quadForm, lambda1Matrix, sum_mulVec, smul_mulVec, dotProduct_sum, dotProduct_smul,
    Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [smul_eq_mul, Complex.re_ofReal_mul, ← quadForm_apply, quadForm_vecMulVec_self_star]

/-- If the cell interference matrix `B` has nonnegative entries, then $\mathbf{\Lambda}_1$ is
positive semidefinite. -/
theorem lambda1Matrix_posSemidef {J : ℕ} {B : Matrix (Fin J) (Fin J) ℝ} (K τ : ℕ)
    (hB : ∀ m n : Fin J, 0 ≤ B m n) :
    (lambda1Matrix B K τ).PosSemidef := by
  unfold lambda1Matrix
  refine posSemidef_sum Finset.univ fun i _ ↦ posSemidef_sum Finset.univ fun j _ ↦ ?_
  have hw : (0 : ℂ) ≤ (weightMatrix B K i j : ℂ) := by
     exact_mod_cast hB i.1 j.1
  exact (posSemidef_vecMulVec_self_star _).smul hw

/-- Eigenvector equation for each individual rank-one summand
$\mathrm{vec}(\mathbf{U}_{i'j'}) \mathrm{vec}(\mathbf{U}_{i'j'})^H$ acting on
$\mathrm{vec}(\mathbf{U}_{ij})$. -/
theorem vecMulVec_vec_crossBlockMatrix_mulVec {J K τ : ℕ} (i' j' i j : UserIdx J K) :
    Matrix.vecMulVec (Matrix.vec (crossBlockMatrix (τ := τ) i' j'))
        (star (Matrix.vec (crossBlockMatrix (τ := τ) i' j'))) *ᵥ
      Matrix.vec (crossBlockMatrix (τ := τ) i j) =
      if i' = i ∧ j' = j then (τ : ℂ) • Matrix.vec (crossBlockMatrix (τ := τ) i j) else 0 := by
  rw [vecMulVec_mulVec, star_vec_crossBlockMatrix_dotProduct_vec]
  split_ifs with h
  · rcases h with ⟨rfl, rfl⟩
    rfl
  · exact zero_smul ℂ _

/-- Every vectorized cross-block matrix $\mathrm{vec}(\mathbf{U}_{ij})$ is an eigenvector of
$\mathbf{\Lambda}_1$ with eigenvalue $\tau w_{i,j}$:
$\mathbf{\Lambda}_1 \mathrm{vec}(\mathbf{U}_{ij}) =
(\tau w_{i,j}) \mathrm{vec}(\mathbf{U}_{ij})$. -/
theorem lambda1Matrix_mulVec_vec_crossBlockMatrix {J : ℕ} (B : Matrix (Fin J) (Fin J) ℝ)
    (K τ : ℕ) (i j : UserIdx J K) :
    lambda1Matrix B K τ *ᵥ Matrix.vec (crossBlockMatrix (τ := τ) i j) =
      ((τ : ℂ) * (weightMatrix B K i j : ℂ)) • Matrix.vec (crossBlockMatrix (τ := τ) i j) := by
  simp only [lambda1Matrix, sum_mulVec, smul_mulVec, vecMulVec_vec_crossBlockMatrix_mulVec]
  rw [Finset.sum_eq_single i]
  · rw [Finset.sum_eq_single j]
    · simp [smul_smul, mul_comm]
    · intro j' _ hjj'; simp [hjj']
    · intro hj; exact (hj (Finset.mem_univ j)).elim
  · intro i' _ hii'; exact Finset.sum_eq_zero fun j' _ ↦ by simp [hii']
  · intro hi; exact (hi (Finset.mem_univ i)).elim

/-- Auxiliary unweighted sum $Q = \sum_{i,j} \mathrm{vec}(\mathbf{U}_{ij})
\mathrm{vec}(\mathbf{U}_{ij})^H$ corresponding to the all-ones cell matrix. -/
private def unweightedLambda1 (J K τ : ℕ) :
    Matrix ((UserIdx J K × Fin τ) × (UserIdx J K × Fin τ))
      ((UserIdx J K × Fin τ) × (UserIdx J K × Fin τ)) ℂ :=
  lambda1Matrix (Matrix.of fun (_ _ : Fin J) ↦ (1 : ℝ)) K τ

/-- The unweighted matrix $Q$ satisfies the scaled idempotent identity $Q^2 = \tau Q$. -/
private theorem unweightedLambda1_mul_self (J K τ : ℕ) :
    unweightedLambda1 J K τ * unweightedLambda1 J K τ =
      (τ : ℂ) • unweightedLambda1 J K τ := by
  calc
    unweightedLambda1 J K τ * unweightedLambda1 J K τ
      = ∑ i : UserIdx J K, ∑ j : UserIdx J K, unweightedLambda1 J K τ *
          Matrix.vecMulVec (Matrix.vec (crossBlockMatrix (τ := τ) i j))
            (star (Matrix.vec (crossBlockMatrix (τ := τ) i j))) := by
        simp [unweightedLambda1, lambda1Matrix, Matrix.mul_sum]
    _ = ∑ i : UserIdx J K, ∑ j : UserIdx J K, (τ : ℂ) •
          Matrix.vecMulVec (Matrix.vec (crossBlockMatrix (τ := τ) i j))
            (star (Matrix.vec (crossBlockMatrix (τ := τ) i j))) := by
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        rw [mul_vecMulVec, unweightedLambda1, lambda1Matrix_mulVec_vec_crossBlockMatrix]
        ext p q; simp [weightMatrix]
    _ = (τ : ℂ) • unweightedLambda1 J K τ := by
        simp [unweightedLambda1, lambda1Matrix, Finset.smul_sum]

/-- For the unweighted matrix $Q$, the difference $\tau \mathbf{I} - Q$ is positive semidefinite. -/
private theorem tau_smul_one_sub_unweightedLambda1_posSemidef (J K τ : ℕ) :
    ((τ : ℂ) •
        (1 : Matrix ((UserIdx J K × Fin τ) × (UserIdx J K × Fin τ))
          ((UserIdx J K × Fin τ) × (UserIdx J K × Fin τ)) ℂ) -
      unweightedLambda1 J K τ).PosSemidef := by
  set Q := unweightedLambda1 J K τ
  set R := (τ : ℂ) • (1 : Matrix ((UserIdx J K × Fin τ) × (UserIdx J K × Fin τ))
      ((UserIdx J K × Fin τ) × (UserIdx J K × Fin τ)) ℂ) - Q
  have hR_herm : R.IsHermitian :=
    (isHermitian_one.smul (Complex.conj_natCast τ)).sub (lambda1Matrix_isHermitian _ K τ)
  by_cases hτ : τ = 0
  · subst hτ
    have hR0 : R = 0 := by ext p q; exact Fin.elim0 p.1.2
    exact hR0 ▸ PosSemidef.zero
  · have hQQ : Q * Q = (τ : ℂ) • Q := unweightedLambda1_mul_self J K τ
    have hRR : Rᴴ * R = (τ : ℂ) • R := by
      rw [hR_herm.eq, mul_sub, mul_smul_comm, mul_one, sub_mul, smul_mul_assoc, one_mul, hQQ,
        sub_self, sub_zero]
    have hτ_pos : (0 : ℝ) < (τ : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hτ)
    have hinv_nn : (0 : ℂ) ≤ (((τ : ℝ)⁻¹ : ℝ) : ℂ) := by exact_mod_cast inv_nonneg.mpr hτ_pos.le
    have hmul : (((τ : ℝ)⁻¹ : ℝ) : ℂ) * (τ : ℂ) = 1 := by exact_mod_cast inv_mul_cancel₀ hτ_pos.ne'
    have hR_eq : (((τ : ℝ)⁻¹ : ℝ) : ℂ) • ((τ : ℂ) • R) = R := by rw [smul_smul, hmul, one_smul]
    exact hR_eq ▸ (hRR ▸ posSemidef_conjTranspose_mul_self R).smul hinv_nn

/-- Whenever all interference weights satisfy $B_{m,n} \le 1$, the matrix
$\tau \mathbf{I} - \mathbf{\Lambda}_1$ is positive semidefinite (i.e.,
$\tau \mathbf{I} \succeq \mathbf{\Lambda}_1$). -/
theorem tau_smul_one_sub_lambda1Matrix_posSemidef {J : ℕ} {B : Matrix (Fin J) (Fin J) ℝ}
    (K τ : ℕ) (hB : ∀ m n : Fin J, B m n ≤ 1) :
    ((τ : ℂ) •
        (1 : Matrix ((UserIdx J K × Fin τ) × (UserIdx J K × Fin τ))
          ((UserIdx J K × Fin τ) × (UserIdx J K × Fin τ)) ℂ) -
      lambda1Matrix B K τ).PosSemidef := by
  have hsum : unweightedLambda1 J K τ = lambda1Matrix B K τ +
      ∑ i : UserIdx J K, ∑ j : UserIdx J K, ((1 - weightMatrix B K i j : ℝ) : ℂ) •
        Matrix.vecMulVec (Matrix.vec (crossBlockMatrix (τ := τ) i j))
          (star (Matrix.vec (crossBlockMatrix (τ := τ) i j))) := by
    unfold unweightedLambda1 lambda1Matrix
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [← add_smul]; simp [weightMatrix]
  have hdecomp : (τ : ℂ) • (1 : Matrix ((UserIdx J K × Fin τ) × (UserIdx J K × Fin τ))
      ((UserIdx J K × Fin τ) × (UserIdx J K × Fin τ)) ℂ) - lambda1Matrix B K τ =
      ((τ : ℂ) • 1 - unweightedLambda1 J K τ) +
        ∑ i : UserIdx J K, ∑ j : UserIdx J K, ((1 - weightMatrix B K i j : ℝ) : ℂ) •
          Matrix.vecMulVec (Matrix.vec (crossBlockMatrix (τ := τ) i j))
            (star (Matrix.vec (crossBlockMatrix (τ := τ) i j))) := by
    rw [hsum, sub_add_eq_sub_sub, sub_add_cancel]
  rw [hdecomp]
  refine (tau_smul_one_sub_unweightedLambda1_posSemidef J K τ).add
    (posSemidef_sum Finset.univ fun i _ ↦ posSemidef_sum Finset.univ fun j _ ↦
      (posSemidef_vecMulVec_self_star _).smul ?_)
  exact_mod_cast sub_nonneg.mpr (hB i.1 j.1)

/-- Whenever all weights satisfy $B_{m,n} \le 1$, the quadratic form of $\mathbf{\Lambda}_1$ is
bounded above by $\tau \|v\|_2^2$ for every vector $v$:
$\mathrm{Re}(v^H \mathbf{\Lambda}_1 v) \le \tau\,\mathrm{Re}(v^H v)$. -/
theorem lambda1Matrix_quadForm_le_tau {J : ℕ} {B : Matrix (Fin J) (Fin J) ℝ}
    (K τ : ℕ) (hB : ∀ m n : Fin J, B m n ≤ 1)
    (v : (UserIdx J K × Fin τ) × (UserIdx J K × Fin τ) → ℂ) :
    quadForm (lambda1Matrix B K τ) v ≤ (τ : ℝ) * (star v ⬝ᵥ v).re := by
  have hle := quadForm_le_of_sub_posSemidef
    (tau_smul_one_sub_lambda1Matrix_posSemidef K τ hB) v
  have hcast : ((τ : ℂ) • (1 : Matrix ((UserIdx J K × Fin τ) × (UserIdx J K × Fin τ))
      ((UserIdx J K × Fin τ) × (UserIdx J K × Fin τ)) ℂ)) = (((τ : ℝ) : ℂ) • 1) := by simp
  rwa [hcast, quadForm_smul_one] at hle

/-- Attainment of the maximum eigenvalue $\tau$ of $\mathbf{\Lambda}_1$: when $0 < \tau$ and
$B_{m,m} = 1$ for a cell $m : \mathrm{Fin}\,J$ and user $k : \mathrm{Fin}\,K$, the diagonal
cross-block vector $\mathrm{vec}(\mathbf{U}_{(m,k),(m,k)})$ is nonzero, satisfies the eigenvalue
equation $\mathbf{\Lambda}_1 \mathrm{vec}(\mathbf{U}_{(m,k),(m,k)}) =
\tau\,\mathrm{vec}(\mathbf{U}_{(m,k),(m,k)})$, and achieves the upper bound
$\mathrm{quadForm}(\mathbf{\Lambda}_1)(\mathrm{vec}(\mathbf{U}_{(m,k),(m,k)})) =
\tau \|\mathrm{vec}(\mathbf{U}_{(m,k),(m,k)})\|_2^2$. -/
theorem lambda1Matrix_achieves_tau {J K τ : ℕ} {B : Matrix (Fin J) (Fin J) ℝ}
    (hτ : 0 < τ) (m : Fin J) (k : Fin K) (hBmm : B m m = 1) :
    let i : UserIdx J K := (m, k)
    let v := Matrix.vec (crossBlockMatrix (τ := τ) i i)
    v ≠ 0 ∧
      lambda1Matrix B K τ *ᵥ v = (τ : ℂ) • v ∧
      quadForm (lambda1Matrix B K τ) v = (τ : ℝ) * (star v ⬝ᵥ v).re := by
  dsimp only
  set v := Matrix.vec (crossBlockMatrix (τ := τ) (m, k) (m, k))
  have heig : lambda1Matrix B K τ *ᵥ v = (τ : ℂ) • v := by
    rw [lambda1Matrix_mulVec_vec_crossBlockMatrix]; simp [v, weightMatrix, hBmm]
  have hquad : quadForm (lambda1Matrix B K τ) v = (τ : ℝ) * (star v ⬝ᵥ v).re := by
    rw [quadForm, heig, dotProduct_smul, smul_eq_mul, ← Complex.ofReal_natCast,
      Complex.re_ofReal_mul]
  exact ⟨vec_crossBlockMatrix_ne_zero hτ (m, k) (m, k), heig, hquad⟩

/-- Every unsorted eigenvalue of a Hermitian matrix is bounded above by
`hH.eigenvalues₀ ⟨0, _⟩`. -/
private theorem isHermitian_eigenvalues_le_eigenvalues₀_zero {m : Type*} [Fintype m] [DecidableEq m]
    [Nonempty m] {H : Matrix m m ℂ} (hH : H.IsHermitian) (i : m) :
    hH.eigenvalues i ≤ hH.eigenvalues₀ ⟨0, Fintype.card_pos⟩ := by
  have hmem : (hH.eigenvalues i : ℂ) ∈
      Multiset.map (RCLike.ofReal ∘ hH.eigenvalues₀) Finset.univ.val := by
    rw [← hH.roots_charpoly_eq_eigenvalues₀, hH.roots_charpoly_eq_eigenvalues]
    exact Multiset.mem_map.mpr ⟨i, Finset.mem_univ i, rfl⟩
  rcases Multiset.mem_map.mp hmem with ⟨k, _, hk⟩
  rw [← Complex.ofReal_injective hk]
  exact hH.eigenvalues₀_antitone (Fin.zero_le k)

/-- The largest sorted eigenvalue `hH.eigenvalues₀ ⟨0, _⟩` is achieved by some
`hH.eigenvalues i`. -/
private theorem isHermitian_exists_eigenvalues_eq_eigenvalues₀_zero {m : Type*} [Fintype m]
    [DecidableEq m] [Nonempty m] {H : Matrix m m ℂ} (hH : H.IsHermitian) :
    ∃ i : m, hH.eigenvalues i = hH.eigenvalues₀ ⟨0, Fintype.card_pos⟩ := by
  have hmem : (hH.eigenvalues₀ ⟨0, Fintype.card_pos⟩ : ℂ) ∈
      Multiset.map (RCLike.ofReal ∘ hH.eigenvalues) Finset.univ.val := by
    rw [← hH.roots_charpoly_eq_eigenvalues, hH.roots_charpoly_eq_eigenvalues₀]
    exact Multiset.mem_map.mpr ⟨⟨0, Fintype.card_pos⟩,
      Finset.mem_univ (⟨0, Fintype.card_pos⟩ : Fin (Fintype.card m)), rfl⟩
  rcases Multiset.mem_map.mp hmem with ⟨i, _, hi⟩
  exact ⟨i, Complex.ofReal_injective hi⟩

/-- Any nonzero eigenvector `H *ᵥ v = z • v` places `z` in `spectrum ℂ H`. -/
private theorem mem_spectrum_complex_of_mulVec_eq_smul {m : Type*} [Fintype m] [DecidableEq m]
    {H : Matrix m m ℂ} {z : ℂ} {v : m → ℂ} (hv : v ≠ 0) (heig : H *ᵥ v = z • v) :
    z ∈ spectrum ℂ H := by
  rw [spectrum.mem_iff]
  rintro hu
  rcases hu.exists_left_inv with ⟨U, hU⟩
  have hsub : (algebraMap ℂ (Matrix m m ℂ) z - H) *ᵥ v = 0 := by
    rw [sub_mulVec, Algebra.algebraMap_eq_smul_one, smul_mulVec, one_mulVec, heig, sub_self]
  exact hv (by rw [← one_mulVec v, ← hU, ← mulVec_mulVec, hsub, mulVec_zero])

/-- For a Hermitian complex matrix `H`, `r ∈ spectrum ℝ H` iff `(r : ℂ) ∈ spectrum ℂ H`. -/
private theorem mem_spectrum_real_iff_mem_spectrum_complex_of_isHermitian {m : Type*} [Fintype m]
    [DecidableEq m] {H : Matrix m m ℂ} (hH : H.IsHermitian) (r : ℝ) :
    r ∈ spectrum ℝ H ↔ (r : ℂ) ∈ spectrum ℂ H := by
  rw [hH.spectrum_real_eq_range_eigenvalues, hH.spectrum_eq_image_range]
  exact ⟨fun ⟨i, hi⟩ ↦ ⟨hH.eigenvalues i, ⟨i, rfl⟩, by simpa using congr_arg Complex.ofReal hi⟩,
    fun ⟨_, ⟨i, rfl⟩, hs⟩ ↦ ⟨i, Complex.ofReal_injective hs⟩⟩

/-- Every eigenvector basis vector of a Hermitian matrix is nonzero as a function `m → ℂ`. -/
private theorem isHermitian_eigenvectorBasis_ne_zero {m : Type*} [Fintype m] [DecidableEq m]
    {H : Matrix m m ℂ} (hH : H.IsHermitian) (i : m) : (⇑(hH.eigenvectorBasis i) : m → ℂ) ≠ 0 := by
  intro h0
  have h1 := hH.eigenvectorBasis.orthonormal.1 i
  have h0' : hH.eigenvectorBasis i = 0 := by ext k; exact congr_fun h0 k
  simp [h0'] at h1

/-- For any Hermitian matrix `H` on a nonempty finite index type,
`λ_max(H) • I - H` is positive semidefinite, where `λ_max(H) = hH.eigenvalues₀ ⟨0, _⟩`. -/
theorem isHermitian_eigenvalues₀_zero_smul_one_sub_posSemidef {m : Type*} [Fintype m]
    [DecidableEq m] [Nonempty m] {H : Matrix m m ℂ} (hH : H.IsHermitian) :
    ((hH.eigenvalues₀ ⟨0, Fintype.card_pos⟩ : ℂ) • (1 : Matrix m m ℂ) - H).PosSemidef := by
  set lam : ℝ := hH.eigenvalues₀ ⟨0, Fintype.card_pos⟩
  have hdiag : (diagonal (fun i : m ↦ ((lam - hH.eigenvalues i : ℝ) : ℂ))).PosSemidef :=
    PosSemidef.diagonal (Pi.le_def.mpr fun i ↦ show (0 : ℂ) ≤ _ from by
      exact_mod_cast sub_nonneg.mpr (isHermitian_eigenvalues_le_eigenvalues₀_zero hH i))
  have hd : diagonal (fun i : m ↦ ((lam - hH.eigenvalues i : ℝ) : ℂ)) =
      (lam : ℂ) • (1 : Matrix m m ℂ) - diagonal (RCLike.ofReal ∘ hH.eigenvalues) := by
    ext i j; by_cases hij : i = j <;> simp [hij]
  have hmap : Unitary.conjStarAlgAut ℂ (Matrix m m ℂ) hH.eigenvectorUnitary
      (diagonal (fun i : m ↦ ((lam - hH.eigenvalues i : ℝ) : ℂ))) =
      (lam : ℂ) • (1 : Matrix m m ℂ) - H := by
    rw [hd, map_sub, map_smul, map_one, ← hH.spectral_theorem]
  rw [← hmap, Unitary.conjStarAlgAut_apply]
  exact hdiag.mul_mul_conjTranspose_same _

/-- Exact maximum-eigenvalue criterion for a Hermitian matrix `H`: if `r • I - H` is positive
semidefinite and `H *ᵥ v = r • v` for a nonzero vector `v`, then
`hH.eigenvalues₀ ⟨0, Fintype.card_pos⟩ = r`. -/
theorem isHermitian_eigenvalues₀_zero_eq_of_posSemidef_of_eigenvector {m : Type*} [Fintype m]
    [DecidableEq m] [Nonempty m] {H : Matrix m m ℂ} (hH : H.IsHermitian) {r : ℝ}
    (hpsd : ((r : ℂ) • (1 : Matrix m m ℂ) - H).PosSemidef) {v : m → ℂ} (hv : v ≠ 0)
    (heig : H *ᵥ v = (r : ℂ) • v) :
    hH.eigenvalues₀ ⟨0, Fintype.card_pos⟩ = r := by
  have hle_max : r ≤ hH.eigenvalues₀ ⟨0, Fintype.card_pos⟩ := by
    have hr := (mem_spectrum_real_iff_mem_spectrum_complex_of_isHermitian hH r).mpr
      (mem_spectrum_complex_of_mulVec_eq_smul hv heig)
    rw [hH.spectrum_real_eq_range_eigenvalues] at hr
    rcases hr with ⟨i, rfl⟩
    exact isHermitian_eigenvalues_le_eigenvalues₀_zero hH i
  have hmax_le : hH.eigenvalues₀ ⟨0, Fintype.card_pos⟩ ≤ r := by
    rcases isHermitian_exists_eigenvalues_eq_eigenvalues₀_zero hH with ⟨i, hi⟩
    set u : m → ℂ := ⇑(hH.eigenvectorBasis i)
    have hu_nn : 0 ≤ (star u ⬝ᵥ (((r : ℂ) • (1 : Matrix m m ℂ) - H) *ᵥ u)).re :=
      hpsd.re_dotProduct_nonneg u
    have hmul : (((r : ℂ) • (1 : Matrix m m ℂ) - H) *ᵥ u) =
        ((r - hH.eigenvalues i : ℝ) : ℂ) • u := by
      have hu_eig : H *ᵥ u = (hH.eigenvalues i : ℂ) • u := by
        simpa [u, Complex.real_smul] using hH.mulVec_eigenvectorBasis i
      rw [sub_mulVec, smul_mulVec, one_mulVec, hu_eig, ← sub_smul, Complex.ofReal_sub]
    rw [hmul, dotProduct_smul, smul_eq_mul, Complex.re_ofReal_mul] at hu_nn
    have hsum : ∑ k : m, ‖u k‖ ^ 2 = 1 := by
      rw [← EuclideanSpace.norm_sq_eq (hH.eigenvectorBasis i),
        hH.eigenvectorBasis.orthonormal.1 i, one_pow]
    have hu_norm : (star u ⬝ᵥ u).re = 1 := by
      simpa [dotProduct, Complex.re_sum, Complex.star_def, Complex.conj_mul',
        ← Complex.ofReal_pow] using hsum
    rw [hu_norm, mul_one] at hu_nn
    linarith
  exact le_antisymm hmax_le hle_max

/-- Theorem 3 (exact maximum eigenvalue of $\mathbf{\Lambda}_1$): when $J, K, \tau > 0$,
$B_{m,n} \le 1$ for all $m, n$, and $B_{m,m} = 1$ for some $m$, the maximum eigenvalue of
$\mathbf{\Lambda}_1$ is $\tau$. -/
theorem lambda1Matrix_max_eigenvalue {J K τ : ℕ} (hJ : 0 < J) (hK : 0 < K) (hτ : 0 < τ)
    {B : Matrix (Fin J) (Fin J) ℝ} (hB_le : ∀ m n : Fin J, B m n ≤ 1)
    (hB_diag : ∃ m : Fin J, B m m = 1) :
    (lambda1Matrix_isHermitian B K τ).eigenvalues₀
        ⟨0, Fintype.card_pos_iff.mpr
          ⟨(((⟨0, hJ⟩, ⟨0, hK⟩), ⟨0, hτ⟩), ((⟨0, hJ⟩, ⟨0, hK⟩), ⟨0, hτ⟩))⟩⟩ =
      (τ : ℝ) := by
  have : Nonempty ((UserIdx J K × Fin τ) × (UserIdx J K × Fin τ)) :=
    ⟨(((⟨0, hJ⟩, ⟨0, hK⟩), ⟨0, hτ⟩), ((⟨0, hJ⟩, ⟨0, hK⟩), ⟨0, hτ⟩))⟩
  rcases hB_diag with ⟨m, hBmm⟩
  obtain ⟨hne, heig, _⟩ := lambda1Matrix_achieves_tau (K := K) hτ m ⟨0, hK⟩ hBmm
  exact isHermitian_eigenvalues₀_zero_eq_of_posSemidef_of_eigenvector
    (lambda1Matrix_isHermitian B K τ)
    (by simpa using tau_smul_one_sub_lambda1Matrix_posSemidef K τ hB_le) hne (by simpa using heig)

/-- Corollary of Theorem 3 specialized to $B_{0,0} = 1$. -/
theorem lambda1Matrix_max_eigenvalue_of_diag_zero {J K τ : ℕ} (hJ : 0 < J) (hK : 0 < K)
    (hτ : 0 < τ) {B : Matrix (Fin J) (Fin J) ℝ} (hB : ∀ m n : Fin J, B m n ≤ 1)
    (hB0 : B ⟨0, hJ⟩ ⟨0, hJ⟩ = 1) :
    (lambda1Matrix_isHermitian B K τ).eigenvalues₀
        ⟨0, Fintype.card_pos_iff.mpr
          ⟨(((⟨0, hJ⟩, ⟨0, hK⟩), ⟨0, hτ⟩), ((⟨0, hJ⟩, ⟨0, hK⟩), ⟨0, hτ⟩))⟩⟩ =
      (τ : ℝ) :=
  lambda1Matrix_max_eigenvalue hJ hK hτ hB ⟨⟨0, hJ⟩, hB0⟩

/-- Every scaled weight $\tau w_{i,j}$ belongs to the real spectrum of $\mathbf{\Lambda}_1$ when
$0 < \tau$. -/
theorem tau_mul_weightMatrix_mem_spectrum_lambda1Matrix {J K τ : ℕ} (hτ : 0 < τ)
    (B : Matrix (Fin J) (Fin J) ℝ) (i j : UserIdx J K) :
    (τ : ℝ) * weightMatrix B K i j ∈ spectrum ℝ (lambda1Matrix B K τ) := by
  rw [mem_spectrum_real_iff_mem_spectrum_complex_of_isHermitian (lambda1Matrix_isHermitian B K τ)]
  refine mem_spectrum_complex_of_mulVec_eq_smul (vec_crossBlockMatrix_ne_zero hτ i j) ?_
  simpa [Complex.ofReal_mul] using lambda1Matrix_mulVec_vec_crossBlockMatrix B K τ i j

/-- Every real eigenvalue of $\mathbf{\Lambda}_1$ is either $0$ or $\tau w_{i,j}$ for some user
pair $(i, j)$. -/
theorem lambda1Matrix_mem_spectrum_zero_or {J K τ : ℕ}
    (B : Matrix (Fin J) (Fin J) ℝ) {r : ℝ} (hr : r ∈ spectrum ℝ (lambda1Matrix B K τ)) :
    r = 0 ∨ ∃ i j : UserIdx J K, r = (τ : ℝ) * weightMatrix B K i j := by
  by_cases hr0 : r = 0
  · exact Or.inl hr0
  · right
    have hH := lambda1Matrix_isHermitian B K τ
    rw [hH.spectrum_real_eq_range_eigenvalues] at hr
    rcases hr with ⟨idx, hidx⟩
    set v := ⇑(hH.eigenvectorBasis idx)
    have heig : lambda1Matrix B K τ *ᵥ v = (r : ℂ) • v := by
      simpa [v, hidx, Complex.real_smul] using hH.mulVec_eigenvectorBasis idx
    have hex : ∃ i j : UserIdx J K,
        star (Matrix.vec (crossBlockMatrix (τ := τ) i j)) ⬝ᵥ v ≠ 0 := by
      by_contra hall; push Not at hall
      have h0 : lambda1Matrix B K τ *ᵥ v = 0 := by
        simp only [lambda1Matrix, sum_mulVec, smul_mulVec, vecMulVec_mulVec]
        exact Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ by simp [hall i j]
      exact smul_ne_zero (Complex.ofReal_ne_zero.mpr hr0)
        (isHermitian_eigenvectorBasis_ne_zero hH idx) (heig.symm.trans h0)
    rcases hex with ⟨i, j, hij⟩
    set u := Matrix.vec (crossBlockMatrix (τ := τ) i j)
    have hcomm : star u ⬝ᵥ (lambda1Matrix B K τ *ᵥ v) =
        star (lambda1Matrix B K τ *ᵥ u) ⬝ᵥ v := by
      conv_lhs => rw [← hH.eq]
      rw [dotProduct_mulVec, vecMul_conjTranspose, star_star]
    have hdot_rhs : star u ⬝ᵥ (lambda1Matrix B K τ *ᵥ v) =
        (((τ : ℝ) * weightMatrix B K i j : ℝ) : ℂ) * (star u ⬝ᵥ v) := by
      rw [hcomm]; dsimp only [u]; rw [lambda1Matrix_mulVec_vec_crossBlockMatrix]
      simp [star_smul, smul_dotProduct, smul_eq_mul]
    have hdot_lhs : star u ⬝ᵥ (lambda1Matrix B K τ *ᵥ v) = (r : ℂ) * (star u ⬝ᵥ v) := by
      rw [heig, dotProduct_smul, smul_eq_mul]
    exact ⟨i, j, Complex.ofReal_injective (mul_right_cancel₀ hij (hdot_lhs.symm.trans hdot_rhs))⟩

/-- Exact characterization of the nonzero real spectrum of $\mathbf{\Lambda}_1$: for $r \ne 0$
and $0 < \tau$, $r \in \mathrm{spec}_{\mathbb{R}}(\mathbf{\Lambda}_1)$ iff $r = \tau w_{i,j}$
for some $(i, j)$. -/
theorem lambda1Matrix_mem_spectrum_iff {J K τ : ℕ} (hτ : 0 < τ)
    (B : Matrix (Fin J) (Fin J) ℝ) {r : ℝ} (hr : r ≠ 0) :
    r ∈ spectrum ℝ (lambda1Matrix B K τ) ↔
      ∃ i j : UserIdx J K, r = (τ : ℝ) * weightMatrix B K i j :=
  ⟨fun h ↦ (lambda1Matrix_mem_spectrum_zero_or B h).resolve_left hr,
    fun ⟨i, j, h⟩ ↦ h ▸ tau_mul_weightMatrix_mem_spectrum_lambda1Matrix hτ B i j⟩

/-! ### Section IV-C: Kronecker Product Eigenvalues and Loewner Order Transfer -/

/-- Action of a Kronecker product matrix $\mathbf{A} \otimes \mathbf{B}$ on a pure tensor product
vector $(i, j) \mapsto u_i v_j$. -/
theorem kronecker_mulVec_tensor {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m m ℂ) (B : Matrix n n ℂ) (u : m → ℂ) (v : n → ℂ) :
    Matrix.kroneckerMap (· * ·) A B *ᵥ (fun (i, j) ↦ u i * v j) =
      fun (i, j) ↦ (A *ᵥ u) i * (B *ᵥ v) j := by
  ext ⟨i, j⟩
  simp only [mulVec, dotProduct, kroneckerMap_apply]
  rw [Fintype.sum_prod_type, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i' _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j' _ ↦ ?_
  ring

/-- Kronecker Product Eigenvalue Lemma: if $\mathbf{A} u = \lambda u$ and $\mathbf{B} v = \mu v$,
then $u \otimes v$ is an eigenvector of $\mathbf{A} \otimes \mathbf{B}$ with eigenvalue
$\lambda \mu$. -/
theorem kronecker_mulVec_eigenvector {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m m ℂ) (B : Matrix n n ℂ) {u : m → ℂ} {v : n → ℂ} {lam mu : ℂ}
    (hu : A *ᵥ u = lam • u) (hv : B *ᵥ v = mu • v) :
    Matrix.kroneckerMap (· * ·) A B *ᵥ (fun (i, j) ↦ u i * v j) =
      (lam * mu) • (fun (i, j) ↦ u i * v j) := by
  rw [kronecker_mulVec_tensor, hu, hv]
  ext ⟨i, j⟩
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

/-- Specialization of `kronecker_mulVec_eigenvector` to $\mathbf{A} \otimes \mathbf{I}_n$: every
eigenvalue $\lambda$ of $\mathbf{A}$ with eigenvector $u$ yields eigenvalue $\lambda$ of
$\mathbf{A} \otimes \mathbf{I}_n$ on $u \otimes v$ for any vector $v$. -/
theorem kronecker_one_mulVec_eigenvector {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m m ℂ) {u : m → ℂ} (v : n → ℂ) {lam : ℂ} (hu : A *ᵥ u = lam • u) :
    Matrix.kroneckerMap (· * ·) A (1 : Matrix n n ℂ) *ᵥ (fun (i, j) ↦ u i * v j) =
      lam • (fun (i, j) ↦ u i * v j) := by
  simpa using kronecker_mulVec_eigenvector A (1 : Matrix n n ℂ) hu
    (by simp : (1 : Matrix n n ℂ) *ᵥ v = (1 : ℂ) • v)

/-- Action of $\mathbf{H} \otimes \mathbf{I}_n$ on an arbitrary vector $x : m \times n \to
\mathbb{C}$ decomposes fiberwise along the second index. -/
theorem kronecker_one_mulVec {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (H : Matrix m m ℂ) (x : m × n → ℂ) (p : m × n) :
    (Matrix.kroneckerMap (· * ·) H (1 : Matrix n n ℂ) *ᵥ x) p =
      (H *ᵥ fun i ↦ x (i, p.2)) p.1 := by
  rcases p with ⟨i, j⟩
  simp only [mulVec, dotProduct, kroneckerMap_apply, Matrix.one_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i' _ ↦ ?_
  rw [Finset.sum_eq_single j]
  · simp
  · intro j' _ hjj'
    simp [Ne.symm hjj']
  · intro hj
    exact (hj (Finset.mem_univ j)).elim

/-- The sesquilinear form $x^H (\mathbf{H} \otimes \mathbf{I}_n) x$ decomposes as the sum over
$j \in n$ of the slice forms $x_{\cdot, j}^H \mathbf{H} x_{\cdot, j}$. -/
theorem star_dotProduct_kronecker_one_mulVec {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (H : Matrix m m ℂ) (x : m × n → ℂ) :
    star x ⬝ᵥ (Matrix.kroneckerMap (· * ·) H (1 : Matrix n n ℂ) *ᵥ x) =
      ∑ j : n, star (fun i ↦ x (i, j)) ⬝ᵥ (H *ᵥ fun i ↦ x (i, j)) := by
  simp only [dotProduct, Fintype.sum_prod_type_right, Pi.star_apply, kronecker_one_mulVec]

/-- If $\mathbf{H}$ is Hermitian, then $\mathbf{H} \otimes \mathbf{I}_n$ is Hermitian. -/
theorem kronecker_one_isHermitian {m n : Type*} [DecidableEq n] {H : Matrix m m ℂ}
    (hH : H.IsHermitian) :
    (Matrix.kroneckerMap (· * ·) H (1 : Matrix n n ℂ)).IsHermitian := by
  change (H ⊗ₖ (1 : Matrix n n ℂ))ᴴ = H ⊗ₖ (1 : Matrix n n ℂ)
  rw [conjTranspose_kronecker, hH.eq, conjTranspose_one]

/-- If $\mathbf{H}$ is positive semidefinite, then $\mathbf{H} \otimes \mathbf{I}_n$ is positive
semidefinite. -/
theorem kronecker_one_posSemidef {m n : Type*} [Finite m] [Finite n] [DecidableEq n]
    {H : Matrix m m ℂ} (hH : H.PosSemidef) :
    (Matrix.kroneckerMap (· * ·) H (1 : Matrix n n ℂ)).PosSemidef := by
  have := Fintype.ofFinite m
  have := Fintype.ofFinite n
  refine PosSemidef.of_dotProduct_mulVec_nonneg (kronecker_one_isHermitian hH.isHermitian)
    fun x ↦ ?_
  rw [star_dotProduct_kronecker_one_mulVec]
  exact Finset.sum_nonneg fun j _ ↦ hH.dotProduct_mulVec_nonneg (fun i ↦ x (i, j))

/-- Algebraic distribution identity $(\lambda \mathbf{I}_m - \mathbf{H}) \otimes \mathbf{I}_n =
\lambda \mathbf{I}_{m \times n} - \mathbf{H} \otimes \mathbf{I}_n$. -/
theorem kronecker_one_smul_one_sub {m n : Type*} [DecidableEq m] [DecidableEq n]
    (H : Matrix m m ℂ) (lam : ℂ) :
    Matrix.kroneckerMap (· * ·) (lam • (1 : Matrix m m ℂ) - H) (1 : Matrix n n ℂ) =
      lam • (1 : Matrix (m × n) (m × n) ℂ) -
        Matrix.kroneckerMap (· * ·) H (1 : Matrix n n ℂ) := by
  ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
  dsimp [kroneckerMap]
  by_cases h₁ : i₁ = j₁ <;> by_cases h₂ : i₂ = j₂ <;>
    simp [h₁, h₂, Matrix.one_apply]

/-- Transfer of a scalar eigenvalue upper bound across Kronecker product with the identity matrix:
if $\lambda \mathbf{I}_m - \mathbf{H}$ is positive semidefinite, then
$\lambda \mathbf{I}_{m \times n} - \mathbf{H} \otimes \mathbf{I}_n$ is positive semidefinite. -/
theorem smul_one_sub_kronecker_one_posSemidef {m n : Type*} [Finite m] [Finite n]
    [DecidableEq m] [DecidableEq n] {H : Matrix m m ℂ} {lam : ℝ}
    (hH : ((lam : ℂ) • (1 : Matrix m m ℂ) - H).PosSemidef) :
    ((lam : ℂ) • (1 : Matrix (m × n) (m × n) ℂ) -
      Matrix.kroneckerMap (· * ·) H (1 : Matrix n n ℂ)).PosSemidef := by
  rw [← kronecker_one_smul_one_sub]
  exact kronecker_one_posSemidef hH

/-- If $\lambda \mathbf{I}_m - \mathbf{H}$ is positive semidefinite, then the quadratic form of
$\mathbf{H} \otimes \mathbf{I}_n$ satisfies
$\mathrm{Re}(x^H (\mathbf{H} \otimes \mathbf{I}_n) x) \le \lambda\,\mathrm{Re}(x^H x)$ for all
$x : m \times n \to \mathbb{C}$. -/
theorem quadForm_kronecker_one_le {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] {H : Matrix m m ℂ} {lam : ℝ}
    (hH : ((lam : ℂ) • (1 : Matrix m m ℂ) - H).PosSemidef) (x : m × n → ℂ) :
    quadForm (Matrix.kroneckerMap (· * ·) H (1 : Matrix n n ℂ)) x ≤
      lam * (star x ⬝ᵥ x).re := by
  have hle := quadForm_le_of_sub_posSemidef
    (smul_one_sub_kronecker_one_posSemidef (n := n) hH) x
  rwa [quadForm_smul_one] at hle

/-- Lemma 2 (characteristic polynomial form): for complex square matrices `A` and `B`, the
characteristic polynomial of `A ⊗ₖ B` factors over the pairwise products of eigenvalues of `A`
and `B`. -/
theorem charpoly_kronecker_complex {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (A : Matrix m m ℂ) (B : Matrix n n ℂ) :
    (A ⊗ₖ B).charpoly =
      ((A.charpoly.roots ×ˢ B.charpoly.roots).map
        fun pq ↦ Polynomial.X - Polynomial.C (pq.1 * pq.2)).prod :=
  Matrix.charpoly_kronecker_of_splits (IsAlgClosed.splits _) (IsAlgClosed.splits _)

/-- Lemma 2 (exact eigenvalue multiset with multiplicities, Horn & Johnson Theorem 4.2.12):
the multiset of eigenvalues of `A ⊗ₖ B` is the pairwise product of the eigenvalue multisets of
`A` and `B`. -/
theorem roots_charpoly_kronecker_complex {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (A : Matrix m m ℂ) (B : Matrix n n ℂ) :
    (A ⊗ₖ B).charpoly.roots =
      (A.charpoly.roots ×ˢ B.charpoly.roots).map fun pq ↦ pq.1 * pq.2 := by
  rw [charpoly_kronecker_complex]
  have hmap :
      ((A.charpoly.roots ×ˢ B.charpoly.roots).map
          fun pq ↦ Polynomial.X - Polynomial.C (pq.1 * pq.2)) =
        ((A.charpoly.roots ×ˢ B.charpoly.roots).map fun pq ↦ pq.1 * pq.2).map
          fun c ↦ Polynomial.X - Polynomial.C c := by
    rw [Multiset.map_map]; rfl
  rw [hmap, Polynomial.roots_multiset_prod_X_sub_C]

/-- Lemma 2 (complex spectrum): the complex spectrum of `A ⊗ₖ B` is the set of pairwise products
of elements of `spectrum ℂ A` and `spectrum ℂ B`. -/
theorem spectrum_kronecker_complex {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (A : Matrix m m ℂ) (B : Matrix n n ℂ) :
    spectrum ℂ (A ⊗ₖ B) = {z : ℂ | ∃ a ∈ spectrum ℂ A, ∃ b ∈ spectrum ℂ B, z = a * b} := by
  ext z
  rw [Matrix.mem_spectrum_iff_isRoot_charpoly,
    ← Polynomial.mem_roots (A ⊗ₖ B).charpoly_monic.ne_zero,
    roots_charpoly_kronecker_complex, Multiset.mem_map]
  simp only [Set.mem_ofPred_eq, Multiset.mem_product, Prod.exists,
    Matrix.mem_spectrum_iff_isRoot_charpoly, Polynomial.mem_roots A.charpoly_monic.ne_zero,
    Polynomial.mem_roots B.charpoly_monic.ne_zero]
  exact ⟨fun ⟨a, b, ⟨ha, hb⟩, h⟩ ↦ ⟨a, ha, b, hb, h.symm⟩,
    fun ⟨a, ha, b, hb, h⟩ ↦ ⟨a, b, ⟨ha, hb⟩, h.symm⟩⟩

/-- Lemma 2 (Hermitian real spectrum): for Hermitian complex matrices `A` and `B`, the real
spectrum of `A ⊗ₖ B` is the set of pairwise products of elements of `spectrum ℝ A` and
`spectrum ℝ B`. -/
theorem isHermitian_kronecker_spectrum_real {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] {A : Matrix m m ℂ} {B : Matrix n n ℂ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) :
    spectrum ℝ (A ⊗ₖ B) = {r : ℝ | ∃ a ∈ spectrum ℝ A, ∃ b ∈ spectrum ℝ B, r = a * b} := by
  ext r
  rw [mem_spectrum_real_iff_mem_spectrum_complex_of_isHermitian (hA.kronecker hB),
    spectrum_kronecker_complex, Set.mem_ofPred_eq, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨a, ha, b, hb, h⟩
    rw [hA.spectrum_eq_image_range] at ha; rw [hB.spectrum_eq_image_range] at hb
    rcases ha with ⟨_, ⟨i, rfl⟩, rfl⟩; rcases hb with ⟨_, ⟨j, rfl⟩, rfl⟩
    exact ⟨hA.eigenvalues i, hA.eigenvalues_mem_spectrum_real i, hB.eigenvalues j,
      hB.eigenvalues_mem_spectrum_real j,
      Complex.ofReal_injective (by simpa [Complex.ofReal_mul] using h)⟩
  · rintro ⟨a, ha, b, hb, rfl⟩
    exact ⟨a, (mem_spectrum_real_iff_mem_spectrum_complex_of_isHermitian hA a).mp ha,
      b, (mem_spectrum_real_iff_mem_spectrum_complex_of_isHermitian hB b).mp hb,
      Complex.ofReal_mul a b⟩

/-- For a Hermitian matrix `A` and nonempty `n`, `A ⊗ₖ I_n` has the same real spectrum as `A`. -/
theorem isHermitian_kronecker_one_spectrum_real {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] [Nonempty n] {A : Matrix m m ℂ} (hA : A.IsHermitian) :
    spectrum ℝ (A ⊗ₖ (1 : Matrix n n ℂ)) = spectrum ℝ A := by
  ext r
  rw [mem_spectrum_real_iff_mem_spectrum_complex_of_isHermitian
      (hA.kronecker Matrix.isHermitian_one),
    mem_spectrum_real_iff_mem_spectrum_complex_of_isHermitian hA,
    Matrix.mem_spectrum_iff_isRoot_charpoly, Matrix.mem_spectrum_iff_isRoot_charpoly,
    Matrix.charpoly_kronecker_one]
  simp [Polynomial.IsRoot, pow_eq_zero_iff Fintype.card_ne_zero]

/-- For a Hermitian matrix `A` on nonempty `m` and nonempty `n`, `A ⊗ₖ I_n` has the same maximum
eigenvalue as `A`. -/
theorem isHermitian_kronecker_one_max_eigenvalue {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] [Nonempty m] [Nonempty n] {A : Matrix m m ℂ}
    (hA : A.IsHermitian) :
    (hA.kronecker (Matrix.isHermitian_one : (1 : Matrix n n ℂ).IsHermitian)).eigenvalues₀
        ⟨0, Fintype.card_pos⟩ =
      hA.eigenvalues₀ ⟨0, Fintype.card_pos⟩ := by
  rcases isHermitian_exists_eigenvalues_eq_eigenvalues₀_zero hA with ⟨i, hi⟩
  set u : m → ℂ := ⇑(hA.eigenvectorBasis i)
  have hu_eig : A *ᵥ u = ((hA.eigenvalues₀ ⟨0, Fintype.card_pos⟩ : ℝ) : ℂ) • u := by
    simpa [u, hi, Complex.real_smul] using hA.mulVec_eigenvectorBasis i
  set w : m × n → ℂ := fun (a, b) ↦ u a * (1 : ℂ)
  have hw_ne : w ≠ 0 := fun h0 ↦ isHermitian_eigenvectorBasis_ne_zero hA i (by
    ext a; simpa [w] using congr_fun h0 (a, Classical.arbitrary n))
  exact isHermitian_eigenvalues₀_zero_eq_of_posSemidef_of_eigenvector
    (hA.kronecker Matrix.isHermitian_one)
    (smul_one_sub_kronecker_one_posSemidef (n := n)
      (isHermitian_eigenvalues₀_zero_smul_one_sub_posSemidef hA))
    hw_ne (kronecker_one_mulVec_eigenvector A (fun _ : n ↦ (1 : ℂ)) hu_eig)

/-- For a Hermitian matrix `A`, entrywise conjugation equals transposition: `A.map star = Aᵀ`. -/
theorem isHermitian_map_star_eq_transpose {m : Type*} {A : Matrix m m ℂ} (hA : A.IsHermitian) :
    A.map star = Aᵀ := by
  ext i j
  simpa [Matrix.conjTranspose_apply] using congr_fun (congr_fun hA.eq j) i

/-- If `A` is Hermitian, its entrywise conjugate `A.map star` is also Hermitian. -/
theorem isHermitian_map_star {m : Type*} {A : Matrix m m ℂ} (hA : A.IsHermitian) :
    (A.map star).IsHermitian := by
  ext i j
  simpa [Matrix.conjTranspose_apply] using (hA.apply j i).symm

/-- Entrywise conjugation preserves all sorted eigenvalues `eigenvalues₀` of a Hermitian matrix
`A`. -/
theorem isHermitian_map_star_eigenvalues₀ {m : Type*} [Fintype m] [DecidableEq m]
    {A : Matrix m m ℂ} (hA : A.IsHermitian) :
    (isHermitian_map_star hA).eigenvalues₀ = hA.eigenvalues₀ := by
  have hchar : (A.map star).charpoly = A.charpoly := by
    rw [isHermitian_map_star_eq_transpose hA, Matrix.charpoly_transpose]
  exact List.ofFn_injective (by
    rw [← (isHermitian_map_star hA).sort_roots_charpoly_eq_eigenvalues₀,
      ← hA.sort_roots_charpoly_eq_eigenvalues₀, hchar])

/-- Entrywise conjugation preserves the maximum eigenvalue of a Hermitian matrix `A` on a nonempty
finite index type. -/
theorem isHermitian_map_star_max_eigenvalue {m : Type*} [Fintype m] [DecidableEq m] [Nonempty m]
    {A : Matrix m m ℂ} (hA : A.IsHermitian) :
    (isHermitian_map_star hA).eigenvalues₀ ⟨0, Fintype.card_pos⟩ =
      hA.eigenvalues₀ ⟨0, Fintype.card_pos⟩ :=
  congr_fun (isHermitian_map_star_eigenvalues₀ hA) ⟨0, Fintype.card_pos⟩

end Papers.arxiv_2510_16792
