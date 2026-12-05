module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Devank Mishra, Sheerin Kayenat, and Amit K. Verma, "Generalized Non-Standard Finite Difference
Method for Fractional PDEs on Non-Uniform Grids", arXiv:2509.12209 (v1),
https://arxiv.org/abs/2509.12209. Original paper copyright (c) 2025 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Analysis.FractionalCalculus.CaputoCeil
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Topology.Order.Basic

/-!
# Core Definitions for the Generalized NSFD Method (`arxiv-2509.12209`)

Foundational types, structures, and predicates for Devank Mishra, Sheerin Kayenat, and
Amit K. Verma, *Generalized Non-Standard Finite Difference Method for Fractional PDEs on
Non-Uniform Grids* (`arXiv:2509.12209`, `Devank_Intern_2025.tex`):

- **Continuous fractional PDE problem (Section 1, Eq. `\eqref{eq:mainProblem}`)**:
  `Papers.arxiv_2509_12209.FractionalPDE`, `Papers.arxiv_2509_12209.pdeSpatialRhs`, and
  `Papers.arxiv_2509_12209.IsFractionalPDESolution` using `MeasureTheory.caputoDerivCeil`.
- **Iterated Caputo derivatives and regularity classes `(A1)`–`(A2)` (Section 2)**:
  `Papers.arxiv_2509_12209.iterCaputoDeriv`,
  `Papers.arxiv_2509_12209.IsFractionalIntegrableClass`,
  `Papers.arxiv_2509_12209.IsCaputoTaylorClassA1`, and
  `Papers.arxiv_2509_12209.IsCaputoTaylorClassA2`.
- **Non-uniform grids and star stencils (Section 2)**:
  `Papers.arxiv_2509_12209.NonUniformGrid`, `Papers.arxiv_2509_12209.StarStencil`,
  `Papers.arxiv_2509_12209.StarStencil.offset`,
  `Papers.arxiv_2509_12209.StarStencil.maxRadius`,
  `Papers.arxiv_2509_12209.StarStencil.IsNonDegenerate`,
  `Papers.arxiv_2509_12209.StarStencil.InUnitInterval`, and
  `Papers.arxiv_2509_12209.StarStencil.twoSided`.
- **Admissible non-standard denominator functions (Section 3)**:
  `Papers.arxiv_2509_12209.IsDenominatorFunction`.
-/

public section

namespace Papers.arxiv_2509_12209

open Filter Set
open scoped Topology

/-! ### 1. Continuous Fractional PDE Problem -/

section PDEProblem

/-- Data specifying a one-dimensional initial-boundary value problem for a Caputo spatial
fractional PDE on `(0, ∞) × [0, 1]` (Eq. `\eqref{eq:mainProblem}`):
$$u_t(t, x) = f_1(t, x, u)\,u_x(t, x) + f_2(t, x, u)\,u_{xx}(t, x)
  + g(t, x, u)\,D_{a}^{\alpha} u(t, x) + h(t, x, u),$$
with initial condition `u(0, x) = u₀(x)` and Dirichlet boundary values `uL, uR`. -/
@[ext]
structure FractionalPDE where
  /-- Fractional order `α ∈ ℝ` of the Caputo spatial derivative. -/
  order : ℝ
  /-- Lower anchor `a ∈ ℝ` of the left-sided Caputo derivative. -/
  anchor : ℝ
  /-- Coefficient `f₁(t, x, u)` of the first spatial derivative `u_x(t, x)`. -/
  f₁ : ℝ → ℝ → ℝ → ℝ
  /-- Coefficient `f₂(t, x, u)` of the second spatial derivative `u_{xx}(t, x)`. -/
  f₂ : ℝ → ℝ → ℝ → ℝ
  /-- Coefficient `g(t, x, u)` of the Caputo spatial derivative. -/
  g : ℝ → ℝ → ℝ → ℝ
  /-- Source / reaction term `h(t, x, u)`. -/
  h : ℝ → ℝ → ℝ → ℝ
  /-- Initial data `u₀(x)` on `[0, 1]`. -/
  u₀ : ℝ → ℝ
  /-- Left Dirichlet boundary value `u(t, 0) = uL` for `t > 0`. -/
  uL : ℝ
  /-- Right Dirichlet boundary value `u(t, 1) = uR` for `t > 0`. -/
  uR : ℝ

/-- Spatial right-hand side of `FractionalPDE` evaluated on `u` at `(t, x)` using the canonical
ceiling-order Caputo derivative `MeasureTheory.caputoDerivCeil`. -/
@[expose] noncomputable def pdeSpatialRhs (P : FractionalPDE) (u : ℝ → ℝ → ℝ) (t x : ℝ) : ℝ :=
  P.f₁ t x (u t x) * deriv (u t) x +
    P.f₂ t x (u t x) * iteratedDeriv 2 (u t) x +
    P.g t x (u t x) * MeasureTheory.caputoDerivCeil P.order P.anchor (u t) x +
    P.h t x (u t x)

/-- Definitional unfolding of `pdeSpatialRhs`. -/
lemma pdeSpatialRhs_def (P : FractionalPDE) (u : ℝ → ℝ → ℝ) (t x : ℝ) :
    pdeSpatialRhs P u t x =
      P.f₁ t x (u t x) * deriv (u t) x +
        P.f₂ t x (u t x) * iteratedDeriv 2 (u t) x +
        P.g t x (u t x) * MeasureTheory.caputoDerivCeil P.order P.anchor (u t) x +
        P.h t x (u t x) :=
  rfl

/-- Predicate expressing that `u : ℝ → ℝ → ℝ` solves the initial-boundary value problem `P` on
`(0, ∞) × [0, 1]`: for every `t > 0` and `x ∈ (0, 1)`, `u(·, x)` is differentiable at `t`,
`u(t, ·)` is `C²` at `x`, and `∂_t u(t, x)` equals `pdeSpatialRhs P u t x`, together with
initial data on `[0, 1]` and Dirichlet boundary values. -/
def IsFractionalPDESolution (P : FractionalPDE) (u : ℝ → ℝ → ℝ) : Prop :=
  (∀ t > 0, ∀ x ∈ Ioo (0 : ℝ) 1,
      DifferentiableAt ℝ (fun τ ↦ u τ x) t ∧
      ContDiffAt ℝ 2 (u t) x ∧
      deriv (fun τ ↦ u τ x) t = pdeSpatialRhs P u t x) ∧
    (∀ x ∈ Icc (0 : ℝ) 1, u 0 x = P.u₀ x) ∧
    (∀ t > 0, u t 0 = P.uL ∧ u t 1 = P.uR)

/-- Unfolding equivalence for `IsFractionalPDESolution`. -/
@[simp, grind =]
theorem isFractionalPDESolution_iff (P : FractionalPDE) (u : ℝ → ℝ → ℝ) :
    IsFractionalPDESolution P u ↔
      (∀ t > 0, ∀ x ∈ Ioo (0 : ℝ) 1,
          DifferentiableAt ℝ (fun τ ↦ u τ x) t ∧
          ContDiffAt ℝ 2 (u t) x ∧
          deriv (fun τ ↦ u τ x) t = pdeSpatialRhs P u t x) ∧
        (∀ x ∈ Icc (0 : ℝ) 1, u 0 x = P.u₀ x) ∧
        (∀ t > 0, u t 0 = P.uL ∧ u t 1 = P.uR) :=
  Iff.rfl

end PDEProblem

/-! ### 2. Iterated Caputo Derivatives and Regularity Classes `(A1)`–`(A2)` -/

section CaputoRegularity

/-- The `k`-fold iterated Caputo derivative `D_a^{kα} f = (D_a^α)^k f`. -/
@[expose] noncomputable def iterCaputoDeriv (k : ℕ) (α a : ℝ) (f : ℝ → ℝ) : ℝ → ℝ :=
  (MeasureTheory.caputoDeriv α a)^[k] f

/-- Definitional unfolding of `iterCaputoDeriv`. -/
lemma iterCaputoDeriv_def (k : ℕ) (α a : ℝ) (f : ℝ → ℝ) :
    iterCaputoDeriv k α a f = (MeasureTheory.caputoDeriv α a)^[k] f :=
  rfl

/-- Zero-order iterated Caputo derivative is the identity. -/
@[simp, grind =]
theorem iterCaputoDeriv_zero (α a : ℝ) (f : ℝ → ℝ) :
    iterCaputoDeriv 0 α a f = f :=
  rfl

/-- Successor step for the iterated Caputo derivative. -/
@[simp, grind =]
theorem iterCaputoDeriv_succ (k : ℕ) (α a : ℝ) (f : ℝ → ℝ) :
    iterCaputoDeriv (k + 1) α a f =
      MeasureTheory.caputoDeriv α a (iterCaputoDeriv k α a f) :=
  Function.iterate_succ_apply' _ _ _

/-- The class `ℐ_α([0, 1])` of functions continuous on `[0, 1]` whose Riemann–Liouville
fractional integral `I_{a^+}^α f(x)` is integrable at every `x ∈ [0, 1]`. -/
def IsFractionalIntegrableClass (α a : ℝ) (f : ℝ → ℝ) : Prop :=
  ContinuousOn f (Icc (0 : ℝ) 1) ∧
    ∀ x ∈ Icc (0 : ℝ) 1, MeasureTheory.RiemannLiouvilleIntegrable α a f x

/-- Unfolding equivalence for `IsFractionalIntegrableClass`. -/
@[simp, grind =]
theorem isFractionalIntegrableClass_iff (α a : ℝ) (f : ℝ → ℝ) :
    IsFractionalIntegrableClass α a f ↔
      ContinuousOn f (Icc (0 : ℝ) 1) ∧
        ∀ x ∈ Icc (0 : ℝ) 1, MeasureTheory.RiemannLiouvilleIntegrable α a f x :=
  Iff.rfl

/-- Regularity assumption `(A1)` for the fractional Taylor series expansion: for
`k ∈ {1, 2, 3}`, `D_a^{kα} u ∈ C([0, 1])` and `D_a^{kα} u ∈ ℐ_α([0, 1])`. -/
def IsCaputoTaylorClassA1 (α a : ℝ) (u : ℝ → ℝ) : Prop :=
  ∀ k ∈ ({1, 2, 3} : Finset ℕ),
    ContinuousOn (iterCaputoDeriv k α a u) (Icc (0 : ℝ) 1) ∧
      IsFractionalIntegrableClass α a (iterCaputoDeriv k α a u)

/-- Unfolding equivalence for `IsCaputoTaylorClassA1`. -/
@[simp, grind =]
theorem isCaputoTaylorClassA1_iff (α a : ℝ) (u : ℝ → ℝ) :
    IsCaputoTaylorClassA1 α a u ↔
      ∀ k ∈ ({1, 2, 3} : Finset ℕ),
        ContinuousOn (iterCaputoDeriv k α a u) (Icc (0 : ℝ) 1) ∧
          IsFractionalIntegrableClass α a (iterCaputoDeriv k α a u) :=
  Iff.rfl

/-- Regularity assumption `(A2)` for the fractional Taylor series expansion:
`D_a^{4α} u` is continuous on `[0, 1]`. -/
def IsCaputoTaylorClassA2 (α a : ℝ) (u : ℝ → ℝ) : Prop :=
  ContinuousOn (iterCaputoDeriv 4 α a u) (Icc (0 : ℝ) 1)

/-- Unfolding equivalence for `IsCaputoTaylorClassA2`. -/
@[simp, grind =]
theorem isCaputoTaylorClassA2_iff (α a : ℝ) (u : ℝ → ℝ) :
    IsCaputoTaylorClassA2 α a u ↔
      ContinuousOn (iterCaputoDeriv 4 α a u) (Icc (0 : ℝ) 1) :=
  Iff.rfl

end CaputoRegularity

/-! ### 3. Non-Uniform Grids and Star Stencils -/

section GridAndStencil

/-- A strictly increasing non-uniform partition `0 = x^{(0)} < x^{(1)} < … < x^{(N+1)} = 1`
of `[0, 1]` with `N + 2` grid nodes. -/
@[ext]
structure NonUniformGrid (N : ℕ) where
  /-- Coordinate map `i ↦ x^{(i)}` of the `N + 2` grid nodes. -/
  node : Fin (N + 2) → ℝ
  /-- Strict monotonicity `x^{(0)} < x^{(1)} < … < x^{(N+1)}`. -/
  strictMono : StrictMono node
  /-- Left boundary anchor `x^{(0)} = 0`. -/
  node_zero : node 0 = 0
  /-- Right boundary anchor `x^{(N+1)} = 1`. -/
  node_last : node (Fin.last (N + 1)) = 1

/-- A local GFDM star stencil centered at `x₀` with `s` supporting neighbor nodes
`x₁, …, x_s` and moving least-squares weights `w₁, …, w_s`. -/
@[ext]
structure StarStencil (s : ℕ) where
  /-- Central evaluation node `x₀`. -/
  center : ℝ
  /-- Supporting neighbor nodes `x₁, …, x_s`. -/
  nbr : Fin s → ℝ
  /-- Moving least-squares weights `w₁, …, w_s`. -/
  weight : Fin s → ℝ

namespace StarStencil

/-- Signed spatial offset `h_i = x_i - x₀` of the `i`-th neighbor node from the center. -/
@[expose] def offset {s : ℕ} (S : StarStencil s) (i : Fin s) : ℝ :=
  S.nbr i - S.center

/-- Definitional unfolding of `StarStencil.offset`. -/
lemma offset_def {s : ℕ} (S : StarStencil s) (i : Fin s) :
    S.offset i = S.nbr i - S.center :=
  rfl

/-- Characterization of a vanishing stencil offset. -/
@[simp, grind =]
theorem offset_eq_zero_iff {s : ℕ} (S : StarStencil s) (i : Fin s) :
    S.offset i = 0 ↔ S.nbr i = S.center :=
  sub_eq_zero

/-- Maximum absolute offset `max_i |x_i - x₀|` across the star, guarded to `0` when `s = 0`. -/
@[expose] noncomputable def maxRadius {s : ℕ} (S : StarStencil s) : ℝ :=
  if h : 0 < s then Finset.univ.sup' ⟨⟨0, h⟩, Finset.mem_univ _⟩ (fun i ↦ |S.offset i|) else 0

/-- Definitional unfolding of `StarStencil.maxRadius`. -/
lemma maxRadius_def {s : ℕ} (S : StarStencil s) :
    S.maxRadius =
      if h : 0 < s then Finset.univ.sup' ⟨⟨0, h⟩, Finset.mem_univ _⟩ (fun i ↦ |S.offset i|)
      else 0 :=
  rfl

/-- Non-degeneracy of a star stencil: at least two distinct neighbor indices carry nonzero weights
and correspond to pairwise distinct nodes different from the center `x₀`. -/
def IsNonDegenerate {s : ℕ} (S : StarStencil s) : Prop :=
  ∃ i j : Fin s,
    i ≠ j ∧ S.weight i ≠ 0 ∧ S.weight j ≠ 0 ∧
      S.nbr i ≠ S.center ∧ S.nbr j ≠ S.center ∧ S.nbr i ≠ S.nbr j

/-- Unfolding equivalence for `StarStencil.IsNonDegenerate`. -/
@[simp, grind =]
theorem isNonDegenerate_iff {s : ℕ} (S : StarStencil s) :
    S.IsNonDegenerate ↔
      ∃ i j : Fin s,
        i ≠ j ∧ S.weight i ≠ 0 ∧ S.weight j ≠ 0 ∧
          S.nbr i ≠ S.center ∧ S.nbr j ≠ S.center ∧ S.nbr i ≠ S.nbr j :=
  Iff.rfl

/-- Containment of a star stencil's center and all neighbor nodes in `[0, 1]`. -/
def InUnitInterval {s : ℕ} (S : StarStencil s) : Prop :=
  S.center ∈ Icc (0 : ℝ) 1 ∧ ∀ i : Fin s, S.nbr i ∈ Icc (0 : ℝ) 1

/-- Unfolding equivalence for `StarStencil.InUnitInterval`. -/
@[simp, grind =]
theorem inUnitInterval_iff {s : ℕ} (S : StarStencil s) :
    S.InUnitInterval ↔ S.center ∈ Icc (0 : ℝ) 1 ∧ ∀ i : Fin s, S.nbr i ∈ Icc (0 : ℝ) 1 :=
  Iff.rfl

/-- Canonical two-sided `2`-neighbor star stencil `{x^{(i-1)}, x^{(i+1)}}` around an interior
grid node `x^{(i)}` (`0 < i < N + 1`) of a non-uniform grid `G`, with weights `w`. -/
@[expose] def twoSided {N : ℕ} (G : NonUniformGrid N) (i : Fin (N + 2))
    (hi₀ : 0 < i.1) (hi₁ : i.1 < N + 1) (w : Fin 2 → ℝ) : StarStencil 2 where
  center := G.node i
  nbr := ![G.node ⟨i.1 - 1, by omega⟩, G.node ⟨i.1 + 1, by omega⟩]
  weight := w

/-- Definitional unfolding of `StarStencil.twoSided`. -/
lemma twoSided_def {N : ℕ} (G : NonUniformGrid N) (i : Fin (N + 2))
    (hi₀ : 0 < i.1) (hi₁ : i.1 < N + 1) (w : Fin 2 → ℝ) :
    twoSided G i hi₀ hi₁ w =
      { center := G.node i
        nbr := ![G.node ⟨i.1 - 1, by omega⟩, G.node ⟨i.1 + 1, by omega⟩]
        weight := w } :=
  rfl

end StarStencil

end GridAndStencil

/-! ### 4. Admissible Non-Standard Denominator Functions -/

section DenominatorPredicate

/-- A function `φ : ℝ → ℝ` is an admissible non-standard temporal denominator function if
`φ(Δt) / Δt → 1` as `Δt → 0` (`Δt ≠ 0`). -/
def IsDenominatorFunction (φ : ℝ → ℝ) : Prop :=
  Tendsto (fun dt : ℝ ↦ φ dt / dt) (𝓝[≠] 0) (𝓝 1)

/-- Unfolding equivalence for `IsDenominatorFunction`. -/
@[simp, grind =]
theorem isDenominatorFunction_iff (φ : ℝ → ℝ) :
    IsDenominatorFunction φ ↔ Tendsto (fun dt : ℝ ↦ φ dt / dt) (𝓝[≠] 0) (𝓝 1) :=
  Iff.rfl

end DenominatorPredicate

end Papers.arxiv_2509_12209
