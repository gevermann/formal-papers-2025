module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sameer Chavan, Shailesh Trivedi, "Wold-type
   decomposition for left-invertible weighted shifts on a rootless directed tree",
   arXiv:2501.01296, https://arxiv.org/abs/2501.01296, DOI:
   https://doi.org/10.4064/sm250201-5-12. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.Positive
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Topology.Algebra.Module.Spaces.WeakDual
public import TauCeti.Analysis.InnerProductSpace.InvariantSubspace
public import PaperLib.Analysis.MIsometry.Basic
public import PaperLib.Analysis.Spectral.GeneralizedDrazin.Basic

/-!
# Core Definitions for Left-Invertible Weighted Shifts on Rootless Directed Trees

This module defines the operator-theoretic and graph-theoretic objects used throughout the
formalization of Chavan and Trivedi's characterization of Wold-type decompositions for
left-invertible weighted shifts on rootless directed trees.

## Main declarations

* Operator-theoretic definitions on a complex Hilbert space `H` (reusing
  `ContinuousLinearMap.aglerDefect` and `ContinuousLinearMap.IsMIsometry` from
  `PaperLib.Analysis.MIsometry.Basic`):
  `IsWeylSequence`, `cyclicSpan`, `IsAnalytic`, `HasWanderingSubspaceProperty`,
  `HasWoldTypeDecomposition`, `cauchyDual`, `deltaOp`, `IsNormIncreasing`,
  `IsMConcave`, `IsMExpansion`.
* Graph-theoretic definitions on a vertex type `V`:
  `RootlessDirectedTree`, `RootlessDirectedTree.edges`, `RootlessDirectedTree.parIter`,
  `RootlessDirectedTree.chi`, `RootlessDirectedTree.chiIter`, `RootlessDirectedTree.sameGen`,
  `RootlessDirectedTree.generation`, `RootlessDirectedTree.annulus`,
  `RootlessDirectedTree.IsBilateralPath`.
* Weighted shifts on $\ell^2(V)$:
  `L2`, `basisVec`, `weightProd`, `alpha`, `IsWeightedShift`, `IsBalanced`, `cauchyDualWeights`.

## Source correspondence

Corresponds to Section 1 (Introduction and preliminaries, equations `\eqref{v-m-def}` through
`\eqref{weights}`) of Sameer Chavan and Shailesh Trivedi, *Wold-type decomposition for
left-invertible weighted shifts on a rootless directed tree*, `arXiv:2501.01296`.

## Formalization Notes

None in this definitions module.
-/

public section

noncomputable section

open Filter Topology
open scoped ENNReal InnerProductSpace

namespace Papers.arxiv_2501_01296

/-! ### Hilbert-space operator definitions -/

section OperatorDefs

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- A sequence `u : ℕ → H` is a **Weyl sequence** for `(μ, T)` if it is a weakly null sequence
of unit vectors such that `(T - μ • 1) (u n) → 0` as `n → ∞`. -/
def IsWeylSequence (T : H →L[ℂ] H) (μ : ℂ) (u : ℕ → H) : Prop :=
  Tendsto (fun n ↦ toWeakSpace ℂ H (u n)) atTop (𝓝 0) ∧
    (∀ n : ℕ, ‖u n‖ = 1) ∧
    Tendsto (fun n ↦ T (u n) - μ • u n) atTop (𝓝 0)

/-- Definitional equation for `IsWeylSequence`. -/
theorem isWeylSequence_def (T : H →L[ℂ] H) (μ : ℂ) (u : ℕ → H) :
    IsWeylSequence T μ u =
      (Tendsto (fun n ↦ toWeakSpace ℂ H (u n)) atTop (𝓝 0) ∧
        (∀ n : ℕ, ‖u n‖ = 1) ∧
        Tendsto (fun n ↦ T (u n) - μ • u n) atTop (𝓝 0)) := by
  rfl

@[simp]
theorem isWeylSequence_iff {T : H →L[ℂ] H} {μ : ℂ} {u : ℕ → H} :
    IsWeylSequence T μ u ↔
      Tendsto (fun n ↦ toWeakSpace ℂ H (u n)) atTop (𝓝 0) ∧
        (∀ n : ℕ, ‖u n‖ = 1) ∧
        Tendsto (fun n ↦ T (u n) - μ • u n) atTop (𝓝 0) := by
  rfl

/-- The $T$-invariant closed linear span
$[\mathcal{M}]_T = \bigvee \{T^n h : n \ge 0, h \in \mathcal{M}\}$. -/
def cyclicSpan (T : H →L[ℂ] H) (M : Submodule ℂ H) : Submodule ℂ H :=
  (⨆ n : ℕ, M.map (T.toLinearMap ^ n)).topologicalClosure

/-- Definitional equation for `cyclicSpan`. -/
theorem cyclicSpan_def (T : H →L[ℂ] H) (M : Submodule ℂ H) :
    cyclicSpan T M = (⨆ n : ℕ, M.map (T.toLinearMap ^ n)).topologicalClosure := by
  rfl

/-- An operator `T` is **analytic** if its hyper-range $T^\infty(H)$ is trivial. -/
def IsAnalytic (T : H →L[ℂ] H) : Prop :=
  T.hyperrange = ⊥

/-- Definitional equation for `IsAnalytic`. -/
theorem isAnalytic_def (T : H →L[ℂ] H) :
    IsAnalytic T = (T.hyperrange = ⊥) := by
  rfl

@[simp]
theorem isAnalytic_iff {T : H →L[ℂ] H} :
    IsAnalytic T ↔ T.hyperrange = ⊥ := by
  rfl

/-- An operator `T` on a complete Hilbert space has the **wandering subspace property** if
$[\ker T^*]_T = H$. -/
def HasWanderingSubspaceProperty [CompleteSpace H] (T : H →L[ℂ] H) : Prop :=
  cyclicSpan T (LinearMap.ker (T.adjoint : H →ₗ[ℂ] H)) = ⊤

/-- Definitional equation for `HasWanderingSubspaceProperty`. -/
theorem hasWanderingSubspaceProperty_def [CompleteSpace H] (T : H →L[ℂ] H) :
    HasWanderingSubspaceProperty T =
      (cyclicSpan T (LinearMap.ker (T.adjoint : H →ₗ[ℂ] H)) = ⊤) := by
  rfl

@[simp]
theorem hasWanderingSubspaceProperty_iff [CompleteSpace H] {T : H →L[ℂ] H} :
    HasWanderingSubspaceProperty T ↔
      cyclicSpan T (LinearMap.ker (T.adjoint : H →ₗ[ℂ] H)) = ⊤ := by
  rfl

/-- An operator `T` has a **Wold-type decomposition** if its hyper-range $T^\infty(H)$ reduces `T`
to a unitary operator and $H = T^\infty(H) \oplus [\ker T^*]_T$. -/
def HasWoldTypeDecomposition [CompleteSpace H] (T : H →L[ℂ] H) : Prop :=
  T.hyperrange.IsReducing (T : Module.End ℂ H) ∧
    Isometry (T.restrict (fun _ hx ↦ T.mapsTo_hyperrange hx)) ∧
    Function.Surjective (T.restrict (fun _ hx ↦ T.mapsTo_hyperrange hx)) ∧
    T.hyperrange.IsOrtho (cyclicSpan T (LinearMap.ker (T.adjoint : H →ₗ[ℂ] H))) ∧
    T.hyperrange ⊔ cyclicSpan T (LinearMap.ker (T.adjoint : H →ₗ[ℂ] H)) = ⊤

/-- Definitional equation for `HasWoldTypeDecomposition`. -/
theorem hasWoldTypeDecomposition_def [CompleteSpace H] (T : H →L[ℂ] H) :
    HasWoldTypeDecomposition T =
      (T.hyperrange.IsReducing (T : Module.End ℂ H) ∧
        Isometry (T.restrict (fun _ hx ↦ T.mapsTo_hyperrange hx)) ∧
        Function.Surjective (T.restrict (fun _ hx ↦ T.mapsTo_hyperrange hx)) ∧
        T.hyperrange.IsOrtho (cyclicSpan T (LinearMap.ker (T.adjoint : H →ₗ[ℂ] H))) ∧
        T.hyperrange ⊔ cyclicSpan T (LinearMap.ker (T.adjoint : H →ₗ[ℂ] H)) = ⊤) := by
  rfl

@[simp]
theorem hasWoldTypeDecomposition_iff [CompleteSpace H] {T : H →L[ℂ] H} :
    HasWoldTypeDecomposition T ↔
      T.hyperrange.IsReducing (T : Module.End ℂ H) ∧
        Isometry (T.restrict (fun _ hx ↦ T.mapsTo_hyperrange hx)) ∧
        Function.Surjective (T.restrict (fun _ hx ↦ T.mapsTo_hyperrange hx)) ∧
        T.hyperrange.IsOrtho (cyclicSpan T (LinearMap.ker (T.adjoint : H →ₗ[ℂ] H))) ∧
        T.hyperrange ⊔ cyclicSpan T (LinearMap.ker (T.adjoint : H →ₗ[ℂ] H)) = ⊤ := by
  rfl

/-- The **Cauchy dual** $T' := T (T^* T)^{-1}$ of a bounded operator on a complete Hilbert space
(using `Ring.inverse (T.adjoint ∘L T)`, which is the exact inverse whenever `T` is
left-invertible). -/
def cauchyDual [CompleteSpace H] (T : H →L[ℂ] H) : H →L[ℂ] H :=
  T ∘L Ring.inverse (T.adjoint ∘L T)

/-- Definitional equation for `cauchyDual`. -/
theorem cauchyDual_def [CompleteSpace H] (T : H →L[ℂ] H) :
    cauchyDual T = T ∘L Ring.inverse (T.adjoint ∘L T) := by
  rfl

/-- The $m$-th difference operator
$\Delta_{m, T} := (-1)^m \mathrm{aglerDefect}_m(T) =
\sum_{k=0}^m (-1)^k \binom{m}{k} T^{*k} T^k$,
defined directly from the canonical `ContinuousLinearMap.aglerDefect`. -/
def deltaOp [CompleteSpace H] (m : ℕ) (T : H →L[ℂ] H) : H →L[ℂ] H :=
  ((-1 : ℂ) ^ m) • ContinuousLinearMap.aglerDefect m T

/-- Definitional equation for `deltaOp`. -/
theorem deltaOp_def [CompleteSpace H] (m : ℕ) (T : H →L[ℂ] H) :
    deltaOp m T = ((-1 : ℂ) ^ m) • ContinuousLinearMap.aglerDefect m T := by
  rfl

/-- Explicit binomial-sum expansion of `deltaOp m T`. -/
theorem deltaOp_eq_sum [CompleteSpace H] (m : ℕ) (T : H →L[ℂ] H) :
    deltaOp m T =
      ∑ k ∈ Finset.range (m + 1),
        ((-1 : ℂ) ^ k * (Nat.choose m k : ℂ)) • ((T.adjoint ^ k) ∘L (T ^ k)) := by
  rw [deltaOp_def, ContinuousLinearMap.aglerDefect_def, Finset.smul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rw [← Int.cast_smul_eq_zsmul ℂ, ← Int.cast_smul_eq_zsmul ℂ, smul_smul, smul_smul]
  congr 1
  push_cast
  have hpow : (-1 : ℂ) ^ m * (-1 : ℂ) ^ (m - k) = (-1 : ℂ) ^ k := by
    rw [← pow_add]
    have heq : m + (m - k) = 2 * (m - k) + k := by omega
    rw [heq, pow_add, pow_mul, neg_one_sq, one_pow, one_mul]
  rw [hpow]

/-- Inverse sign relation expressing `ContinuousLinearMap.aglerDefect` in terms of `deltaOp`. -/
theorem aglerDefect_eq_smul_deltaOp [CompleteSpace H] (m : ℕ) (T : H →L[ℂ] H) :
    ContinuousLinearMap.aglerDefect m T = ((-1 : ℂ) ^ m) • deltaOp m T := by
  rw [deltaOp_def, smul_smul, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_smul]

/-- `deltaOp m T = 0` holds if and only if `T` is an $m$-isometry in the canonical sense
`ContinuousLinearMap.IsMIsometry`. -/
theorem deltaOp_eq_zero_iff_isMIsometry [CompleteSpace H] (m : ℕ) (T : H →L[ℂ] H) :
    deltaOp m T = 0 ↔ T.IsMIsometry m := by
  rw [ContinuousLinearMap.isMIsometry_iff, deltaOp_def, smul_eq_zero]
  have hne : (-1 : ℂ) ^ m ≠ 0 := pow_ne_zero m (by norm_num)
  exact ⟨fun h ↦ h.resolve_left hne, fun h ↦ Or.inr h⟩

/-- An operator `T` is **norm-increasing** (equivalently $\Delta_{1, T} \le 0$) if
$\|x\| \le \|T x\|$ for all $x \in H$. -/
def IsNormIncreasing (T : H →L[ℂ] H) : Prop :=
  ∀ x : H, ‖x‖ ≤ ‖T x‖

/-- Definitional equation for `IsNormIncreasing`. -/
theorem isNormIncreasing_def (T : H →L[ℂ] H) :
    IsNormIncreasing T = (∀ x : H, ‖x‖ ≤ ‖T x‖) := by
  rfl

@[simp]
theorem isNormIncreasing_iff {T : H →L[ℂ] H} :
    IsNormIncreasing T ↔ ∀ x : H, ‖x‖ ≤ ‖T x‖ := by
  rfl

/-- An operator `T` is **$m$-concave** if $(-1)^m \Delta_{m, T} = \mathrm{aglerDefect}_m(T) \le 0$,
i.e., `-(ContinuousLinearMap.aglerDefect m T)` is a positive operator. -/
def IsMConcave [CompleteSpace H] (m : ℕ) (T : H →L[ℂ] H) : Prop :=
  (-ContinuousLinearMap.aglerDefect m T).IsPositive

/-- Definitional equation for `IsMConcave`. -/
theorem isMConcave_def [CompleteSpace H] (m : ℕ) (T : H →L[ℂ] H) :
    IsMConcave m T = (-ContinuousLinearMap.aglerDefect m T).IsPositive := by
  rfl

@[simp]
theorem isMConcave_iff [CompleteSpace H] {m : ℕ} {T : H →L[ℂ] H} :
    IsMConcave m T ↔ (-ContinuousLinearMap.aglerDefect m T).IsPositive := by
  rfl

/-- Equivalent characterization of `IsMConcave` in terms of `deltaOp`. -/
theorem isMConcave_iff_deltaOp [CompleteSpace H] {m : ℕ} {T : H →L[ℂ] H} :
    IsMConcave m T ↔ (-(((-1 : ℂ) ^ m) • deltaOp m T)).IsPositive := by
  rw [isMConcave_iff, aglerDefect_eq_smul_deltaOp]

/-- An operator `T` is an **$m$-expansion** if $\Delta_{m, T} \le 0$, i.e.,
$-\Delta_{m, T}$ is a positive operator. -/
def IsMExpansion [CompleteSpace H] (m : ℕ) (T : H →L[ℂ] H) : Prop :=
  (-deltaOp m T).IsPositive

/-- Definitional equation for `IsMExpansion`. -/
theorem isMExpansion_def [CompleteSpace H] (m : ℕ) (T : H →L[ℂ] H) :
    IsMExpansion m T = (-deltaOp m T).IsPositive := by
  rfl

@[simp]
theorem isMExpansion_iff [CompleteSpace H] {m : ℕ} {T : H →L[ℂ] H} :
    IsMExpansion m T ↔ (-deltaOp m T).IsPositive := by
  rfl

end OperatorDefs

/-! ### Rootless directed trees -/

/-- A leafless, rootless directed tree $\mathcal{T} = (V, \mathcal{E})$ on a vertex type `V`,
encoded by its parent function `par : V → V` (with edge set $\mathcal{E} = \{(\mathrm{par}(v), v)
\mid v \in V\}$). -/
structure RootlessDirectedTree (V : Type*) where
  /-- The unique parent of each vertex. -/
  par : V → V
  /-- The vertex set is nonempty. -/
  nonempty : Nonempty V
  /-- Acyclicity: no vertex is a proper ancestor of itself. -/
  acyclic : ∀ (v : V) (n : ℕ), 0 < n → par^[n] v ≠ v
  /-- Connectedness: any two vertices share a common ancestor. -/
  connected : ∀ u v : V, ∃ m n : ℕ, par^[m] u = par^[n] v
  /-- Leaflessness: every vertex has at least one child. -/
  leafless : Function.Surjective par

namespace RootlessDirectedTree

variable {V : Type*} (T : RootlessDirectedTree V)

/-- The directed edge set $\mathcal{E} = \{(u, v) \in V \times V \mid \mathrm{par}(v) = u\}$. -/
def edges : Set (V × V) :=
  {e : V × V | T.par e.2 = e.1}

/-- Definitional equation for `edges`. -/
theorem edges_def : T.edges = {e : V × V | T.par e.2 = e.1} := by rfl

@[simp]
theorem mem_edges_iff {u v : V} : (u, v) ∈ T.edges ↔ T.par v = u := by rfl

/-- The $n$-th iterated parent $\mathrm{par}^{\langle n \rangle}(v)$. -/
def parIter (n : ℕ) (v : V) : V :=
  T.par^[n] v

/-- Definitional equation for `parIter`. -/
theorem parIter_def (n : ℕ) (v : V) : T.parIter n v = T.par^[n] v := by rfl

@[simp]
theorem parIter_zero (v : V) : T.parIter 0 v = v := by rfl

theorem parIter_one (v : V) : T.parIter 1 v = T.par v := by rfl

@[simp]
theorem parIter_succ (n : ℕ) (v : V) : T.parIter (n + 1) v = T.parIter n (T.par v) := by
  rw [parIter_def, Function.iterate_succ_apply, parIter_def]

theorem parIter_succ' (n : ℕ) (v : V) : T.parIter (n + 1) v = T.par (T.parIter n v) := by
  rw [parIter_def, Function.iterate_succ_apply', parIter_def]

theorem parIter_add (m n : ℕ) (v : V) : T.parIter (m + n) v = T.parIter m (T.parIter n v) := by
  rw [parIter_def, Function.iterate_add_apply, parIter_def, parIter_def]

/-- The set of children $\mathrm{Chi}(v) = \{w \in V \mid \mathrm{par}(w) = v\}$. -/
def chi (v : V) : Set V :=
  {w : V | T.par w = v}

/-- Definitional equation for `chi`. -/
theorem chi_def (v : V) : T.chi v = {w : V | T.par w = v} := by rfl

@[simp]
theorem mem_chi_iff {v w : V} : w ∈ T.chi v ↔ T.par w = v := by rfl

/-- The set of $n$-th generation descendants $\mathrm{Chi}^{\langle n \rangle}(v)$. -/
def chiIter (n : ℕ) (v : V) : Set V :=
  {w : V | T.parIter n w = v}

/-- Definitional equation for `chiIter`. -/
theorem chiIter_def (n : ℕ) (v : V) : T.chiIter n v = {w : V | T.parIter n w = v} := by rfl

@[simp]
theorem mem_chiIter_iff {n : ℕ} {v w : V} : w ∈ T.chiIter n v ↔ T.parIter n w = v := by rfl

@[simp]
theorem chiIter_zero (v : V) : T.chiIter 0 v = {v} := by
  ext w; simp

@[simp]
theorem chiIter_one (v : V) : T.chiIter 1 v = T.chi v := by
  ext w; simp

/-- Two vertices `u` and `v` belong to the same generation if $\mathrm{par}^{\langle n \rangle}(u)
= \mathrm{par}^{\langle n \rangle}(v)$ for some $n \in \mathbb{N}$. -/
def sameGen (u v : V) : Prop :=
  ∃ n : ℕ, T.parIter n u = T.parIter n v

/-- Definitional equation for `sameGen`. -/
theorem sameGen_def (u v : V) :
    T.sameGen u v = (∃ n : ℕ, T.parIter n u = T.parIter n v) := by
  rfl

@[simp]
theorem sameGen_iff {u v : V} :
    T.sameGen u v ↔ ∃ n : ℕ, T.parIter n u = T.parIter n v := by
  rfl

/-- The generation $\mathscr{G}_v$ of a vertex `v`. -/
def generation (v : V) : Set V :=
  {u : V | T.sameGen u v}

/-- Definitional equation for `generation`. -/
theorem generation_def (v : V) : T.generation v = {u : V | T.sameGen u v} := by rfl

@[simp]
theorem mem_generation_iff {u v : V} : u ∈ T.generation v ↔ T.sameGen u v := by rfl

/-- The $n$-th generation annulus $A(v, n)$ around `v`, equal to $\{v\}$ for $n = 0$ and
$\mathrm{Chi}^{\langle n \rangle}(\mathrm{par}^{\langle n \rangle}(v)) \setminus
\mathrm{Chi}^{\langle n - 1 \rangle}(\mathrm{par}^{\langle n - 1 \rangle}(v))$ for $n \ge 1$. -/
def annulus (v : V) : ℕ → Set V
  | 0 => {v}
  | n + 1 => T.chiIter (n + 1) (T.parIter (n + 1) v) \ T.chiIter n (T.parIter n v)

@[simp]
theorem annulus_zero (v : V) : T.annulus v 0 = {v} := by rfl

@[simp]
theorem annulus_succ (v : V) (n : ℕ) :
    T.annulus v (n + 1) =
      T.chiIter (n + 1) (T.parIter (n + 1) v) \ T.chiIter n (T.parIter n v) := by
  rfl

/-- A bi-infinite sequence `v : ℤ → V` is a **bilateral path** in `T` if
$\mathrm{par}(v_{m+1}) = v_m$ for every $m \in \mathbb{Z}$. -/
def IsBilateralPath (v : ℤ → V) : Prop :=
  ∀ m : ℤ, T.par (v (m + 1)) = v m

/-- Definitional equation for `IsBilateralPath`. -/
theorem isBilateralPath_def (v : ℤ → V) :
    T.IsBilateralPath v = (∀ m : ℤ, T.par (v (m + 1)) = v m) := by
  rfl

@[simp]
theorem isBilateralPath_iff {v : ℤ → V} :
    T.IsBilateralPath v ↔ ∀ m : ℤ, T.par (v (m + 1)) = v m := by
  rfl

end RootlessDirectedTree

/-! ### Weighted shifts on $\ell^2(V)$ -/

section WeightedShiftDefs

variable {V : Type*}

/-- The complex Hilbert space $\ell^2(V)$ of square-summable complex functions on `V`. -/
abbrev L2 (V : Type*) : Type _ :=
  lp (fun _ : V ↦ ℂ) 2

/-- The standard orthonormal basis vector $e_v \in \ell^2(V)$ supported at `v`. -/
def basisVec (v : V) : L2 V := by
  classical
  exact lp.single 2 v (1 : ℂ)

/-- Definitional equation for `basisVec`. -/
theorem basisVec_def [DecidableEq V] (v : V) :
    basisVec v = lp.single (E := fun _ : V ↦ ℂ) 2 v (1 : ℂ) := by
  ext w
  unfold basisVec
  simp only [lp.coeFn_single, Pi.single_apply]
  split_ifs <;> rfl

@[simp]
theorem basisVec_apply_self (v : V) :
    (basisVec v : V → ℂ) v = 1 := by
  classical
  rw [basisVec_def, lp.coeFn_single, Pi.single_eq_same]

theorem basisVec_apply_of_ne {v w : V} (h : w ≠ v) :
    (basisVec v : V → ℂ) w = 0 := by
  classical
  rw [basisVec_def, lp.coeFn_single, Pi.single_eq_of_ne h]

theorem basisVec_apply [DecidableEq V] (v w : V) :
    (basisVec v : V → ℂ) w = if w = v then 1 else 0 := by
  split_ifs with h
  · subst h; exact basisVec_apply_self w
  · exact basisVec_apply_of_ne h

@[simp]
theorem norm_basisVec (v : V) : ‖basisVec v‖ = 1 := by
  classical
  rw [basisVec_def, lp.norm_single (by norm_num), norm_one]

@[simp]
theorem inner_basisVec_left (v : V) (f : L2 V) :
    ⟪basisVec v, f⟫_ℂ = (f : V → ℂ) v := by
  classical
  rw [basisVec_def, lp.inner_single_left]
  simp

@[simp]
theorem inner_basisVec_right (v : V) (f : L2 V) :
    ⟪f, basisVec v⟫_ℂ = starRingEnd ℂ ((f : V → ℂ) v) := by
  classical
  rw [basisVec_def, lp.inner_single_right]
  simp

theorem inner_basisVec_basisVec [DecidableEq V] (u v : V) :
    ⟪basisVec u, basisVec v⟫_ℂ = if u = v then 1 else 0 := by
  rw [inner_basisVec_left, basisVec_apply]

/-- The $n$-fold weight product
$\lambda^{(n)}(v) := \prod_{j=0}^{n-1} \lambda(\mathrm{par}^{\langle j \rangle}(v))$. -/
def weightProd (T : RootlessDirectedTree V) (lam : V → ℝ) (n : ℕ) (v : V) : ℝ :=
  ∏ j ∈ Finset.range n, lam (T.parIter j v)

/-- Definitional equation for `weightProd`. -/
theorem weightProd_def (T : RootlessDirectedTree V) (lam : V → ℝ) (n : ℕ) (v : V) :
    weightProd T lam n v = ∏ j ∈ Finset.range n, lam (T.parIter j v) := by
  rfl

@[simp]
theorem weightProd_zero (T : RootlessDirectedTree V) (lam : V → ℝ) (v : V) :
    weightProd T lam 0 v = 1 := by
  simp [weightProd_def]

@[simp]
theorem weightProd_one (T : RootlessDirectedTree V) (lam : V → ℝ) (v : V) :
    weightProd T lam 1 v = lam v := by
  simp [weightProd_def]

theorem weightProd_succ (T : RootlessDirectedTree V) (lam : V → ℝ) (n : ℕ) (v : V) :
    weightProd T lam (n + 1) v = lam v * weightProd T lam n (T.par v) := by
  rw [weightProd_def, Finset.prod_range_succ']
  simp [weightProd_def, mul_comm]

theorem weightProd_succ' (T : RootlessDirectedTree V) (lam : V → ℝ) (n : ℕ) (v : V) :
    weightProd T lam (n + 1) v = weightProd T lam n v * lam (T.parIter n v) := by
  rw [weightProd_def, Finset.prod_range_succ, weightProd_def]

theorem weightProd_add (T : RootlessDirectedTree V) (lam : V → ℝ) (m n : ℕ) (v : V) :
    weightProd T lam (m + n) v =
      weightProd T lam m v * weightProd T lam n (T.parIter m v) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [← Nat.add_assoc, weightProd_succ', ih, weightProd_succ', mul_assoc,
      Nat.add_comm m n, T.parIter_add n m v]

theorem weightProd_pos {T : RootlessDirectedTree V} {lam : V → ℝ}
    (hpos : ∀ v : V, 0 < lam v) (n : ℕ) (v : V) :
    0 < weightProd T lam n v := by
  rw [weightProd_def]
  exact Finset.prod_pos fun j _ ↦ hpos _

/-- The extended nonnegative real quantity
$\alpha_{\boldsymbol{\lambda}}(v) := \sum_{n=0}^\infty \sum_{u \in A(v, n)}
(\lambda^{(n)}(u) / \lambda^{(n)}(v))^2 \in [0, \infty]$. -/
def alpha (T : RootlessDirectedTree V) (lam : V → ℝ) (v : V) : ℝ≥0∞ :=
  ∑' n : ℕ, ∑' u : T.annulus v n,
    ENNReal.ofReal ((weightProd T lam n u.1 / weightProd T lam n v) ^ 2)

/-- Definitional equation for `alpha`. -/
theorem alpha_def (T : RootlessDirectedTree V) (lam : V → ℝ) (v : V) :
    alpha T lam v =
      ∑' n : ℕ, ∑' u : T.annulus v n,
        ENNReal.ofReal ((weightProd T lam n u.1 / weightProd T lam n v) ^ 2) := by
  rfl

/-- `S` is the bounded **weighted shift** on the rootless directed tree `T` with positive weight
system `lam` if `lam v > 0` for all `v` and `(S f) v = lam v * f (T.par v)` for all `f ∈ ℓ²(V)`
and `v ∈ V`. -/
def IsWeightedShift (T : RootlessDirectedTree V) (lam : V → ℝ)
    (S : L2 V →L[ℂ] L2 V) : Prop :=
  (∀ v : V, 0 < lam v) ∧
    ∀ (f : L2 V) (v : V), (S f : V → ℂ) v = (lam v : ℂ) * (f : V → ℂ) (T.par v)

/-- Definitional equation for `IsWeightedShift`. -/
theorem isWeightedShift_def (T : RootlessDirectedTree V) (lam : V → ℝ)
    (S : L2 V →L[ℂ] L2 V) :
    IsWeightedShift T lam S =
      ((∀ v : V, 0 < lam v) ∧
        ∀ (f : L2 V) (v : V), (S f : V → ℂ) v = (lam v : ℂ) * (f : V → ℂ) (T.par v)) := by
  rfl

@[simp]
theorem isWeightedShift_iff {T : RootlessDirectedTree V} {lam : V → ℝ}
    {S : L2 V →L[ℂ] L2 V} :
    IsWeightedShift T lam S ↔
      (∀ v : V, 0 < lam v) ∧
        ∀ (f : L2 V) (v : V), (S f : V → ℂ) v = (lam v : ℂ) * (f : V → ℂ) (T.par v) := by
  rfl

/-- A weighted shift `S` on `T` is **balanced** if $\|S e_u\| = \|S e_v\|$ whenever `u` and `v`
belong to the same generation of `T`. -/
def IsBalanced (T : RootlessDirectedTree V) (S : L2 V →L[ℂ] L2 V) : Prop :=
  ∀ u v : V, T.sameGen u v → ‖S (basisVec u)‖ = ‖S (basisVec v)‖

/-- Definitional equation for `IsBalanced`. -/
theorem isBalanced_def (T : RootlessDirectedTree V) (S : L2 V →L[ℂ] L2 V) :
    IsBalanced T S = (∀ u v : V, T.sameGen u v → ‖S (basisVec u)‖ = ‖S (basisVec v)‖) := by
  rfl

@[simp]
theorem isBalanced_iff {T : RootlessDirectedTree V} {S : L2 V →L[ℂ] L2 V} :
    IsBalanced T S ↔ ∀ u v : V, T.sameGen u v → ‖S (basisVec u)‖ = ‖S (basisVec v)‖ := by
  rfl

/-- The Cauchy dual weights $\lambda'_v := \lambda_v / \|S e_{\mathrm{par}(v)}\|^2$ for a
left-invertible weighted shift `S` on `T`. -/
def cauchyDualWeights (T : RootlessDirectedTree V) (lam : V → ℝ)
    (S : L2 V →L[ℂ] L2 V) (v : V) : ℝ :=
  lam v / ‖S (basisVec (T.par v))‖ ^ 2

/-- Definitional equation for `cauchyDualWeights`. -/
theorem cauchyDualWeights_def (T : RootlessDirectedTree V) (lam : V → ℝ)
    (S : L2 V →L[ℂ] L2 V) (v : V) :
    cauchyDualWeights T lam S v = lam v / ‖S (basisVec (T.par v))‖ ^ 2 := by
  rfl

end WeightedShiftDefs

end Papers.arxiv_2501_01296
