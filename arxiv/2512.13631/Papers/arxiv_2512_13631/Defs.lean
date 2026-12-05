module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sicheng He, Hang Li, Kivanc Ekici, "Torus
   Time-Spectral Method for Quasi-Periodic Problems", arXiv:2512.13631 (v1),
   https://arxiv.org/abs/2512.13631. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Kronecker

import Mathlib.Analysis.Calculus.Deriv.Pi
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Core Definitions for the Torus Time-Spectral Method (TTSM)

This module formalizes the foundational definitions and basic algebraic identities from
Sections 2–6 of He, Li, and Ekici, *Torus Time-Spectral Method for Quasi-Periodic Problems*
(`arXiv:2512.13631v1`):

* Periodic and quasi-periodic torus lifting and invariance equations (Section 2,
  Eqs. `eq:periodic_invariance`, `eq:incommensurate`, `eq:torus_invariance`).
* Classical 1D Fourier spectral differentiation matrix `spectralDiffMatrix` (`eq:time-spectral-D`)
  and 1D time-spectral residual (Section 3).
* 2D TTSM nodal collocation residual `ttsmNodalResidual` (`eq:ts-collocation`), Kronecker-stacked
  operators `stackedDiff₁`, `stackedDiff₂` (`eq:stacked-operators`), stacked residual
  `ttsmResidual` (`eq:ts-residual`), sampling operator `sampleTorus`, nodal truncation error
  `nodalTruncationError`, linearized Jacobian operator `linearizedOp`, and $k$-torus extension
  (Sections 4–5).
* Trigonometric polynomial space on the 2-torus `torusTrigPolySubspace` (Section 5).
* Benchmark dynamical systems: forced linear oscillator (`eq:examp_1`), two-tone Duffing
  oscillator (`eq:duffing`, `eq:duffing_torus_rhs`), and first-order nonlinear Klein--Gordon
  torus lifting (`eq:kg`, `eq:kg_torus_rhs`) (Sections 2 and 6).
-/

namespace Papers.arxiv_2512_13631

open scoped Matrix Kronecker

noncomputable section

public section

/-! ### Section 2: Periodic and quasi-periodic dynamics -/

/-- A frequency vector `ω : Fin m → ℝ` is rationally independent (Eq. `eq:incommensurate`) if
the only integer linear relation `∑ j, k j * ω j = 0` is `k = 0`. -/
def RationallyIndependent {m : ℕ} (ω : Fin m → ℝ) : Prop :=
  ∀ k : Fin m → ℤ, (∑ j : Fin m, (k j : ℝ) * ω j) = 0 → k = 0

theorem rationallyIndependent_iff {m : ℕ} {ω : Fin m → ℝ} :
    RationallyIndependent ω ↔
      ∀ k : Fin m → ℤ, (∑ j : Fin m, (k j : ℝ) * ω j) = 0 → k = 0 := by
  rfl

/-- A function `q : ℝ → ℝ → E` is doubly `2π`-periodic in `(θ₁, θ₂)`. -/
def IsDoublyPeriodic {E : Type*} (q : ℝ → ℝ → E) : Prop :=
  (∀ θ₂, Function.Periodic (fun θ₁ ↦ q θ₁ θ₂) (2 * Real.pi)) ∧
  (∀ θ₁, Function.Periodic (fun θ₂ ↦ q θ₁ θ₂) (2 * Real.pi))

theorem isDoublyPeriodic_iff {E : Type*} {q : ℝ → ℝ → E} :
    IsDoublyPeriodic q ↔
      (∀ θ₂, Function.Periodic (fun θ₁ ↦ q θ₁ θ₂) (2 * Real.pi)) ∧
      (∀ θ₁, Function.Periodic (fun θ₂ ↦ q θ₁ θ₂) (2 * Real.pi)) := by
  rfl

/-- Continuous 1-torus invariance equation `ω * (dq/dθ)(θ) = f(q(θ), θ)`
(Eq. `eq:periodic_invariance`). -/
def SolvesPeriodicInvariance {n : ℕ} (ω : ℝ) (f : (Fin n → ℝ) → ℝ → (Fin n → ℝ))
    (q : ℝ → (Fin n → ℝ)) : Prop :=
  Function.Periodic q (2 * Real.pi) ∧
  Differentiable ℝ q ∧
  ∀ θ : ℝ, ω • deriv q θ = f (q θ) θ

theorem solvesPeriodicInvariance_iff {n : ℕ} {ω : ℝ}
    {f : (Fin n → ℝ) → ℝ → (Fin n → ℝ)} {q : ℝ → (Fin n → ℝ)} :
    SolvesPeriodicInvariance ω f q ↔
      Function.Periodic q (2 * Real.pi) ∧
      Differentiable ℝ q ∧
      ∀ θ : ℝ, ω • deriv q θ = f (q θ) θ := by
  rfl

/-- Continuous 2-torus invariance equation
`ω₁ * ∂_{θ₁} q(θ₁, θ₂) + ω₂ * ∂_{θ₂} q(θ₁, θ₂) = f(q(θ₁, θ₂), θ₁, θ₂)`
(Eq. `eq:torus_invariance`). -/
def SolvesTorusInvariance {n : ℕ} (ω₁ ω₂ : ℝ)
    (f : (Fin n → ℝ) → ℝ → ℝ → (Fin n → ℝ)) (q : ℝ → ℝ → (Fin n → ℝ)) : Prop :=
  IsDoublyPeriodic q ∧
  (∀ θ₁ θ₂ : ℝ, DifferentiableAt ℝ (Function.uncurry q) (θ₁, θ₂)) ∧
  ∀ θ₁ θ₂ : ℝ,
    ω₁ • deriv (fun s ↦ q s θ₂) θ₁ + ω₂ • deriv (fun s ↦ q θ₁ s) θ₂ =
      f (q θ₁ θ₂) θ₁ θ₂

theorem solvesTorusInvariance_iff {n : ℕ} {ω₁ ω₂ : ℝ}
    {f : (Fin n → ℝ) → ℝ → ℝ → (Fin n → ℝ)} {q : ℝ → ℝ → (Fin n → ℝ)} :
    SolvesTorusInvariance ω₁ ω₂ f q ↔
      IsDoublyPeriodic q ∧
      (∀ θ₁ θ₂ : ℝ, DifferentiableAt ℝ (Function.uncurry q) (θ₁, θ₂)) ∧
      ∀ θ₁ θ₂ : ℝ,
        ω₁ • deriv (fun s ↦ q s θ₂) θ₁ + ω₂ • deriv (fun s ↦ q θ₁ s) θ₂ =
          f (q θ₁ θ₂) θ₁ θ₂ := by
  rfl

/-- Periodic lifting (Section 2.1): if `q` solves the 1-torus invariance equation
`eq:periodic_invariance`, then `t ↦ q (ω * t)` solves the ODE `q'(t) = f (q(t), ω * t)`. -/
theorem periodic_invariance_to_ode {n : ℕ} {ω : ℝ}
    {f : (Fin n → ℝ) → ℝ → (Fin n → ℝ)} {q : ℝ → (Fin n → ℝ)}
    (hq : SolvesPeriodicInvariance ω f q) (t : ℝ) :
    HasDerivAt (fun s ↦ q (ω * s)) (f (q (ω * t)) (ω * t)) t := by
  obtain ⟨_, hdiff, hinv⟩ := hq
  have h1 : HasDerivAt q (deriv q (ω * t)) (ω * t) := (hdiff (ω * t)).hasDerivAt
  have h2 : HasDerivAt (fun s : ℝ ↦ ω * s) ω t := by
    simpa using (hasDerivAt_id t).const_mul ω
  have hcomp : HasDerivAt (fun s ↦ q (ω * s)) (ω • deriv q (ω * t)) t := by
    simpa [Function.comp_def] using h1.scomp t h2
  rwa [hinv (ω * t)] at hcomp

/-- Quasi-periodic lifting (Section 2.2): if `q` solves the 2-torus invariance equation
`eq:torus_invariance`, then `t ↦ q (ω₁ * t) (ω₂ * t)` solves the lifted ODE
`q'(t) = f (q(t), ω₁ * t, ω₂ * t)`. -/
theorem torus_invariance_to_ode {n : ℕ} {ω₁ ω₂ : ℝ}
    {f : (Fin n → ℝ) → ℝ → ℝ → (Fin n → ℝ)} {q : ℝ → ℝ → (Fin n → ℝ)}
    (hq : SolvesTorusInvariance ω₁ ω₂ f q) (t : ℝ) :
    HasDerivAt (fun s ↦ q (ω₁ * s) (ω₂ * s)) (f (q (ω₁ * t) (ω₂ * t)) (ω₁ * t) (ω₂ * t)) t := by
  obtain ⟨_, hdiff, hinv⟩ := hq
  set p : ℝ × ℝ := (ω₁ * t, ω₂ * t)
  have hF : HasFDerivAt (Function.uncurry q) (fderiv ℝ (Function.uncurry q) p) p :=
    (hdiff p.1 p.2).hasFDerivAt
  have hγ : HasDerivAt (fun s : ℝ ↦ (ω₁ * s, ω₂ * s)) (ω₁, ω₂) t := by
    refine HasDerivAt.prodMk ?_ ?_
    · simpa using (hasDerivAt_id t).const_mul ω₁
    · simpa using (hasDerivAt_id t).const_mul ω₂
  have hcomp : HasDerivAt (fun s ↦ q (ω₁ * s) (ω₂ * s))
      (fderiv ℝ (Function.uncurry q) p (ω₁, ω₂)) t := by
    simpa [Function.comp_def, Function.uncurry] using hF.comp_hasDerivAt t hγ
  have hd1 : deriv (fun s ↦ q s p.2) p.1 = fderiv ℝ (Function.uncurry q) p (1, 0) := by
    have h1 : HasDerivAt (fun s : ℝ ↦ (s, p.2)) (1, 0) p.1 :=
      (hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2)
    have hc : HasDerivAt (fun s ↦ q s p.2) (fderiv ℝ (Function.uncurry q) p (1, 0)) p.1 := by
      simpa [Function.comp_def, Function.uncurry] using hF.comp_hasDerivAt p.1 h1
    exact hc.deriv
  have hd2 : deriv (fun s ↦ q p.1 s) p.2 = fderiv ℝ (Function.uncurry q) p (0, 1) := by
    have h2 : HasDerivAt (fun s : ℝ ↦ (p.1, s)) (0, 1) p.2 :=
      (hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2)
    have hc : HasDerivAt (fun s ↦ q p.1 s) (fderiv ℝ (Function.uncurry q) p (0, 1)) p.2 := by
      simpa [Function.comp_def, Function.uncurry] using hF.comp_hasDerivAt p.2 h2
    exact hc.deriv
  have hlin : fderiv ℝ (Function.uncurry q) p (ω₁, ω₂) =
      ω₁ • deriv (fun s ↦ q s p.2) p.1 + ω₂ • deriv (fun s ↦ q p.1 s) p.2 := by
    rw [hd1, hd2, ← map_smul, ← map_smul, ← map_add]
    congr 1
    ext <;> simp
  rw [hlin, hinv p.1 p.2] at hcomp
  exact hcomp

/-! ### Section 3: Classical time-spectral method -/

/-- Equally spaced collocation angle `θ^{(i)} = 2π i / N` on `[0, 2π)`. -/
def collocNode (N : ℕ) (i : Fin N) : ℝ :=
  2 * Real.pi * (i.val : ℝ) / (N : ℝ)

theorem collocNode_def (N : ℕ) (i : Fin N) :
    collocNode N i = 2 * Real.pi * (i.val : ℝ) / (N : ℝ) := by
  rfl

@[simp]
theorem collocNode_zero {N : ℕ} [NeZero N] :
    collocNode N 0 = 0 := by
  simp [collocNode]

/-- Classical Fourier spectral differentiation matrix `D ∈ ℝ^{N × N}` (Eq. `eq:time-spectral-D`):
`D[j, k] = 0` for `j = k`, and `D[j, k] = (-1)^(j - k) / (2 * sin((j - k) * π / N))` for `j ≠ k`.
Note that this csc formula is exact on trigonometric polynomials of degree `≤ (N - 1) / 2` if and
only if `N` is odd. -/
def spectralDiffMatrix (N : ℕ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun j k ↦
    if j = k then 0
    else ((-1 : ℝ) ^ ((j.val : ℤ) - (k.val : ℤ))) /
      (2 * Real.sin ((((j.val : ℤ) - (k.val : ℤ)) : ℝ) * Real.pi / (N : ℝ)))

theorem spectralDiffMatrix_apply (N : ℕ) (j k : Fin N) :
    spectralDiffMatrix N j k =
      if j = k then 0
      else ((-1 : ℝ) ^ ((j.val : ℤ) - (k.val : ℤ))) /
        (2 * Real.sin ((((j.val : ℤ) - (k.val : ℤ)) : ℝ) * Real.pi / (N : ℝ))) := by
  rfl

@[simp]
theorem spectralDiffMatrix_diag (N : ℕ) (j : Fin N) :
    spectralDiffMatrix N j j = 0 := by
  simp [spectralDiffMatrix]

/-- `spectralDiffMatrix N` is skew-symmetric for every `N : ℕ`. -/
theorem spectralDiffMatrix_transpose (N : ℕ) :
    (spectralDiffMatrix N)ᵀ = -spectralDiffMatrix N := by
  ext j k
  simp only [Matrix.transpose_apply, Matrix.neg_apply, spectralDiffMatrix_apply]
  by_cases h : k = j
  · subst h; simp
  · have h' : j ≠ k := Ne.symm h
    simp only [h, h', ite_false]
    have hpow : (-1 : ℝ) ^ ((k.val : ℤ) - (j.val : ℤ)) =
        (-1 : ℝ) ^ ((j.val : ℤ) - (k.val : ℤ)) := by
      have hneg : (k.val : ℤ) - (j.val : ℤ) = -((j.val : ℤ) - (k.val : ℤ)) := by ring
      rw [hneg, zpow_neg]
      rcases Int.even_or_odd ((j.val : ℤ) - (k.val : ℤ)) with he | ho
      · simp [he.neg_one_zpow]
      · simp [ho.neg_one_zpow]
    have hsin : Real.sin ((((k.val : ℤ) - (j.val : ℤ)) : ℝ) * Real.pi / (N : ℝ)) =
        -Real.sin ((((j.val : ℤ) - (k.val : ℤ)) : ℝ) * Real.pi / (N : ℝ)) := by
      have : ((((k.val : ℤ) - (j.val : ℤ)) : ℝ) * Real.pi / (N : ℝ)) =
          -((((j.val : ℤ) - (k.val : ℤ)) : ℝ) * Real.pi / (N : ℝ)) := by push_cast; ring
      rw [this, Real.sin_neg]
    rw [hpow, hsin]
    ring

/-- Classical 1D time-spectral residual `r_TS(q) = ω (D ⊗ I_n) q - f(q, θ)` (Section 3). -/
def classicTsmResidual {N n : ℕ} (ω : ℝ) (f : (Fin n → ℝ) → ℝ → (Fin n → ℝ))
    (q : Fin N × Fin n → ℝ) : Fin N × Fin n → ℝ :=
  fun ia ↦
    ω * ((spectralDiffMatrix N ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℝ)).mulVec q ia) -
      f (fun a ↦ q (ia.1, a)) (collocNode N ia.1) ia.2

theorem classicTsmResidual_apply {N n : ℕ} (ω : ℝ) (f : (Fin n → ℝ) → ℝ → (Fin n → ℝ))
    (q : Fin N × Fin n → ℝ) (i : Fin N) (a : Fin n) :
    classicTsmResidual ω f q (i, a) =
      ω * ((spectralDiffMatrix N ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℝ)).mulVec q (i, a)) -
        f (fun b ↦ q (i, b)) (collocNode N i) a := by
  rfl

/-! ### Section 4: Torus Time-Spectral Method (TTSM) -/

/-- Stacked discrete state space `ℝ^N` with `N = n * n₁ * n₂`, indexed as `((m, ℓ), a)` matching
the column-major ordering `(0,0), (1,0), ..., (n₁-1, n₂-1)` of Eqs. (326–345). -/
abbrev StackedVec (n₁ n₂ n : ℕ) := (Fin n₂ × Fin n₁) × Fin n → ℝ

/-- Nodal 2D TTSM collocation residual `r_{ℓ,m}` (Eq. `eq:ts-collocation`). -/
def ttsmNodalResidual {n₁ n₂ n : ℕ} (ω₁ ω₂ : ℝ)
    (f : (Fin n → ℝ) → ℝ → ℝ → (Fin n → ℝ))
    (q : Fin n₁ → Fin n₂ → Fin n → ℝ) (l : Fin n₁) (m : Fin n₂) : Fin n → ℝ :=
  fun a ↦
    ω₁ * (∑ p : Fin n₁, spectralDiffMatrix n₁ l p * q p m a) +
    ω₂ * (∑ r : Fin n₂, spectralDiffMatrix n₂ m r * q l r a) -
    f (q l m) (collocNode n₁ l) (collocNode n₂ m) a

theorem ttsmNodalResidual_apply {n₁ n₂ n : ℕ} (ω₁ ω₂ : ℝ)
    (f : (Fin n → ℝ) → ℝ → ℝ → (Fin n → ℝ))
    (q : Fin n₁ → Fin n₂ → Fin n → ℝ) (l : Fin n₁) (m : Fin n₂) (a : Fin n) :
    ttsmNodalResidual ω₁ ω₂ f q l m a =
      ω₁ * (∑ p : Fin n₁, spectralDiffMatrix n₁ l p * q p m a) +
      ω₂ * (∑ r : Fin n₂, spectralDiffMatrix n₂ m r * q l r a) -
      f (q l m) (collocNode n₁ l) (collocNode n₂ m) a := by
  rfl

/-- Global stacked differentiation operator `𝓓₁ = (I_{n₂} ⊗ D₁) ⊗ I_n`
(Eq. `eq:stacked-operators`). -/
def stackedDiff₁ (n₁ n₂ n : ℕ) :
    Matrix ((Fin n₂ × Fin n₁) × Fin n) ((Fin n₂ × Fin n₁) × Fin n) ℝ :=
  ((1 : Matrix (Fin n₂) (Fin n₂) ℝ) ⊗ₖ spectralDiffMatrix n₁) ⊗ₖ
    (1 : Matrix (Fin n) (Fin n) ℝ)

/-- Global stacked differentiation operator `𝓓₂ = (D₂ ⊗ I_{n₁}) ⊗ I_n`
(Eq. `eq:stacked-operators`). -/
def stackedDiff₂ (n₁ n₂ n : ℕ) :
    Matrix ((Fin n₂ × Fin n₁) × Fin n) ((Fin n₂ × Fin n₁) × Fin n) ℝ :=
  (spectralDiffMatrix n₂ ⊗ₖ (1 : Matrix (Fin n₁) (Fin n₁) ℝ)) ⊗ₖ
    (1 : Matrix (Fin n) (Fin n) ℝ)

theorem stackedDiff₁_def (n₁ n₂ n : ℕ) :
    stackedDiff₁ n₁ n₂ n =
      ((1 : Matrix (Fin n₂) (Fin n₂) ℝ) ⊗ₖ spectralDiffMatrix n₁) ⊗ₖ
        (1 : Matrix (Fin n) (Fin n) ℝ) := by
  rfl

theorem stackedDiff₂_def (n₁ n₂ n : ℕ) :
    stackedDiff₂ n₁ n₂ n =
      (spectralDiffMatrix n₂ ⊗ₖ (1 : Matrix (Fin n₁) (Fin n₁) ℝ)) ⊗ₖ
        (1 : Matrix (Fin n) (Fin n) ℝ) := by
  rfl

/-- Action of `stackedDiff₁` on a stacked vector. -/
theorem stackedDiff₁_mulVec {n₁ n₂ n : ℕ} (q : StackedVec n₁ n₂ n)
    (m : Fin n₂) (l : Fin n₁) (a : Fin n) :
    (stackedDiff₁ n₁ n₂ n).mulVec q ((m, l), a) =
      ∑ p : Fin n₁, spectralDiffMatrix n₁ l p * q ((m, p), a) := by
  simp only [stackedDiff₁, Matrix.mulVec, dotProduct]
  rw [Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type, Matrix.kronecker_apply, Matrix.one_apply]
  simp only [ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true]

/-- Action of `stackedDiff₂` on a stacked vector. -/
theorem stackedDiff₂_mulVec {n₁ n₂ n : ℕ} (q : StackedVec n₁ n₂ n)
    (m : Fin n₂) (l : Fin n₁) (a : Fin n) :
    (stackedDiff₂ n₁ n₂ n).mulVec q ((m, l), a) =
      ∑ r : Fin n₂, spectralDiffMatrix n₂ m r * q ((r, l), a) := by
  simp only [stackedDiff₂, Matrix.mulVec, dotProduct]
  rw [Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type, Matrix.kronecker_apply, Matrix.one_apply]
  simp only [ite_mul, zero_mul, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true]

/-- Stacked forcing evaluation `f(q̂, θ)` at all collocation nodes. -/
def stackedForcing {n₁ n₂ n : ℕ} (f : (Fin n → ℝ) → ℝ → ℝ → (Fin n → ℝ))
    (q : StackedVec n₁ n₂ n) : StackedVec n₁ n₂ n :=
  fun idx ↦ f (fun b ↦ q (idx.1, b)) (collocNode n₁ idx.1.2) (collocNode n₂ idx.1.1) idx.2

@[simp]
theorem stackedForcing_apply {n₁ n₂ n : ℕ} (f : (Fin n → ℝ) → ℝ → ℝ → (Fin n → ℝ))
    (q : StackedVec n₁ n₂ n) (m : Fin n₂) (l : Fin n₁) (a : Fin n) :
    stackedForcing f q ((m, l), a) =
      f (fun b ↦ q ((m, l), b)) (collocNode n₁ l) (collocNode n₂ m) a := by
  rfl

/-- Global stacked TTSM residual `r_TTSM(q̂) = (ω₁ 𝓓₁ + ω₂ 𝓓₂) q̂ - f(q̂, θ)`
(Eqs. `eq:ts-residual`, `eq:ts-residual-compact`). -/
def ttsmResidual {n₁ n₂ n : ℕ} (ω₁ ω₂ : ℝ)
    (f : (Fin n → ℝ) → ℝ → ℝ → (Fin n → ℝ)) (q : StackedVec n₁ n₂ n) : StackedVec n₁ n₂ n :=
  (ω₁ • stackedDiff₁ n₁ n₂ n + ω₂ • stackedDiff₂ n₁ n₂ n).mulVec q - stackedForcing f q

theorem ttsmResidual_def {n₁ n₂ n : ℕ} (ω₁ ω₂ : ℝ)
    (f : (Fin n → ℝ) → ℝ → ℝ → (Fin n → ℝ)) (q : StackedVec n₁ n₂ n) :
    ttsmResidual ω₁ ω₂ f q =
      (ω₁ • stackedDiff₁ n₁ n₂ n + ω₂ • stackedDiff₂ n₁ n₂ n).mulVec q -
        stackedForcing f q := by
  rfl

/-- Equivalence between the stacked Kronecker residual (`eq:ts-residual`) and the nodal
collocation residual (`eq:ts-collocation`). -/
theorem ttsmResidual_eq_ttsmNodalResidual {n₁ n₂ n : ℕ} (ω₁ ω₂ : ℝ)
    (f : (Fin n → ℝ) → ℝ → ℝ → (Fin n → ℝ)) (q : StackedVec n₁ n₂ n)
    (m : Fin n₂) (l : Fin n₁) (a : Fin n) :
    ttsmResidual ω₁ ω₂ f q ((m, l), a) =
      ttsmNodalResidual ω₁ ω₂ f (fun p r b ↦ q ((r, p), b)) l m a := by
  simp only [ttsmResidual, Pi.sub_apply, Matrix.add_mulVec, Matrix.smul_mulVec,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul, stackedDiff₁_mulVec, stackedDiff₂_mulVec,
    stackedForcing_apply, ttsmNodalResidual_apply]

/-- Sampling operator `P : (ℝ → ℝ → ℝ^n) → StackedVec n₁ n₂ n` evaluating a torus function at
the `n₁ × n₂` collocation grid (Section 5, line 427). -/
def sampleTorus (n₁ n₂ : ℕ) {n : ℕ} (q : ℝ → ℝ → (Fin n → ℝ)) : StackedVec n₁ n₂ n :=
  fun idx ↦ q (collocNode n₁ idx.1.2) (collocNode n₂ idx.1.1) idx.2

@[simp]
theorem sampleTorus_apply (n₁ n₂ : ℕ) {n : ℕ} (q : ℝ → ℝ → (Fin n → ℝ))
    (m : Fin n₂) (l : Fin n₁) (a : Fin n) :
    sampleTorus n₁ n₂ q ((m, l), a) = q (collocNode n₁ l) (collocNode n₂ m) a := by
  rfl

/-- Nodal truncation error `t_{n₁, n₂} = (ω₁ 𝓓₁ + ω₂ 𝓓₂) v̂ - f(v̂, θ)` with `v̂ = P q⋆`
(Lemma 5.1, Eq. (443–445)). -/
def nodalTruncationError (n₁ n₂ : ℕ) {n : ℕ} (ω₁ ω₂ : ℝ)
    (f : (Fin n → ℝ) → ℝ → ℝ → (Fin n → ℝ)) (qStar : ℝ → ℝ → (Fin n → ℝ)) :
    StackedVec n₁ n₂ n :=
  ttsmResidual ω₁ ω₂ f (sampleTorus n₁ n₂ qStar)

theorem nodalTruncationError_def (n₁ n₂ : ℕ) {n : ℕ} (ω₁ ω₂ : ℝ)
    (f : (Fin n → ℝ) → ℝ → ℝ → (Fin n → ℝ)) (qStar : ℝ → ℝ → (Fin n → ℝ)) :
    nodalTruncationError n₁ n₂ ω₁ ω₂ f qStar =
      ttsmResidual ω₁ ω₂ f (sampleTorus n₁ n₂ qStar) := by
  rfl

/-- When `qStar` solves the continuous torus invariance equation, the nodal truncation error
depends purely on the 1D spectral differentiation errors along `θ₁` and `θ₂` at each node
(since `v̂ = P q⋆` cancels the forcing term identically at the nodes). -/
theorem nodalTruncationError_eq_diff_errors {n₁ n₂ n : ℕ} {ω₁ ω₂ : ℝ}
    {f : (Fin n → ℝ) → ℝ → ℝ → (Fin n → ℝ)} {qStar : ℝ → ℝ → (Fin n → ℝ)}
    (hq : SolvesTorusInvariance ω₁ ω₂ f qStar) (m : Fin n₂) (l : Fin n₁) (a : Fin n) :
    nodalTruncationError n₁ n₂ ω₁ ω₂ f qStar ((m, l), a) =
      ω₁ * ((∑ p : Fin n₁, spectralDiffMatrix n₁ l p *
          qStar (collocNode n₁ p) (collocNode n₂ m) a) -
          deriv (fun s ↦ qStar s (collocNode n₂ m)) (collocNode n₁ l) a) +
      ω₂ * ((∑ r : Fin n₂, spectralDiffMatrix n₂ m r *
          qStar (collocNode n₁ l) (collocNode n₂ r) a) -
          deriv (fun s ↦ qStar (collocNode n₁ l) s) (collocNode n₂ m) a) := by
  rw [nodalTruncationError_def, ttsmResidual_eq_ttsmNodalResidual, ttsmNodalResidual_apply]
  have hinv := congr_fun (hq.2.2 (collocNode n₁ l) (collocNode n₂ m)) a
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hinv
  simp only [sampleTorus_apply]
  rw [← hinv]
  ring

/-- Block-diagonal Jacobian matrix
`blkdiag { ∂_q f(q⋆(θ₁^{(ℓ)}, θ₂^{(m)}), θ₁^{(ℓ)}, θ₂^{(m)}) }` acting on `StackedVec n₁ n₂ n`
(Theorem 5.2, Eq. (505)). -/
def blockDiagJacobian (n₁ n₂ : ℕ) {n : ℕ}
    (df : (Fin n → ℝ) → ℝ → ℝ → Matrix (Fin n) (Fin n) ℝ)
    (qStar : ℝ → ℝ → (Fin n → ℝ)) :
    Matrix ((Fin n₂ × Fin n₁) × Fin n) ((Fin n₂ × Fin n₁) × Fin n) ℝ :=
  Matrix.of fun idx jdx ↦
    if idx.1 = jdx.1 then
      df (qStar (collocNode n₁ idx.1.2) (collocNode n₂ idx.1.1))
        (collocNode n₁ idx.1.2) (collocNode n₂ idx.1.1) idx.2 jdx.2
    else 0

theorem blockDiagJacobian_apply (n₁ n₂ : ℕ) {n : ℕ}
    (df : (Fin n → ℝ) → ℝ → ℝ → Matrix (Fin n) (Fin n) ℝ)
    (qStar : ℝ → ℝ → (Fin n → ℝ))
    (idx jdx : (Fin n₂ × Fin n₁) × Fin n) :
    blockDiagJacobian n₁ n₂ df qStar idx jdx =
      if idx.1 = jdx.1 then
        df (qStar (collocNode n₁ idx.1.2) (collocNode n₂ idx.1.1))
          (collocNode n₁ idx.1.2) (collocNode n₂ idx.1.1) idx.2 jdx.2
      else 0 := by
  rfl

theorem blockDiagJacobian_mulVec (n₁ n₂ : ℕ) {n : ℕ}
    (df : (Fin n → ℝ) → ℝ → ℝ → Matrix (Fin n) (Fin n) ℝ)
    (qStar : ℝ → ℝ → (Fin n → ℝ)) (z : StackedVec n₁ n₂ n)
    (m : Fin n₂) (l : Fin n₁) (a : Fin n) :
    (blockDiagJacobian n₁ n₂ df qStar).mulVec z ((m, l), a) =
      (df (qStar (collocNode n₁ l) (collocNode n₂ m))
        (collocNode n₁ l) (collocNode n₂ m)).mulVec (fun b ↦ z ((m, l), b)) a := by
  simp only [blockDiagJacobian, Matrix.mulVec, dotProduct, Matrix.of_apply]
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  simp only [ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

/-- Linearized TTSM operator `𝓙⋆ = ω₁ 𝓓₁ + ω₂ 𝓓₂ - blkdiag { ∂_q f(q⋆, θ) }`
(Theorem 5.2, Eq. (503–505)). -/
def linearizedOp (n₁ n₂ : ℕ) {n : ℕ} (ω₁ ω₂ : ℝ)
    (df : (Fin n → ℝ) → ℝ → ℝ → Matrix (Fin n) (Fin n) ℝ)
    (qStar : ℝ → ℝ → (Fin n → ℝ)) :
    Matrix ((Fin n₂ × Fin n₁) × Fin n) ((Fin n₂ × Fin n₁) × Fin n) ℝ :=
  ω₁ • stackedDiff₁ n₁ n₂ n + ω₂ • stackedDiff₂ n₁ n₂ n -
    blockDiagJacobian n₁ n₂ df qStar

theorem linearizedOp_def (n₁ n₂ : ℕ) {n : ℕ} (ω₁ ω₂ : ℝ)
    (df : (Fin n → ℝ) → ℝ → ℝ → Matrix (Fin n) (Fin n) ℝ)
    (qStar : ℝ → ℝ → (Fin n → ℝ)) :
    linearizedOp n₁ n₂ ω₁ ω₂ df qStar =
      ω₁ • stackedDiff₁ n₁ n₂ n + ω₂ • stackedDiff₂ n₁ n₂ n -
        blockDiagJacobian n₁ n₂ df qStar := by
  rfl

/-- Uniform inf--sup (stability) condition on `𝓙⋆` for odd grid sizes `≥ N₀`
(Theorem 5.2, Eq. (510–511)). -/
def UniformInfSupStable {n : ℕ} (ω₁ ω₂ : ℝ)
    (df : (Fin n → ℝ) → ℝ → ℝ → Matrix (Fin n) (Fin n) ℝ)
    (qStar : ℝ → ℝ → (Fin n → ℝ)) : Prop :=
  ∃ c₀ : ℝ, 0 < c₀ ∧ ∃ N₀ : ℕ, ∀ n₁ n₂ : ℕ, Odd n₁ → Odd n₂ → N₀ ≤ n₁ → N₀ ≤ n₂ →
    ∀ z : StackedVec n₁ n₂ n, c₀ * ‖z‖ ≤ ‖(linearizedOp n₁ n₂ ω₁ ω₂ df qStar).mulVec z‖

theorem uniformInfSupStable_iff {n : ℕ} {ω₁ ω₂ : ℝ}
    {df : (Fin n → ℝ) → ℝ → ℝ → Matrix (Fin n) (Fin n) ℝ}
    {qStar : ℝ → ℝ → (Fin n → ℝ)} :
    UniformInfSupStable ω₁ ω₂ df qStar ↔
      ∃ c₀ : ℝ, 0 < c₀ ∧ ∃ N₀ : ℕ, ∀ n₁ n₂ : ℕ, Odd n₁ → Odd n₂ → N₀ ≤ n₁ → N₀ ≤ n₂ →
        ∀ z : StackedVec n₁ n₂ n,
          c₀ * ‖z‖ ≤ ‖(linearizedOp n₁ n₂ ω₁ ω₂ df qStar).mulVec z‖ := by
  rfl

/-! ### Section 4.4: Extension to `k`-torus systems -/

/-- `k`-torus spectral differentiation operator in angular direction `j : Fin k`
(Section 4.4, Eq. (376–379)). -/
def kTorusDiffOp {k n : ℕ} (nTS : Fin k → ℕ) (j : Fin k)
    (q : ((i : Fin k) → Fin (nTS i)) → Fin n → ℝ)
    (idx : (i : Fin k) → Fin (nTS i)) (a : Fin n) : ℝ :=
  ∑ p : Fin (nTS j), spectralDiffMatrix (nTS j) (idx j) p * q (Function.update idx j p) a

theorem kTorusDiffOp_apply {k n : ℕ} (nTS : Fin k → ℕ) (j : Fin k)
    (q : ((i : Fin k) → Fin (nTS i)) → Fin n → ℝ)
    (idx : (i : Fin k) → Fin (nTS i)) (a : Fin n) :
    kTorusDiffOp nTS j q idx a =
      ∑ p : Fin (nTS j),
        spectralDiffMatrix (nTS j) (idx j) p * q (Function.update idx j p) a := by
  rfl

/-- `k`-torus collocation residual `r(q̂) = ∑_{j=1}^k ω_j 𝓓_j q̂ - f(q̂, θ)`
(Section 4.4, Eq. (376)). -/
def kTorusResidual {k n : ℕ} (nTS : Fin k → ℕ) (ω : Fin k → ℝ)
    (f : (Fin n → ℝ) → (Fin k → ℝ) → (Fin n → ℝ))
    (q : ((i : Fin k) → Fin (nTS i)) → Fin n → ℝ)
    (idx : (i : Fin k) → Fin (nTS i)) (a : Fin n) : ℝ :=
  (∑ j : Fin k, ω j * kTorusDiffOp nTS j q idx a) -
    f (q idx) (fun i ↦ collocNode (nTS i) (idx i)) a

theorem kTorusResidual_apply {k n : ℕ} (nTS : Fin k → ℕ) (ω : Fin k → ℝ)
    (f : (Fin n → ℝ) → (Fin k → ℝ) → (Fin n → ℝ))
    (q : ((i : Fin k) → Fin (nTS i)) → Fin n → ℝ)
    (idx : (i : Fin k) → Fin (nTS i)) (a : Fin n) :
    kTorusResidual nTS ω f q idx a =
      (∑ j : Fin k, ω j * kTorusDiffOp nTS j q idx a) -
        f (q idx) (fun i ↦ collocNode (nTS i) (idx i)) a := by
  rfl

/-- Helper pairing `(l, m) : Fin n₁ × Fin n₂` into a dependent `Fin 2` index. -/
def fin2GridIndex {n₁ n₂ : ℕ} (l : Fin n₁) (m : Fin n₂) : (i : Fin 2) → Fin (![n₁, n₂] i)
  | ⟨0, _⟩ => l
  | ⟨1, _⟩ => m

/-- Specialization of the `k`-torus residual (`k = 2`) reproduces `ttsmNodalResidual`. -/
theorem kTorusResidual_two_eq_ttsmNodalResidual {n₁ n₂ n : ℕ} (ω₁ ω₂ : ℝ)
    (f : (Fin n → ℝ) → ℝ → ℝ → (Fin n → ℝ))
    (q : Fin n₁ → Fin n₂ → Fin n → ℝ) (l : Fin n₁) (m : Fin n₂) (a : Fin n) :
    kTorusResidual ![n₁, n₂] ![ω₁, ω₂] (fun y θ ↦ f y (θ 0) (θ 1))
      (fun idx ↦ q (idx 0) (idx 1)) (fin2GridIndex l m) a =
      ttsmNodalResidual ω₁ ω₂ f q l m a := by
  simp only [kTorusResidual, kTorusDiffOp, ttsmNodalResidual_apply, Fin.sum_univ_two,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  rfl

/-! ### Section 5: Trigonometric polynomial space on `𝕋²` -/

/-- Canonical cutoff wavenumber `K_j = (n_j - 1) / 2` (Eq. (425)). -/
def cutoffMode (N : ℕ) : ℕ := (N - 1) / 2

theorem cutoffMode_def (N : ℕ) : cutoffMode N = (N - 1) / 2 := by
  rfl

@[simp]
theorem cutoffMode_two_mul_add_one (K : ℕ) : cutoffMode (2 * K + 1) = K := by
  simp [cutoffMode]

/-- Space `𝕋_{n₁, n₂}` of complex-valued trigonometric polynomials on
`AddCircle (2π) × AddCircle (2π)` with wavenumbers `|k₁| ≤ K₁, |k₂| ≤ K₂`
(Eqs. (423–425)). -/
def torusTrigPolySubspace (n₁ n₂ : ℕ) :
    Submodule ℂ (AddCircle (2 * Real.pi) × AddCircle (2 * Real.pi) → ℂ) :=
  Submodule.span ℂ
    { g | ∃ (k₁ k₂ : ℤ), |k₁| ≤ (cutoffMode n₁ : ℤ) ∧ |k₂| ≤ (cutoffMode n₂ : ℤ) ∧
        g = fun p ↦ fourier (T := 2 * Real.pi) k₁ p.1 * fourier (T := 2 * Real.pi) k₂ p.2 }

theorem torusTrigPolySubspace_def (n₁ n₂ : ℕ) :
    torusTrigPolySubspace n₁ n₂ = Submodule.span ℂ
      { g | ∃ (k₁ k₂ : ℤ), |k₁| ≤ (cutoffMode n₁ : ℤ) ∧ |k₂| ≤ (cutoffMode n₂ : ℤ) ∧
          g = fun p ↦ fourier (T := 2 * Real.pi) k₁ p.1 * fourier (T := 2 * Real.pi) k₂ p.2 } := by
  rfl

/-! ### Sections 2 & 6: Benchmark systems and exact torus liftings -/

/-- Forced linear oscillator torus solution (Eqs. `eq:example_torus`, `eq:examp_1`, (568)):
`q(θ₁, θ₂) = 1/ω₁ - (1/ω₁) cos θ₁ + (1/ω₂) sin θ₂`. -/
def forcedOscillatorTorusSol (ω₁ ω₂ : ℝ) (θ₁ θ₂ : ℝ) : Fin 1 → ℝ :=
  fun _ ↦ (1 / ω₁) - (1 / ω₁) * Real.cos θ₁ + (1 / ω₂) * Real.sin θ₂

@[simp]
theorem forcedOscillatorTorusSol_apply (ω₁ ω₂ θ₁ θ₂ : ℝ) (i : Fin 1) :
    forcedOscillatorTorusSol ω₁ ω₂ θ₁ θ₂ i =
      (1 / ω₁) - (1 / ω₁) * Real.cos θ₁ + (1 / ω₂) * Real.sin θ₂ := by
  rfl

/-- Forced linear oscillator forcing `f(q, θ₁, θ₂) = sin θ₁ + cos θ₂`
(Eqs. `eq:example_torus`, `eq:examp_1`). -/
def forcedOscillatorForcing : (Fin 1 → ℝ) → ℝ → ℝ → (Fin 1 → ℝ) :=
  fun _ θ₁ θ₂ _ ↦ Real.sin θ₁ + Real.cos θ₂

@[simp]
theorem forcedOscillatorForcing_apply (q : Fin 1 → ℝ) (θ₁ θ₂ : ℝ) (i : Fin 1) :
    forcedOscillatorForcing q θ₁ θ₂ i = Real.sin θ₁ + Real.cos θ₂ := by
  rfl

/-- The analytic formula `eq:examp_1` / Eq. (568) solves the 2-torus invariance equation
`eq:example_torus` for all nonzero frequencies `ω₁, ω₂ ≠ 0`. -/
theorem forcedOscillatorTorusSol_solves_invariance {ω₁ ω₂ : ℝ} (h₁ : ω₁ ≠ 0) (h₂ : ω₂ ≠ 0) :
    SolvesTorusInvariance ω₁ ω₂ forcedOscillatorForcing (forcedOscillatorTorusSol ω₁ ω₂) := by
  refine ⟨⟨fun θ₂ θ₁ ↦ ?_, fun θ₁ θ₂ ↦ ?_⟩, fun θ₁ θ₂ ↦ ?_, fun θ₁ θ₂ ↦ ?_⟩
  · ext _; simp [forcedOscillatorTorusSol, Real.cos_add_two_pi]
  · ext _; simp [forcedOscillatorTorusSol, Real.sin_add_two_pi]
  · refine differentiableAt_pi.mpr fun _ ↦ ?_
    have hfst : DifferentiableAt ℝ (fun p : ℝ × ℝ ↦ p.1) (θ₁, θ₂) := differentiableAt_fst
    have hsnd : DifferentiableAt ℝ (fun p : ℝ × ℝ ↦ p.2) (θ₁, θ₂) := differentiableAt_snd
    exact ((differentiableAt_const _).sub
      ((differentiableAt_const _).mul (Real.differentiableAt_cos.comp _ hfst))).add
      ((differentiableAt_const _).mul (Real.differentiableAt_sin.comp _ hsnd))
  · ext i
    have hd1 : HasDerivAt (fun s ↦ forcedOscillatorTorusSol ω₁ ω₂ s θ₂)
        (fun _ ↦ (1 / ω₁) * Real.sin θ₁) θ₁ := by
      refine hasDerivAt_pi.mpr fun _ ↦ ?_
      have hc := ((Real.hasDerivAt_cos θ₁).const_mul (1 / ω₁)).const_sub (1 / ω₁)
      have hadd := hc.add_const ((1 / ω₂) * Real.sin θ₂)
      simpa [forcedOscillatorTorusSol] using hadd
    have hd2 : HasDerivAt (fun s ↦ forcedOscillatorTorusSol ω₁ ω₂ θ₁ s)
        (fun _ ↦ (1 / ω₂) * Real.cos θ₂) θ₂ := by
      refine hasDerivAt_pi.mpr fun _ ↦ ?_
      have hs := ((Real.hasDerivAt_sin θ₂).const_mul (1 / ω₂)).const_add
        ((1 / ω₁) - (1 / ω₁) * Real.cos θ₁)
      simpa [forcedOscillatorTorusSol] using hs
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hd1.deriv, hd2.deriv,
      forcedOscillatorForcing]
    field_simp [h₁, h₂]

/-- Two-tone Duffing oscillator first-order torus RHS (Section 6.2, Eq. `eq:duffing_torus_rhs`). -/
def duffingForcing (δ β α f₁ f₂ : ℝ) : (Fin 2 → ℝ) → ℝ → ℝ → (Fin 2 → ℝ) :=
  fun y θ₁ θ₂ ↦
    ![y 1, -δ * y 1 - β * y 0 - α * (y 0) ^ 3 + f₁ * Real.cos θ₁ + f₂ * Real.cos θ₂]

/-- If `q` solves the first-order Duffing torus invariance equation `eq:duffing_torus_rhs`,
then `u(t) = q(ω₁ t, ω₂ t) 0` solves the second-order Duffing ODE `eq:duffing`. -/
theorem duffing_invariance_to_ode {δ β α f₁ f₂ ω₁ ω₂ : ℝ} {q : ℝ → ℝ → (Fin 2 → ℝ)}
    (hq : SolvesTorusInvariance ω₁ ω₂ (duffingForcing δ β α f₁ f₂) q) (t : ℝ) :
    HasDerivAt (fun s ↦ q (ω₁ * s) (ω₂ * s) 0) (q (ω₁ * t) (ω₂ * t) 1) t ∧
    HasDerivAt (fun s ↦ q (ω₁ * s) (ω₂ * s) 1)
      (-δ * q (ω₁ * t) (ω₂ * t) 1 - β * q (ω₁ * t) (ω₂ * t) 0 -
        α * (q (ω₁ * t) (ω₂ * t) 0) ^ 3 +
        f₁ * Real.cos (ω₁ * t) + f₂ * Real.cos (ω₂ * t)) t := by
  have hode := torus_invariance_to_ode hq t
  have h0 := (hasDerivAt_pi.mp hode) 0
  have h1 := (hasDerivAt_pi.mp hode) 1
  exact ⟨by simpa [duffingForcing] using h0, by simpa [duffingForcing] using h1⟩

/-- Spatially semi-discretized nonlinear Klein--Gordon first-order torus RHS
(Section 6.3, Eq. `eq:kg_torus_rhs`), parameterized by the spatial second-difference matrix `L`
and spatial forcing amplitudes `g_x i = g * sin(x_i)`. -/
def kleinGordonForcing {nx : ℕ} (L : Matrix (Fin nx) (Fin nx) ℝ)
    (ε γ : ℝ) (gx : Fin nx → ℝ) :
    (Fin (2 * nx) → ℝ) → ℝ → ℝ → (Fin (2 * nx) → ℝ) :=
  fun y θ₁ θ₂ idx ↦
    if h : idx.val < nx then
      y ⟨idx.val + nx, by omega⟩
    else
      let i : Fin nx := ⟨idx.val - nx, by omega⟩
      let u : Fin nx → ℝ := fun j ↦ y ⟨j.val, by omega⟩
      let v : Fin nx → ℝ := fun j ↦ y ⟨j.val + nx, by omega⟩
      L.mulVec u i - u i - ε * (u i) ^ 3 - γ * v i +
        gx i * (Real.cos θ₁ + Real.cos θ₂)

/-- If `q` solves the Klein--Gordon torus invariance equation `eq:kg_torus_rhs`, then along
`(ω₁ t, ω₂ t)` each spatial node satisfies the coupled first-order system `eq:kg_first_order`. -/
theorem kleinGordon_invariance_to_ode {nx : ℕ} {L : Matrix (Fin nx) (Fin nx) ℝ}
    {ε γ ω₁ ω₂ : ℝ} {gx : Fin nx → ℝ} {q : ℝ → ℝ → (Fin (2 * nx) → ℝ)}
    (hq : SolvesTorusInvariance ω₁ ω₂ (kleinGordonForcing L ε γ gx) q) (t : ℝ) (i : Fin nx) :
    HasDerivAt (fun s ↦ q (ω₁ * s) (ω₂ * s) ⟨i.val, by omega⟩)
      (q (ω₁ * t) (ω₂ * t) ⟨i.val + nx, by omega⟩) t ∧
    HasDerivAt (fun s ↦ q (ω₁ * s) (ω₂ * s) ⟨i.val + nx, by omega⟩)
      (L.mulVec (fun j ↦ q (ω₁ * t) (ω₂ * t) ⟨j.val, by omega⟩) i -
        q (ω₁ * t) (ω₂ * t) ⟨i.val, by omega⟩ -
        ε * (q (ω₁ * t) (ω₂ * t) ⟨i.val, by omega⟩) ^ 3 -
        γ * q (ω₁ * t) (ω₂ * t) ⟨i.val + nx, by omega⟩ +
        gx i * (Real.cos (ω₁ * t) + Real.cos (ω₂ * t))) t := by
  have hode := torus_invariance_to_ode hq t
  have h0 := (hasDerivAt_pi.mp hode) ⟨i.val, by omega⟩
  have h1 := (hasDerivAt_pi.mp hode) ⟨i.val + nx, by omega⟩
  refine ⟨?_, ?_⟩
  · simpa [kleinGordonForcing, i.isLt] using h0
  · have hnot : ¬ (i.val + nx < nx) := by omega
    have hsub : i.val + nx - nx = i.val := Nat.add_sub_cancel i.val nx
    simpa [kleinGordonForcing, hnot, hsub] using h1

end

end

end Papers.arxiv_2512_13631
