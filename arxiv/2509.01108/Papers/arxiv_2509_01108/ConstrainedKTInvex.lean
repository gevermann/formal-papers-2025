module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Vsevolod I. Ivanov,
"Multiobjective Programming and Weighting Scalar Problem", arXiv:2509.01108 (v1),
https://arxiv.org/abs/2509.01108. Original paper copyright (c) 2025 Vsevolod I. Ivanov,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original author is implied. See Papers/arxiv-2509.01108/README.md.
-/

public import PaperLib.Optimization.Multiobjective.KuhnTucker
public import Papers.arxiv_2509_01108.Preliminaries

import PaperLib.Optimization.FirstOrder.ConvexGradient
import PaperLib.Optimization.IntegerProgramming.Basic
import PaperLib.Optimization.IntegerProgramming.Motzkin
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.FDeriv.Pow

/-!
# Weighting Scalar Problem and Kuhn–Tucker Stationary Points

This module formalizes Section 4 (*Weighting scalar problem and Kuhn-Tucker stationary points*) of
Vsevolod I. Ivanov, *"Multiobjective Programming and Weighting Scalar Problem"*,
`arXiv:2509.01108v1`:

1. **Inequality-constrained setup, Jacobian stationarity, and Kuhn–Tucker necessity**: reusing
   `Multiobjective.ineqFeasibleSet`, `Multiobjective.activeIneqSet`,
   `Multiobjective.HasKuhnTuckerCQ`, and `Multiobjective.IsKuhnTuckerTriple`, we establish
   Jacobian-matrix and active-gradient characterizations of `IsKuhnTuckerTriple`, prove
   `kuhn_tucker_theorem`, define `IsKTStationaryPoint`, and prove unconstrained (`m = 0`)
   collapse to `IsVectorCriticalPoint`.
2. **KT-invex and strictly KT-invex problems (`IsKTInvex`, `IsStrictlyKTInvex`)**: Definitions 6
   and 7 over open sets `X ⊆ EuclideanSpace ℝ (Fin s)` with Fréchet-differentiable objectives and
   constraints, pointwise feasible-pair kernel characterizations, Fréchet-derivative forms,
   `IsStrictlyKTInvex.isKTInvex`, unconstrained `m = 0` reductions, and componentwise (strict)
   convexity sufficiency (`isKTInvex_of_convexOn`, `isStrictlyKTInvex_of_strictConvexOn`).
3. **Equivalences with the weighting scalar problem `(P_λ)`**: Theorem 3 (`\label{th4}`),
   Proposition 4 (`\label{th3.5}`), Theorem 4 (`\label{th5}`), and clarified Theorem 3.6.
4. **Non-convex multi-dimensional (`s = 2, n = 2, m = 2`) witnesses**: an explicit non-convex
   strictly KT-invex constrained problem on `EuclideanSpace ℝ (Fin 2)` with active and inactive
   nonlinear constraints jointly inhabiting `HasKuhnTuckerCQ`, `IsStrictlyKTInvex`, `IsKTInvex`,
   `IsKTStationaryPoint`, `IsKuhnTuckerTriple` (`mu 0 = 4 > 0`), and `IsUniqueWeightingGlobalSol`,
   plus a witness separating `IsKTInvex` from `IsStrictlyKTInvex`.

## Main declarations (in `namespace Papers.«arxiv-2509.01108»`)

- `isKuhnTuckerTriple_iff_jacobianMatrix`, `isKuhnTuckerTriple_iff_active_gradient_pos`,
  `kuhn_tucker_theorem`, `IsKTStationaryPoint`,
  `isKuhnTuckerTriple_iff_isVectorCriticalPoint_of_isEmpty`,
  `isKTStationaryPoint_iff_exists_isVectorCriticalPoint_of_isEmpty`.
- `IsKTInvex`, `isKTInvex_iff_forall_exists`, `isKTInvex_iff_fderiv`, `isKTInvex_of_convexOn`,
  `isKTInvex_of_isEmpty_iff`.
- `IsStrictlyKTInvex`, `isStrictlyKTInvex_iff_forall_exists`, `isStrictlyKTInvex_iff_fderiv`,
  `IsStrictlyKTInvex.isKTInvex`, `isStrictlyKTInvex_of_strictConvexOn`,
  `isStrictlyKTInvex_of_isEmpty_iff`.
- `IsStrictlyKTInvex.isUniqueWeightingGlobalSol_of_isKuhnTuckerTriple`,
  `forall_isKuhnTuckerTriple_isUniqueWeightingGlobalSol_iff_isStrictlyKTInvex`,
  `forall_isKTStationaryPoint_isUniqueWeightingGlobalSol_iff_isStrictlyKTInvex`,
  `IsKTInvex.isWeightingGlobalSol_of_isKuhnTuckerTriple`,
  `forall_isKuhnTuckerTriple_isWeightingGlobalSol_iff_isKTInvex`,
  `forall_isKTStationaryPoint_isWeightingGlobalSol_iff_isKTInvex`,
  `forall_isKuhnTuckerTriple_isWeaklyEfficient_and_isWeightingGlobalSol_iff_isKTInvex`.
- `exists_nonconvex_strictlyKTInvex_constrained_witness_fin2`,
  `exists_isKTInvex_not_isStrictlyKTInvex_fin2`.

## Source correspondence

Corresponds to `ScalarizationMultiobjective.tex` (`arXiv:2509.01108v1`), Section 4:
- Feasible set `S`, active set `I(x)`, Equations (`\label{KT-1}`, `\label{KT-2}`):
  `ineqFeasibleSet`, `activeIneqSet`, `IsKuhnTuckerTriple`,
  `isKuhnTuckerTriple_iff_jacobianMatrix`, `isKuhnTuckerTriple_iff_active_gradient_pos`.
- Kuhn-Tucker Theorem (`\begin{KT}`): `kuhn_tucker_theorem`.
- Definition 5 (Kuhn-Tucker stationary point): `IsKTStationaryPoint`.
- Definition 6 (`\label{df7}`, KT-invex): `IsKTInvex`, `isKTInvex_iff_forall_exists`,
  `isKTInvex_iff_fderiv`, `isKTInvex_of_convexOn`, `isKTInvex_of_isEmpty_iff`.
- Quoted Theorem 3.6 (`\begin{th3.6}`):
  `forall_isKuhnTuckerTriple_isWeaklyEfficient_and_isWeightingGlobalSol_iff_isKTInvex`.
- Definition 7 (strictly KT-invex): `IsStrictlyKTInvex`, `isStrictlyKTInvex_iff_forall_exists`,
  `isStrictlyKTInvex_iff_fderiv`, `IsStrictlyKTInvex.isKTInvex`,
  `isStrictlyKTInvex_of_strictConvexOn`.
- Theorem 3 (`\label{th4}`):
  `forall_isKTStationaryPoint_isUniqueWeightingGlobalSol_iff_isStrictlyKTInvex`,
  `forall_isKuhnTuckerTriple_isUniqueWeightingGlobalSol_iff_isStrictlyKTInvex`.
- Proposition 4 (`\label{th3.5}`): `IsKTInvex.isWeightingGlobalSol_of_isKuhnTuckerTriple`.
- Theorem 4 (`\label{th5}`): `forall_isKTStationaryPoint_isWeightingGlobalSol_iff_isKTInvex`,
  `forall_isKuhnTuckerTriple_isWeightingGlobalSol_iff_isKTInvex`.
-/

@[expose] public section

namespace Papers.arxiv_2509_01108

open Multiobjective Filter Set PaperLib.Optimization.FirstOrder
open scoped Topology BigOperators Gradient Matrix RealInnerProductSpace ContDiff

/-! ### 1. Kuhn–Tucker Stationarity, Jacobian Bridges, and Necessity on `EuclideanSpace` -/

section KuhnTuckerStationarity

variable {s n m : ℕ}

private lemma vecMul_add_vecMul_jacobianMatrix_eq_zero_iff_sum_fderiv
    (f : EuclideanSpace ℝ (Fin s) → Fin n → ℝ) (g : EuclideanSpace ℝ (Fin s) → Fin m → ℝ)
    (x : EuclideanSpace ℝ (Fin s)) (lam : Fin n → ℝ) (mu : Fin m → ℝ) :
    lam ᵥ* jacobianMatrix f x + mu ᵥ* jacobianMatrix g x = 0 ↔
      (∑ i, lam i • fderiv ℝ (fun y ↦ f y i) x) +
        (∑ j, mu j • fderiv ℝ (fun y ↦ g y j) x) = 0 := by
  constructor
  · intro h; ext η
    have h1 := vecMul_jacobianMatrix_dotProduct_ofLp f x η lam
    have h2 := vecMul_jacobianMatrix_dotProduct_ofLp g x η mu
    have hsum : (lam ᵥ* jacobianMatrix f x + mu ᵥ* jacobianMatrix g x) ⬝ᵥ η.ofLp = 0 := by
      rw [h, zero_dotProduct]
    rw [add_dotProduct, h1, h2] at hsum
    simpa [dotProduct, add_apply, sum_apply, smul_apply, smul_eq_mul] using hsum
  · intro h; ext k
    have hk := DFunLike.congr_fun h (EuclideanSpace.single k 1)
    simpa [Matrix.vecMul, dotProduct, add_apply, sum_apply, smul_apply, smul_eq_mul] using hk

/-- Jacobian-matrix characterization of `Multiobjective.IsKuhnTuckerTriple` on
`EuclideanSpace ℝ (Fin s)` using semi-positivity `0 < lam`, `0 ≤ mu`, complementary slackness, and
`lam ᵥ* jacobianMatrix f x + mu ᵥ* jacobianMatrix g x = 0`. -/
theorem isKuhnTuckerTriple_iff_jacobianMatrix {X : Set (EuclideanSpace ℝ (Fin s))}
    {f : EuclideanSpace ℝ (Fin s) → Fin n → ℝ} {g : EuclideanSpace ℝ (Fin s) → Fin m → ℝ}
    {x : EuclideanSpace ℝ (Fin s)} {lam : Fin n → ℝ} {mu : Fin m → ℝ} :
    IsKuhnTuckerTriple X f g x lam mu ↔
      x ∈ ineqFeasibleSet X g ∧ 0 < lam ∧ 0 ≤ mu ∧ (∀ j, mu j * g x j = 0) ∧
        lam ᵥ* jacobianMatrix f x + mu ᵥ* jacobianMatrix g x = 0 := by
  rw [isKuhnTuckerTriple_iff, pos_iff_nonneg_and_ne_zero,
    vecMul_add_vecMul_jacobianMatrix_eq_zero_iff_sum_fderiv]
  simp only [Pi.le_def, Pi.zero_apply, and_assoc]

/-- Active-constraint gradient characterization of `Multiobjective.IsKuhnTuckerTriple` on
`EuclideanSpace ℝ (Fin s)` matching `0 < lam`, `0 ≤ mu`, `mu j * g x j = 0`, and
`(∑ i, lam i • ∇ (fun y ↦ f y i) x) +
(∑ j ∈ Finset.univ.filter (fun j ↦ g x j = 0), mu j • ∇ (fun y ↦ g y j) x) = 0`. -/
theorem isKuhnTuckerTriple_iff_active_gradient_pos {X : Set (EuclideanSpace ℝ (Fin s))}
    {f : EuclideanSpace ℝ (Fin s) → Fin n → ℝ} {g : EuclideanSpace ℝ (Fin s) → Fin m → ℝ}
    {x : EuclideanSpace ℝ (Fin s)} [DecidablePred fun j : Fin m ↦ g x j = 0]
    {lam : Fin n → ℝ} {mu : Fin m → ℝ} :
    IsKuhnTuckerTriple X f g x lam mu ↔
      x ∈ ineqFeasibleSet X g ∧ 0 < lam ∧ 0 ≤ mu ∧ (∀ j, mu j * g x j = 0) ∧
        (∑ i, lam i • ∇ (fun y ↦ f y i) x) +
          (∑ j ∈ Finset.univ.filter (fun j ↦ g x j = 0), mu j • ∇ (fun y ↦ g y j) x) = 0 := by
  rw [isKuhnTuckerTriple_iff_gradient_active_sum, pos_iff_nonneg_and_ne_zero]
  simp only [Pi.le_def, Pi.zero_apply, and_assoc]

/-- **Kuhn–Tucker Theorem**: if `X` is open, `f` is Fréchet differentiable on `X`, `xBar` is
locally weakly Pareto efficient on `ineqFeasibleSet X g`, and `HasKuhnTuckerCQ X g xBar` holds,
then there exist multipliers `0 < lam` and `0 ≤ mu` satisfying complementary slackness and
active-constraint gradient stationarity at `xBar`. -/
theorem kuhn_tucker_theorem [NeZero n] {X : Set (EuclideanSpace ℝ (Fin s))}
    {f : EuclideanSpace ℝ (Fin s) → Fin n → ℝ} {g : EuclideanSpace ℝ (Fin s) → Fin m → ℝ}
    {xBar : EuclideanSpace ℝ (Fin s)} [DecidablePred fun j : Fin m ↦ g xBar j = 0]
    (hX : IsOpen X) (hf : DifferentiableOn ℝ f X)
    (hmin : IsLocallyWeaklyEfficient (ineqFeasibleSet X g) f xBar)
    (hcq : HasKuhnTuckerCQ X g xBar) :
    ∃ (lam : Fin n → ℝ) (mu : Fin m → ℝ), 0 < lam ∧ 0 ≤ mu ∧ (∀ j, mu j * g xBar j = 0) ∧
      (∑ i, lam i • ∇ (fun x ↦ f x i) xBar) +
        (∑ j ∈ Finset.univ.filter (fun j ↦ g xBar j = 0), mu j • ∇ (fun x ↦ g x j) xBar) = 0 := by
  have hdiff := differentiableAt_pi.mp (hf.differentiableAt (hX.mem_nhds hmin.mem.1))
  obtain ⟨lam, mu, -, hkt⟩ :=
    exists_isKuhnTuckerTriple_of_isLocallyWeaklyEfficient_hasKuhnTuckerCQ hmin hdiff hcq
  obtain ⟨_, hlam_pos, hmu_nn, hcompl, hstat⟩ :=
    isKuhnTuckerTriple_iff_active_gradient_pos.mp hkt
  exact ⟨lam, mu, hlam_pos, hmu_nn, hcompl, hstat⟩

/-- A feasible point `x` is a **Kuhn–Tucker stationary point** (KT point) for `(X, f, g)` if there
exist multipliers `lam : Fin n → ℝ` and `mu : Fin m → ℝ` forming a multiobjective Kuhn–Tucker
triple `IsKuhnTuckerTriple X f g x lam mu`. -/
def IsKTStationaryPoint (X : Set (EuclideanSpace ℝ (Fin s)))
    (f : EuclideanSpace ℝ (Fin s) → Fin n → ℝ) (g : EuclideanSpace ℝ (Fin s) → Fin m → ℝ)
    (x : EuclideanSpace ℝ (Fin s)) : Prop :=
  ∃ (lam : Fin n → ℝ) (mu : Fin m → ℝ), IsKuhnTuckerTriple X f g x lam mu

/-- Definitional equality for `Multiobjective.IsKTStationaryPoint`. -/
theorem isKTStationaryPoint_def (X : Set (EuclideanSpace ℝ (Fin s)))
    (f : EuclideanSpace ℝ (Fin s) → Fin n → ℝ) (g : EuclideanSpace ℝ (Fin s) → Fin m → ℝ)
    (x : EuclideanSpace ℝ (Fin s)) :
    IsKTStationaryPoint X f g x =
      (∃ (lam : Fin n → ℝ) (mu : Fin m → ℝ), IsKuhnTuckerTriple X f g x lam mu) := rfl

@[simp, grind =]
theorem isKTStationaryPoint_iff {X : Set (EuclideanSpace ℝ (Fin s))}
    {f : EuclideanSpace ℝ (Fin s) → Fin n → ℝ} {g : EuclideanSpace ℝ (Fin s) → Fin m → ℝ}
    {x : EuclideanSpace ℝ (Fin s)} :
    IsKTStationaryPoint X f g x ↔
      ∃ (lam : Fin n → ℝ) (mu : Fin m → ℝ), IsKuhnTuckerTriple X f g x lam mu := Iff.rfl

/-- Every Kuhn–Tucker triple `(x, lam, mu)` witnesses `IsKTStationaryPoint X f g x`. -/
theorem IsKuhnTuckerTriple.isKTStationaryPoint {X : Set (EuclideanSpace ℝ (Fin s))}
    {f : EuclideanSpace ℝ (Fin s) → Fin n → ℝ} {g : EuclideanSpace ℝ (Fin s) → Fin m → ℝ}
    {x : EuclideanSpace ℝ (Fin s)} {lam : Fin n → ℝ} {mu : Fin m → ℝ}
    (h : IsKuhnTuckerTriple X f g x lam mu) : IsKTStationaryPoint X f g x := ⟨lam, mu, h⟩

/-- Every Kuhn–Tucker stationary point belongs to `ineqFeasibleSet X g`. -/
theorem IsKTStationaryPoint.mem_ineqFeasibleSet {X : Set (EuclideanSpace ℝ (Fin s))}
    {f : EuclideanSpace ℝ (Fin s) → Fin n → ℝ} {g : EuclideanSpace ℝ (Fin s) → Fin m → ℝ}
    {x : EuclideanSpace ℝ (Fin s)} (h : IsKTStationaryPoint X f g x) :
    x ∈ ineqFeasibleSet X g := by obtain ⟨_, _, hkt⟩ := h; exact hkt.mem_ineqFeasibleSet

/-- When `[IsEmpty (Fin m)]` (`m = 0`), `IsKuhnTuckerTriple` collapses to `IsVectorCriticalPoint`.
-/
theorem isKuhnTuckerTriple_iff_isVectorCriticalPoint_of_isEmpty [IsEmpty (Fin m)]
    {X : Set (EuclideanSpace ℝ (Fin s))} {f : EuclideanSpace ℝ (Fin s) → Fin n → ℝ}
    {g : EuclideanSpace ℝ (Fin s) → Fin m → ℝ} {x : EuclideanSpace ℝ (Fin s)}
    {lam : Fin n → ℝ} {mu : Fin m → ℝ} :
    IsKuhnTuckerTriple X f g x lam mu ↔ IsVectorCriticalPoint X f x lam := by
  rw [isKuhnTuckerTriple_iff, isVectorCriticalPoint_iff_fderiv]
  have hfeas : x ∈ ineqFeasibleSet X g ↔ x ∈ X :=
    ⟨fun h ↦ h.1, fun hx ↦ ⟨hx, fun j ↦ IsEmpty.elim ‹IsEmpty (Fin m)› j⟩⟩
  have hmu0 : ∑ j : Fin m, mu j • fderiv ℝ (fun y ↦ g y j) x = 0 := by simp
  rw [hfeas, hmu0, add_zero]; simp only [Pi.le_def, Pi.zero_apply]
  exact ⟨fun ⟨hx, hlam, hne, _, _, hstat⟩ ↦ ⟨hx, hlam, hne, hstat⟩,
    fun ⟨hx, hlam, hne, hstat⟩ ↦ ⟨hx, hlam, hne,
      fun j ↦ IsEmpty.elim ‹IsEmpty (Fin m)› j, fun j ↦ IsEmpty.elim ‹IsEmpty (Fin m)› j, hstat⟩⟩

/-- When `[IsEmpty (Fin m)]`, `IsKTStationaryPoint X f g x` is equivalent to
`∃ lam, IsVectorCriticalPoint X f x lam`. -/
theorem isKTStationaryPoint_iff_exists_isVectorCriticalPoint_of_isEmpty [IsEmpty (Fin m)]
    {X : Set (EuclideanSpace ℝ (Fin s))} {f : EuclideanSpace ℝ (Fin s) → Fin n → ℝ}
    {g : EuclideanSpace ℝ (Fin s) → Fin m → ℝ} {x : EuclideanSpace ℝ (Fin s)} :
    IsKTStationaryPoint X f g x ↔ ∃ lam : Fin n → ℝ, IsVectorCriticalPoint X f x lam := by
  rw [isKTStationaryPoint_iff]
  exact exists_congr fun _ ↦
    ⟨fun ⟨mu, h⟩ ↦ (isKuhnTuckerTriple_iff_isVectorCriticalPoint_of_isEmpty (mu := mu)).mp h,
      fun h ↦ ⟨IsEmpty.elim ‹IsEmpty (Fin m)›,
        isKuhnTuckerTriple_iff_isVectorCriticalPoint_of_isEmpty.mpr h⟩⟩
end KuhnTuckerStationarity

/-! ### 2. KT-Invex and Strictly KT-Invex Multiobjective Problems -/

section KTInvexDefinitions

variable {s n m : ℕ}

/-- An inequality-constrained multiobjective problem `(X, f, g)` is **KT-invex** if `X` is open,
`f` and `g` are Fréchet differentiable on `X`, and there exists a kernel map
`η : EuclideanSpace ℝ (Fin s) → EuclideanSpace ℝ (Fin s) → EuclideanSpace ℝ (Fin s)` such that for
all feasible `x, y ∈ X` (`g x ≤ 0`, `g y ≤ 0`), `jacobianMatrix f x *ᵥ (η x y).ofLp ≤ f y - f x`
and `⟪∇ (fun z ↦ g z j) x, η x y⟫ ≤ 0` for every active constraint `j ∈ activeIneqSet g x`. -/
def IsKTInvex (X : Set (EuclideanSpace ℝ (Fin s))) (f : EuclideanSpace ℝ (Fin s) → Fin n → ℝ)
    (g : EuclideanSpace ℝ (Fin s) → Fin m → ℝ) : Prop :=
  IsOpen X ∧ DifferentiableOn ℝ f X ∧ DifferentiableOn ℝ g X ∧
    ∃ η : EuclideanSpace ℝ (Fin s) → EuclideanSpace ℝ (Fin s) → EuclideanSpace ℝ (Fin s),
      ∀ x ∈ X, ∀ y ∈ X, g x ≤ 0 → g y ≤ 0 →
        jacobianMatrix f x *ᵥ (η x y).ofLp ≤ f y - f x ∧
          ∀ j ∈ activeIneqSet g x, ⟪∇ (fun z ↦ g z j) x, η x y⟫ ≤ 0

/-- Definitional equality for `Multiobjective.IsKTInvex`. -/
theorem isKTInvex_def (X : Set (EuclideanSpace ℝ (Fin s)))
    (f : EuclideanSpace ℝ (Fin s) → Fin n → ℝ) (g : EuclideanSpace ℝ (Fin s) → Fin m → ℝ) :
    IsKTInvex X f g =
      (IsOpen X ∧ DifferentiableOn ℝ f X ∧ DifferentiableOn ℝ g X ∧
        ∃ η : EuclideanSpace ℝ (Fin s) → EuclideanSpace ℝ (Fin s) → EuclideanSpace ℝ (Fin s),
          ∀ x ∈ X, ∀ y ∈ X, g x ≤ 0 → g y ≤ 0 →
            jacobianMatrix f x *ᵥ (η x y).ofLp ≤ f y - f x ∧
              ∀ j ∈ activeIneqSet g x, ⟪∇ (fun z ↦ g z j) x, η x y⟫ ≤ 0) := rfl

@[simp, grind =]
theorem isKTInvex_iff {X : Set (EuclideanSpace ℝ (Fin s))}
    {f : EuclideanSpace ℝ (Fin s) → Fin n → ℝ} {g : EuclideanSpace ℝ (Fin s) → Fin m → ℝ} :
    IsKTInvex X f g ↔
      IsOpen X ∧ DifferentiableOn ℝ f X ∧ DifferentiableOn ℝ g X ∧
        ∃ η : EuclideanSpace ℝ (Fin s) → EuclideanSpace ℝ (Fin s) → EuclideanSpace ℝ (Fin s),
          ∀ x ∈ X, ∀ y ∈ X, g x ≤ 0 → g y ≤ 0 →
            jacobianMatrix f x *ᵥ (η x y).ofLp ≤ f y - f x ∧
              ∀ j ∈ activeIneqSet g x, ⟪∇ (fun z ↦ g z j) x, η x y⟫ ≤ 0 := Iff.rfl

/-- Open-domain projection `IsOpen X` for `IsKTInvex`. -/
theorem IsKTInvex.isOpen {X : Set (EuclideanSpace ℝ (Fin s))}
    {f : EuclideanSpace ℝ (Fin s) → Fin n → ℝ} {g : EuclideanSpace ℝ (Fin s) → Fin m → ℝ}
    (h : IsKTInvex X f g) : IsOpen X := h.1
/-- Objective differentiability projection `DifferentiableOn ℝ f X` for `IsKTInvex`. -/
theorem IsKTInvex.differentiableOn_obj {X : Set (EuclideanSpace ℝ (Fin s))}
    {f : EuclideanSpace ℝ (Fin s) → Fin n → ℝ} {g : EuclideanSpace ℝ (Fin s) → Fin m → ℝ}
    (h : IsKTInvex X f g) : DifferentiableOn ℝ f X := h.2.1
/-- Constraint differentiability projection `DifferentiableOn ℝ g X` for `IsKTInvex`. -/
theorem IsKTInvex.differentiableOn_con {X : Set (EuclideanSpace ℝ (Fin s))}
    {f : EuclideanSpace ℝ (Fin s) → Fin n → ℝ} {g : EuclideanSpace ℝ (Fin s) → Fin m → ℝ}
    (h : IsKTInvex X f g) : DifferentiableOn ℝ g X := h.2.2.1
/-- Kernel-existence projection for `IsKTInvex`. -/
theorem IsKTInvex.exists_kernel {X : Set (EuclideanSpace ℝ (Fin s))}
    {f : EuclideanSpace ℝ (Fin s) → Fin n → ℝ} {g : EuclideanSpace ℝ (Fin s) → Fin m → ℝ}
    (h : IsKTInvex X f g) :
    ∃ η : EuclideanSpace ℝ (Fin s) → EuclideanSpace ℝ (Fin s) → EuclideanSpace ℝ (Fin s),
      ∀ x ∈ X, ∀ y ∈ X, g x ≤ 0 → g y ≤ 0 →
        jacobianMatrix f x *ᵥ (η x y).ofLp ≤ f y - f x ∧
          ∀ j ∈ activeIneqSet g x, ⟪∇ (fun z ↦ g z j) x, η x y⟫ ≤ 0 := h.2.2.2

/-- Pointwise feasible-pair characterization of `IsKTInvex` quantifying `∃ η` inside
`∀ x ∈ ineqFeasibleSet X g, ∀ y ∈ ineqFeasibleSet X g`. -/
theorem isKTInvex_iff_forall_exists {X : Set (EuclideanSpace ℝ (Fin s))}
    {f : EuclideanSpace ℝ (Fin s) → Fin n → ℝ} {g : EuclideanSpace ℝ (Fin s) → Fin m → ℝ} :
    IsKTInvex X f g ↔
      IsOpen X ∧ DifferentiableOn ℝ f X ∧ DifferentiableOn ℝ g X ∧
        ∀ x ∈ ineqFeasibleSet X g, ∀ y ∈ ineqFeasibleSet X g,
          ∃ η : EuclideanSpace ℝ (Fin s),
            jacobianMatrix f x *ᵥ η.ofLp ≤ f y - f x ∧
              ∀ j ∈ activeIneqSet g x, ⟪∇ (fun z ↦ g z j) x, η⟫ ≤ 0 := by
  classical
  rw [isKTInvex_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦ ⟨?_, ?_⟩
  · rintro ⟨η, hη⟩ x hx y hy; exact ⟨η x y, hη x hx.1 y hy.1 hx.2 hy.2⟩
  · intro hall
    let η : EuclideanSpace ℝ (Fin s) → EuclideanSpace ℝ (Fin s) → EuclideanSpace ℝ (Fin s) :=
      fun x y ↦ if h : x ∈ ineqFeasibleSet X g ∧ y ∈ ineqFeasibleSet X g then
        (hall x h.1 y h.2).choose else 0
    refine ⟨η, fun x hx y hy hgx hgy ↦ ?_⟩
    have hmem : x ∈ ineqFeasibleSet X g ∧ y ∈ ineqFeasibleSet X g := ⟨⟨hx, hgx⟩, ⟨hy, hgy⟩⟩
    have hη_eq : η x y = (hall x hmem.1 y hmem.2).choose := dite_eq_left hmem
    rw [hη_eq]; exact (hall x hmem.1 y hmem.2).choose_spec

/-- Fréchet-derivative characterization of `IsKTInvex`. -/
theorem isKTInvex_iff_fderiv {X : Set (EuclideanSpace ℝ (Fin s))}
    {f : EuclideanSpace ℝ (Fin s) → Fin n → ℝ} {g : EuclideanSpace ℝ (Fin s) → Fin m → ℝ} :
    IsKTInvex X f g ↔
      IsOpen X ∧ DifferentiableOn ℝ f X ∧ DifferentiableOn ℝ g X ∧
        ∃ η : EuclideanSpace ℝ (Fin s) → EuclideanSpace ℝ (Fin s) → EuclideanSpace ℝ (Fin s),
          ∀ x ∈ X, ∀ y ∈ X, g x ≤ 0 → g y ≤ 0 →
            (∀ i, fderiv ℝ (fun z ↦ f z i) x (η x y) ≤ f y i - f x i) ∧
              ∀ j ∈ activeIneqSet g x, fderiv ℝ (fun z ↦ g z j) x (η x y) ≤ 0 := by
  rw [isKTInvex_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
    exists_congr fun η ↦ forall₂_congr fun x _ ↦ forall₂_congr fun y _ ↦
      imp_congr_right fun _ ↦ imp_congr_right fun _ ↦ and_congr ?_ (forall₂_congr fun j _ ↦ ?_)
  · simp [Pi.le_def]
  · rw [← toDual_gradient (𝕜 := ℝ) (f := fun z ↦ g z j) (x := x),
      InnerProductSpace.toDual_apply_apply]

/-- **Convexity sufficiency for KT-invexity**: if `X` is convex and open, `f` and `g` are Fréchet
differentiable on `X`, and every coordinate `f · i` and `g · j` is convex on `X`, then `(X, f, g)`
is KT-invex with linear kernel `η(x, y) = y - x`. -/
theorem isKTInvex_of_convexOn {X : Set (EuclideanSpace ℝ (Fin s))}
    {f : EuclideanSpace ℝ (Fin s) → Fin n → ℝ} {g : EuclideanSpace ℝ (Fin s) → Fin m → ℝ}
    (hX_open : IsOpen X) (hX_conv : Convex ℝ X)
    (hf_diff : DifferentiableOn ℝ f X) (hg_diff : DifferentiableOn ℝ g X)
    (hf_conv : ∀ i, ConvexOn ℝ X (fun x ↦ f x i))
    (hg_conv : ∀ j, ConvexOn ℝ X (fun x ↦ g x j)) :
    IsKTInvex X f g := by
  refine isKTInvex_iff.mpr ⟨hX_open, hf_diff, hg_diff, fun x y ↦ y - x,
    fun x hx y hy _ hgy ↦ ⟨fun i ↦ ?_, fun j hj ↦ ?_⟩⟩
  · have hgrad_i : ∀ z ∈ X, HasGradientAt (fun w ↦ f w i) (∇ (fun w ↦ f w i) z) z := fun z hz ↦
      ((differentiableAt_pi.mp (hf_diff.differentiableAt (hX_open.mem_nhds hz))) i).hasGradientAt
    have htan := (convexOn_iff_tangent_le_of_hasGradientAt hX_conv hgrad_i).mp (hf_conv i) x hx y hy
    rw [jacobianMatrix_mulVec_ofLp_eq_inner_gradient]
    linarith [Pi.sub_apply (f y) (f x) i]
  · have hgrad_j : ∀ z ∈ X, HasGradientAt (fun w ↦ g w j) (∇ (fun w ↦ g w j) z) z := fun z hz ↦
      ((differentiableAt_pi.mp (hg_diff.differentiableAt (hX_open.mem_nhds hz))) j).hasGradientAt
    have htan := (convexOn_iff_tangent_le_of_hasGradientAt hX_conv hgrad_j).mp (hg_conv j) x hx y hy
    have hgx0 : g x j = 0 := mem_activeIneqSet_iff.mp hj
    have hgy_le : g y j ≤ 0 := hgy j
    linarith

/-- Unconstrained (`[IsEmpty (Fin m)]`) characterization of `IsKTInvex`: `g` is automatically
differentiable and active-constraint conditions hold vacuously, reducing `IsKTInvex X f g` to open
domain, differentiability of `f`, and the unconstrained invex inequality
`jacobianMatrix f x *ᵥ (η x y).ofLp ≤ f y - f x`. -/
theorem isKTInvex_of_isEmpty_iff [IsEmpty (Fin m)] {X : Set (EuclideanSpace ℝ (Fin s))}
    {f : EuclideanSpace ℝ (Fin s) → Fin n → ℝ} {g : EuclideanSpace ℝ (Fin s) → Fin m → ℝ} :
    IsKTInvex X f g ↔
      IsOpen X ∧ DifferentiableOn ℝ f X ∧
        ∃ η : EuclideanSpace ℝ (Fin s) → EuclideanSpace ℝ (Fin s) → EuclideanSpace ℝ (Fin s),
          ∀ x ∈ X, ∀ y ∈ X, jacobianMatrix f x *ᵥ (η x y).ofLp ≤ f y - f x := by
  have hg_diff : DifferentiableOn ℝ g X :=
    differentiableOn_pi.mpr fun j ↦ IsEmpty.elim ‹IsEmpty (Fin m)› j
  have hle : ∀ z, g z ≤ 0 := fun _ j ↦ IsEmpty.elim ‹IsEmpty (Fin m)› j
  rw [isKTInvex_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ⟨?_, ?_⟩
  · rintro ⟨_, η, hη⟩; exact ⟨η, fun x hx y hy ↦ (hη x hx y hy (hle x) (hle y)).1⟩
  · rintro ⟨η, hη⟩
    exact ⟨hg_diff, η, fun x hx y hy _ _ ↦
      ⟨hη x hx y hy, fun j ↦ IsEmpty.elim ‹IsEmpty (Fin m)› j⟩⟩

/-- An inequality-constrained multiobjective problem `(X, f, g)` is **strictly KT-invex** if `X` is
open, `f` and `g` are Fréchet differentiable on `X`, and there exists a kernel map
`η : EuclideanSpace ℝ (Fin s) → EuclideanSpace ℝ (Fin s) → EuclideanSpace ℝ (Fin s)` such that for
all distinct feasible points `x, y ∈ X` (`y ≠ x`, `g x ≤ 0`, `g y ≤ 0`),
`StronglyDominates (jacobianMatrix f x *ᵥ (η x y).ofLp) (f y - f x)` and
`⟪∇ (fun z ↦ g z j) x, η x y⟫ ≤ 0` for every active constraint `j ∈ activeIneqSet g x`. -/
def IsStrictlyKTInvex (X : Set (EuclideanSpace ℝ (Fin s)))
    (f : EuclideanSpace ℝ (Fin s) → Fin n → ℝ) (g : EuclideanSpace ℝ (Fin s) → Fin m → ℝ) : Prop :=
  IsOpen X ∧ DifferentiableOn ℝ f X ∧ DifferentiableOn ℝ g X ∧
    ∃ η : EuclideanSpace ℝ (Fin s) → EuclideanSpace ℝ (Fin s) → EuclideanSpace ℝ (Fin s),
      ∀ x ∈ X, ∀ y ∈ X, y ≠ x → g x ≤ 0 → g y ≤ 0 →
        StronglyDominates (jacobianMatrix f x *ᵥ (η x y).ofLp) (f y - f x) ∧
          ∀ j ∈ activeIneqSet g x, ⟪∇ (fun z ↦ g z j) x, η x y⟫ ≤ 0

/-- Definitional equality for `Multiobjective.IsStrictlyKTInvex`. -/
theorem isStrictlyKTInvex_def (X : Set (EuclideanSpace ℝ (Fin s)))
    (f : EuclideanSpace ℝ (Fin s) → Fin n → ℝ) (g : EuclideanSpace ℝ (Fin s) → Fin m → ℝ) :
    IsStrictlyKTInvex X f g =
      (IsOpen X ∧ DifferentiableOn ℝ f X ∧ DifferentiableOn ℝ g X ∧
        ∃ η : EuclideanSpace ℝ (Fin s) → EuclideanSpace ℝ (Fin s) → EuclideanSpace ℝ (Fin s),
          ∀ x ∈ X, ∀ y ∈ X, y ≠ x → g x ≤ 0 → g y ≤ 0 →
            StronglyDominates (jacobianMatrix f x *ᵥ (η x y).ofLp) (f y - f x) ∧
              ∀ j ∈ activeIneqSet g x, ⟪∇ (fun z ↦ g z j) x, η x y⟫ ≤ 0) := rfl

@[simp, grind =]
theorem isStrictlyKTInvex_iff {X : Set (EuclideanSpace ℝ (Fin s))}
    {f : EuclideanSpace ℝ (Fin s) → Fin n → ℝ} {g : EuclideanSpace ℝ (Fin s) → Fin m → ℝ} :
    IsStrictlyKTInvex X f g ↔
      IsOpen X ∧ DifferentiableOn ℝ f X ∧ DifferentiableOn ℝ g X ∧
        ∃ η : EuclideanSpace ℝ (Fin s) → EuclideanSpace ℝ (Fin s) → EuclideanSpace ℝ (Fin s),
          ∀ x ∈ X, ∀ y ∈ X, y ≠ x → g x ≤ 0 → g y ≤ 0 →
            StronglyDominates (jacobianMatrix f x *ᵥ (η x y).ofLp) (f y - f x) ∧
              ∀ j ∈ activeIneqSet g x, ⟪∇ (fun z ↦ g z j) x, η x y⟫ ≤ 0 := Iff.rfl

/-- Pointwise distinct-feasible-pair characterization of `IsStrictlyKTInvex`. -/
theorem isStrictlyKTInvex_iff_forall_exists {X : Set (EuclideanSpace ℝ (Fin s))}
    {f : EuclideanSpace ℝ (Fin s) → Fin n → ℝ} {g : EuclideanSpace ℝ (Fin s) → Fin m → ℝ} :
    IsStrictlyKTInvex X f g ↔
      IsOpen X ∧ DifferentiableOn ℝ f X ∧ DifferentiableOn ℝ g X ∧
        ∀ x ∈ ineqFeasibleSet X g, ∀ y ∈ ineqFeasibleSet X g, y ≠ x →
          ∃ η : EuclideanSpace ℝ (Fin s),
            StronglyDominates (jacobianMatrix f x *ᵥ η.ofLp) (f y - f x) ∧
              ∀ j ∈ activeIneqSet g x, ⟪∇ (fun z ↦ g z j) x, η⟫ ≤ 0 := by
  classical
  rw [isStrictlyKTInvex_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦ ⟨?_, ?_⟩
  · rintro ⟨η, hη⟩ x hx y hy hne; exact ⟨η x y, hη x hx.1 y hy.1 hne hx.2 hy.2⟩
  · intro hall
    let η : EuclideanSpace ℝ (Fin s) → EuclideanSpace ℝ (Fin s) → EuclideanSpace ℝ (Fin s) :=
      fun x y ↦ if h : x ∈ ineqFeasibleSet X g ∧ y ∈ ineqFeasibleSet X g ∧ y ≠ x then
        (hall x h.1 y h.2.1 h.2.2).choose else 0
    refine ⟨η, fun x hx y hy hne hgx hgy ↦ ?_⟩
    have hmem : x ∈ ineqFeasibleSet X g ∧ y ∈ ineqFeasibleSet X g ∧ y ≠ x :=
      ⟨⟨hx, hgx⟩, ⟨hy, hgy⟩, hne⟩
    have hη_eq : η x y = (hall x hmem.1 y hmem.2.1 hmem.2.2).choose := dite_eq_left hmem
    rw [hη_eq]; exact (hall x hmem.1 y hmem.2.1 hmem.2.2).choose_spec

/-- Fréchet-derivative characterization of `IsStrictlyKTInvex`. -/
theorem isStrictlyKTInvex_iff_fderiv {X : Set (EuclideanSpace ℝ (Fin s))}
    {f : EuclideanSpace ℝ (Fin s) → Fin n → ℝ} {g : EuclideanSpace ℝ (Fin s) → Fin m → ℝ} :
    IsStrictlyKTInvex X f g ↔
      IsOpen X ∧ DifferentiableOn ℝ f X ∧ DifferentiableOn ℝ g X ∧
        ∃ η : EuclideanSpace ℝ (Fin s) → EuclideanSpace ℝ (Fin s) → EuclideanSpace ℝ (Fin s),
          ∀ x ∈ X, ∀ y ∈ X, y ≠ x → g x ≤ 0 → g y ≤ 0 →
            (∀ i, fderiv ℝ (fun z ↦ f z i) x (η x y) < f y i - f x i) ∧
              ∀ j ∈ activeIneqSet g x, fderiv ℝ (fun z ↦ g z j) x (η x y) ≤ 0 := by
  rw [isStrictlyKTInvex_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
    exists_congr fun η ↦ forall₂_congr fun x _ ↦ forall₂_congr fun y _ ↦
      imp_congr_right fun _ ↦ imp_congr_right fun _ ↦ imp_congr_right fun _ ↦
        and_congr ?_ (forall₂_congr fun j _ ↦ ?_)
  · simp [stronglyDominates_iff]
  · rw [← toDual_gradient (𝕜 := ℝ) (f := fun z ↦ g z j) (x := x),
      InnerProductSpace.toDual_apply_apply]

/-- Every strictly KT-invex problem `(X, f, g)` is KT-invex (modifying `η` to `0` on the diagonal
`y = x`). -/
theorem IsStrictlyKTInvex.isKTInvex {X : Set (EuclideanSpace ℝ (Fin s))}
    {f : EuclideanSpace ℝ (Fin s) → Fin n → ℝ} {g : EuclideanSpace ℝ (Fin s) → Fin m → ℝ}
    (h : IsStrictlyKTInvex X f g) : IsKTInvex X f g := by
  classical
  obtain ⟨hX, hf, hg, η, hη⟩ := h
  refine ⟨hX, hf, hg, fun x y ↦ if y = x then 0 else η x y, fun x hx y hy hgx hgy ↦ ?_⟩
  dsimp only
  split_ifs with heq
  · subst heq; exact ⟨fun _ ↦ by simp, fun _ _ ↦ by simp⟩
  · obtain ⟨hdom, hact⟩ := hη x hx y hy heq hgx hgy
    exact ⟨hdom.le, hact⟩

/-- **Strict convexity sufficiency for strict KT-invexity**: if `X` is convex and open, `f` and `g`
are Fréchet differentiable on `X`, every coordinate `f · i` is strictly convex on `X`, and every
constraint `g · j` is convex on `X`, then `(X, f, g)` is strictly KT-invex with linear kernel
`η(x, y) = y - x`. -/
theorem isStrictlyKTInvex_of_strictConvexOn {X : Set (EuclideanSpace ℝ (Fin s))}
    {f : EuclideanSpace ℝ (Fin s) → Fin n → ℝ} {g : EuclideanSpace ℝ (Fin s) → Fin m → ℝ}
    (hX_open : IsOpen X) (hX_conv : Convex ℝ X)
    (hf_diff : DifferentiableOn ℝ f X) (hg_diff : DifferentiableOn ℝ g X)
    (hf_sconv : ∀ i, StrictConvexOn ℝ X (fun x ↦ f x i))
    (hg_conv : ∀ j, ConvexOn ℝ X (fun x ↦ g x j)) :
    IsStrictlyKTInvex X f g := by
  refine isStrictlyKTInvex_iff.mpr ⟨hX_open, hf_diff, hg_diff, fun x y ↦ y - x,
    fun x hx y hy hne _ hgy ↦ ⟨fun i ↦ ?_, fun j hj ↦ ?_⟩⟩
  · have hgrad_i : ∀ z ∈ X, HasGradientAt (fun w ↦ f w i) (∇ (fun w ↦ f w i) z) z := fun z hz ↦
      ((differentiableAt_pi.mp (hf_diff.differentiableAt (hX_open.mem_nhds hz))) i).hasGradientAt
    have htan := (strictConvexOn_iff_tangent_lt_of_hasGradientAt hX_conv hgrad_i).mp
      (hf_sconv i) x hx y hy hne.symm
    rw [jacobianMatrix_mulVec_ofLp_eq_inner_gradient]
    linarith [Pi.sub_apply (f y) (f x) i]
  · have hgrad_j : ∀ z ∈ X, HasGradientAt (fun w ↦ g w j) (∇ (fun w ↦ g w j) z) z := fun z hz ↦
      ((differentiableAt_pi.mp (hg_diff.differentiableAt (hX_open.mem_nhds hz))) j).hasGradientAt
    have htan := (convexOn_iff_tangent_le_of_hasGradientAt hX_conv hgrad_j).mp (hg_conv j) x hx y hy
    have hgx0 : g x j = 0 := mem_activeIneqSet_iff.mp hj
    have hgy_le : g y j ≤ 0 := hgy j
    linarith

/-- Unconstrained (`[IsEmpty (Fin m)]`) characterization of `IsStrictlyKTInvex`. -/
theorem isStrictlyKTInvex_of_isEmpty_iff [IsEmpty (Fin m)] {X : Set (EuclideanSpace ℝ (Fin s))}
    {f : EuclideanSpace ℝ (Fin s) → Fin n → ℝ} {g : EuclideanSpace ℝ (Fin s) → Fin m → ℝ} :
    IsStrictlyKTInvex X f g ↔
      IsOpen X ∧ DifferentiableOn ℝ f X ∧
        ∃ η : EuclideanSpace ℝ (Fin s) → EuclideanSpace ℝ (Fin s) → EuclideanSpace ℝ (Fin s),
          ∀ x ∈ X, ∀ y ∈ X, y ≠ x →
            StronglyDominates (jacobianMatrix f x *ᵥ (η x y).ofLp) (f y - f x) := by
  have hg_diff : DifferentiableOn ℝ g X :=
    differentiableOn_pi.mpr fun j ↦ IsEmpty.elim ‹IsEmpty (Fin m)› j
  have hle : ∀ z, g z ≤ 0 := fun _ j ↦ IsEmpty.elim ‹IsEmpty (Fin m)› j
  rw [isStrictlyKTInvex_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ⟨?_, ?_⟩
  · rintro ⟨_, η, hη⟩; exact ⟨η, fun x hx y hy hne ↦ (hη x hx y hy hne (hle x) (hle y)).1⟩
  · rintro ⟨η, hη⟩
    exact ⟨hg_diff, η, fun x hx y hy hne _ _ ↦
      ⟨hη x hx y hy hne, fun j ↦ IsEmpty.elim ‹IsEmpty (Fin m)› j⟩⟩

end KTInvexDefinitions

/-! ### 3. Equivalences Between KT-(Strict-)Invexity and Weighting Scalar Optimality -/

section WeightingEquivalences

variable {s n m : ℕ}

private lemma sum_active_subtype_vecMul_jacobianMatrix
    (g : EuclideanSpace ℝ (Fin s) → Fin m → ℝ) (xBar : EuclideanSpace ℝ (Fin s))
    [DecidablePred fun j : Fin m ↦ g xBar j = 0] (z : {j : Fin m // g xBar j = 0} → ℝ) :
    (fun j : Fin m ↦ if h : g xBar j = 0 then z ⟨j, h⟩ else 0) ᵥ* jacobianMatrix g xBar =
      (Matrix.of fun (j : {j : Fin m // g xBar j = 0}) (k : Fin s) ↦
        jacobianMatrix g xBar j.1 k)ᵀ *ᵥ z := by
  let mu : Fin m → ℝ := fun j ↦ if h : g xBar j = 0 then z ⟨j, h⟩ else 0
  change mu ᵥ* jacobianMatrix g xBar = _
  ext k
  simp only [Matrix.vecMul, Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.of_apply]
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin m ↦ g xBar j = 0)]
  have hinact : ∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ ¬ g xBar j = 0),
      mu j * jacobianMatrix g xBar j k = 0 :=
    Finset.sum_eq_zero fun j hj ↦ by simp [mu, (Finset.mem_filter.mp hj).2]
  rw [hinact, add_zero]
  have hsub : (∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ g xBar j = 0),
      mu j * jacobianMatrix g xBar j k) =
      ∑ j : {j : Fin m // g xBar j = 0}, mu j.1 * jacobianMatrix g xBar j.1 k :=
    Finset.sum_subtype (Finset.univ.filter (fun j : Fin m ↦ g xBar j = 0))
      (p := fun j : Fin m ↦ g xBar j = 0) (fun _ ↦ by simp)
      (fun j ↦ mu j * jacobianMatrix g xBar j k)
  rw [hsub]
  exact Finset.sum_congr rfl fun j _ ↦ by simp [mu, j.2, mul_comm]

private lemma active_dotProduct_jacobianMatrix_nonpos
    {g : EuclideanSpace ℝ (Fin s) → Fin m → ℝ} {x : EuclideanSpace ℝ (Fin s)}
    {mu : Fin m → ℝ} {η : EuclideanSpace ℝ (Fin s)}
    (hmu_nn : ∀ j, 0 ≤ mu j) (hcompl : ∀ j, mu j * g x j = 0)
    (hact : ∀ j ∈ activeIneqSet g x, ⟪∇ (fun z ↦ g z j) x, η⟫ ≤ 0) :
    mu ⬝ᵥ (jacobianMatrix g x *ᵥ η.ofLp) ≤ 0 := by
  simp only [dotProduct]
  refine Finset.sum_nonpos fun j _ ↦ ?_
  by_cases hj : g x j = 0
  · rw [jacobianMatrix_mulVec_ofLp_eq_inner_gradient]
    exact mul_nonpos_of_nonneg_of_nonpos (hmu_nn j) (hact j (mem_activeIneqSet_iff.mpr hj))
  · simp [(mul_eq_zero.mp (hcompl j)).resolve_right hj]

/-- **Sufficiency of strict KT-invexity**: if `(X, f, g)` is strictly KT-invex, then for every
Kuhn–Tucker triple `(xBar, lam, mu)`, `xBar` is the unique global solution of the weighting scalar
problem `(P_λ)` on `ineqFeasibleSet X g`. -/
theorem IsStrictlyKTInvex.isUniqueWeightingGlobalSol_of_isKuhnTuckerTriple
    {X : Set (EuclideanSpace ℝ (Fin s))} {f : EuclideanSpace ℝ (Fin s) → Fin n → ℝ}
    {g : EuclideanSpace ℝ (Fin s) → Fin m → ℝ} {xBar : EuclideanSpace ℝ (Fin s)}
    {lam : Fin n → ℝ} {mu : Fin m → ℝ}
    (hsinv : IsStrictlyKTInvex X f g) (hkt : IsKuhnTuckerTriple X f g xBar lam mu) :
    IsUniqueWeightingGlobalSol (ineqFeasibleSet X g) f lam xBar := by
  obtain ⟨_, _, _, η, hη⟩ := hsinv
  obtain ⟨hxBar, hlam_pos, hmu_nn, hcompl, hstat⟩ := isKuhnTuckerTriple_iff_jacobianMatrix.mp hkt
  rw [isUniqueWeightingGlobalSol_iff_dotProduct_sub_pos]
  refine ⟨hxBar, fun x hx hne ↦ ?_⟩
  obtain ⟨hdom, hact⟩ := hη xBar hxBar.1 x hx.1 hne hxBar.2 hx.2
  obtain ⟨hlam_nn, i₀, hi₀⟩ := Pi.lt_def.mp hlam_pos
  have hstrict_f : lam ⬝ᵥ (jacobianMatrix f xBar *ᵥ (η xBar x).ofLp) <
      lam ⬝ᵥ (f x - f xBar) :=
    Finset.sum_lt_sum (fun i _ ↦ mul_le_mul_of_nonneg_left (hdom i).le (hlam_nn i))
      ⟨i₀, Finset.mem_univ i₀, mul_lt_mul_of_pos_left (hdom i₀) hi₀⟩
  have hnonpos_g := active_dotProduct_jacobianMatrix_nonpos hmu_nn hcompl hact
  have hzero_sum : lam ⬝ᵥ (jacobianMatrix f xBar *ᵥ (η xBar x).ofLp) +
      mu ⬝ᵥ (jacobianMatrix g xBar *ᵥ (η xBar x).ofLp) = 0 := by
    rw [← vecMul_jacobianMatrix_dotProduct_ofLp, ← vecMul_jacobianMatrix_dotProduct_ofLp,
      ← add_dotProduct, hstat, zero_dotProduct]
  linarith

/-- **Theorem 3 (direct Kuhn–Tucker triple form)**: for an open set `X` and Fréchet-differentiable
`f` and `g` on `X`, every Kuhn–Tucker triple `(xBar, lam, mu)` makes `xBar` the unique global
solution of `(P_λ)` on `ineqFeasibleSet X g` if and only if `(X, f, g)` is strictly KT-invex. -/
theorem forall_isKuhnTuckerTriple_isUniqueWeightingGlobalSol_iff_isStrictlyKTInvex
    {X : Set (EuclideanSpace ℝ (Fin s))} {f : EuclideanSpace ℝ (Fin s) → Fin n → ℝ}
    {g : EuclideanSpace ℝ (Fin s) → Fin m → ℝ}
    (hX : IsOpen X) (hf : DifferentiableOn ℝ f X) (hg : DifferentiableOn ℝ g X) :
    (∀ xBar lam mu, IsKuhnTuckerTriple X f g xBar lam mu →
      IsUniqueWeightingGlobalSol (ineqFeasibleSet X g) f lam xBar) ↔
      IsStrictlyKTInvex X f g := by
  classical
  refine ⟨fun hall ↦ ?_,
    fun hsinv _ _ _ hkt ↦ hsinv.isUniqueWeightingGlobalSol_of_isKuhnTuckerTriple hkt⟩
  rw [isStrictlyKTInvex_iff_forall_exists]
  refine ⟨hX, hf, hg, fun xBar hxBar x hx hne ↦ ?_⟩
  let A_idx := {j : Fin m // g xBar j = 0}
  let A : Matrix (Fin n) (Fin s) ℝ := jacobianMatrix f xBar
  let B : Matrix A_idx (Fin s) ℝ := Matrix.of fun j k ↦ jacobianMatrix g xBar j.1 k
  let d : Fin n → ℝ := f x - f xBar
  have hmotzkin : ∃ v : Fin s → ℝ, (∀ i, (A *ᵥ v) i < d i) ∧ B *ᵥ v ≤ 0 := by
    rw [Matrix.exists_forall_mulVec_lt_and_le_zero_iff A d B]
    intro lam z hlam0 hz0 hAB hdy
    by_contra hlam_ne
    let mu : Fin m → ℝ := fun j ↦ if h : g xBar j = 0 then z ⟨j, h⟩ else 0
    have hmu0 : 0 ≤ mu := fun j ↦ by dsimp only [mu]; split_ifs with h; exacts [hz0 ⟨j, h⟩, le_rfl]
    have hcompl : ∀ j, mu j * g xBar j = 0 := fun j ↦ by by_cases h : g xBar j = 0 <;> simp [mu, h]
    have hstat : lam ᵥ* jacobianMatrix f xBar + mu ᵥ* jacobianMatrix g xBar = 0 := by
      rw [show lam ᵥ* jacobianMatrix f xBar = Aᵀ *ᵥ lam from (Matrix.mulVec_transpose A lam).symm,
        show mu ᵥ* jacobianMatrix g xBar = Bᵀ *ᵥ z from
          sum_active_subtype_vecMul_jacobianMatrix g xBar z, hAB]
    have hkt : IsKuhnTuckerTriple X f g xBar lam mu := isKuhnTuckerTriple_iff_jacobianMatrix.mpr
      ⟨hxBar, pos_iff_nonneg_and_ne_zero.mpr ⟨hlam0, hlam_ne⟩, hmu0, hcompl, hstat⟩
    have hpos : 0 < lam ⬝ᵥ d :=
      (isUniqueWeightingGlobalSol_iff_dotProduct_sub_pos.mp (hall xBar lam mu hkt)).2 x hx hne
    rw [dotProduct_comm] at hdy; linarith
  obtain ⟨v, hv_lt, hv_le⟩ := hmotzkin
  refine ⟨WithLp.toLp 2 v, hv_lt, fun j hj ↦ ?_⟩
  rw [← jacobianMatrix_mulVec_ofLp_eq_inner_gradient]
  exact hv_le ⟨j, mem_activeIneqSet_iff.mp hj⟩

/-- **Theorem 3** (exact compiled-source phrasing): for Fréchet-differentiable `(X, f, g)` on an
open set `X`, every Kuhn–Tucker stationary point `xBar` is the unique global solution of `(P_λ)` for
every associated Kuhn–Tucker multiplier pair `(lam, mu)` if and only if `(X, f, g)` is strictly
KT-invex. -/
theorem forall_isKTStationaryPoint_isUniqueWeightingGlobalSol_iff_isStrictlyKTInvex
    {X : Set (EuclideanSpace ℝ (Fin s))} {f : EuclideanSpace ℝ (Fin s) → Fin n → ℝ}
    {g : EuclideanSpace ℝ (Fin s) → Fin m → ℝ}
    (hX : IsOpen X) (hf : DifferentiableOn ℝ f X) (hg : DifferentiableOn ℝ g X) :
    (∀ xBar, IsKTStationaryPoint X f g xBar →
      ∀ lam mu, IsKuhnTuckerTriple X f g xBar lam mu →
        IsUniqueWeightingGlobalSol (ineqFeasibleSet X g) f lam xBar) ↔
      IsStrictlyKTInvex X f g := by
  rw [← forall_isKuhnTuckerTriple_isUniqueWeightingGlobalSol_iff_isStrictlyKTInvex hX hf hg]
  exact ⟨fun h xBar lam mu hkt ↦ h xBar (IsKuhnTuckerTriple.isKTStationaryPoint hkt) lam mu hkt,
    fun h xBar _ lam mu hkt ↦ h xBar lam mu hkt⟩

/-- **Proposition 4**: if `(X, f, g)` is KT-invex, then for every Kuhn–Tucker stationary triple
`(x, lam, mu)`, the point `x` is a global solution of the weighting scalar problem `(P_λ)` on
`ineqFeasibleSet X g`. -/
theorem IsKTInvex.isWeightingGlobalSol_of_isKuhnTuckerTriple
    {X : Set (EuclideanSpace ℝ (Fin s))} {f : EuclideanSpace ℝ (Fin s) → Fin n → ℝ}
    {g : EuclideanSpace ℝ (Fin s) → Fin m → ℝ} {x : EuclideanSpace ℝ (Fin s)}
    {lam : Fin n → ℝ} {mu : Fin m → ℝ}
    (hinv : IsKTInvex X f g) (hkt : IsKuhnTuckerTriple X f g x lam mu) :
    IsWeightingGlobalSol (ineqFeasibleSet X g) f lam x := by
  obtain ⟨_, _, _, η, hη⟩ := hinv
  obtain ⟨hx, hlam_pos, hmu_nn, hcompl, hstat⟩ := isKuhnTuckerTriple_iff_jacobianMatrix.mp hkt
  rw [isWeightingGlobalSol_iff_dotProduct_sub_nonneg]
  refine ⟨hx, fun y hy ↦ ?_⟩
  obtain ⟨hle_f, hact⟩ := hη x hx.1 y hy.1 hx.2 hy.2
  have hlam_nn : ∀ i, 0 ≤ lam i := (Pi.lt_def.mp hlam_pos).1
  have hle_dot : lam ⬝ᵥ (jacobianMatrix f x *ᵥ (η x y).ofLp) ≤ lam ⬝ᵥ (f y - f x) :=
    Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hle_f i) (hlam_nn i)
  have hnonpos_g := active_dotProduct_jacobianMatrix_nonpos hmu_nn hcompl hact
  have hzero_sum : lam ⬝ᵥ (jacobianMatrix f x *ᵥ (η x y).ofLp) +
      mu ⬝ᵥ (jacobianMatrix g x *ᵥ (η x y).ofLp) = 0 := by
    rw [← vecMul_jacobianMatrix_dotProduct_ofLp, ← vecMul_jacobianMatrix_dotProduct_ofLp,
      ← add_dotProduct, hstat, zero_dotProduct]
  linarith

/-- **Theorem 4 (direct Kuhn–Tucker triple form)**: for an open set `X` and Fréchet-differentiable
`f` and `g` on `X`, every Kuhn–Tucker triple `(x, lam, mu)` makes `x` a global solution of `(P_λ)`
on `ineqFeasibleSet X g` if and only if `(X, f, g)` is KT-invex. -/
theorem forall_isKuhnTuckerTriple_isWeightingGlobalSol_iff_isKTInvex
    {X : Set (EuclideanSpace ℝ (Fin s))} {f : EuclideanSpace ℝ (Fin s) → Fin n → ℝ}
    {g : EuclideanSpace ℝ (Fin s) → Fin m → ℝ}
    (hX : IsOpen X) (hf : DifferentiableOn ℝ f X) (hg : DifferentiableOn ℝ g X) :
    (∀ x lam mu, IsKuhnTuckerTriple X f g x lam mu →
      IsWeightingGlobalSol (ineqFeasibleSet X g) f lam x) ↔
      IsKTInvex X f g := by
  classical
  refine ⟨fun hall ↦ ?_,
    fun hinv _ _ _ hkt ↦ hinv.isWeightingGlobalSol_of_isKuhnTuckerTriple hkt⟩
  rw [isKTInvex_iff_forall_exists]
  refine ⟨hX, hf, hg, fun xBar hxBar x hx ↦ ?_⟩
  let A_idx := {j : Fin m // g xBar j = 0}
  let D : Matrix (Fin n ⊕ A_idx) (Fin s) ℝ :=
    Matrix.of fun r k ↦
      match r with
      | Sum.inl i => jacobianMatrix f xBar i k
      | Sum.inr j => jacobianMatrix g xBar j.1 k
  let rhs : Fin n ⊕ A_idx → ℝ := Sum.elim (f x - f xBar) 0
  have hfeas_lp : ∃ v : Fin s → ℝ, D *ᵥ v ≤ rhs := by
    rw [Matrix.exists_mulVec_le_iff_not_exists_dual D rhs]
    rintro ⟨w, hw0, hDw, hw_neg⟩
    let lam : Fin n → ℝ := fun i ↦ w (Sum.inl i)
    let z : A_idx → ℝ := fun j ↦ w (Sum.inr j)
    have hlam0 : 0 ≤ lam := fun i ↦ hw0 (Sum.inl i)
    have hz0 : 0 ≤ z := fun j ↦ hw0 (Sum.inr j)
    have hdot_eq : w ⬝ᵥ rhs = lam ⬝ᵥ (f x - f xBar) := by
      simp [rhs, lam, dotProduct, Fintype.sum_sum_type]
    rw [hdot_eq] at hw_neg
    have hlam_ne : lam ≠ 0 := fun h0 ↦ by simp [h0] at hw_neg
    let mu : Fin m → ℝ := fun j ↦ if h : g xBar j = 0 then z ⟨j, h⟩ else 0
    have hmu0 : 0 ≤ mu := fun j ↦ by dsimp only [mu]; split_ifs with h; exacts [hz0 ⟨j, h⟩, le_rfl]
    have hcompl : ∀ j, mu j * g xBar j = 0 := fun j ↦ by by_cases h : g xBar j = 0 <;> simp [mu, h]
    have hstat : lam ᵥ* jacobianMatrix f xBar + mu ᵥ* jacobianMatrix g xBar = 0 := by
      rw [show mu ᵥ* jacobianMatrix g xBar = _ from
        sum_active_subtype_vecMul_jacobianMatrix g xBar z]
      ext k; simpa [D, lam, z, Matrix.vecMul, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
        Fintype.sum_sum_type, mul_comm] using congrFun hDw k
    have hkt : IsKuhnTuckerTriple X f g xBar lam mu := isKuhnTuckerTriple_iff_jacobianMatrix.mpr
      ⟨hxBar, pos_iff_nonneg_and_ne_zero.mpr ⟨hlam0, hlam_ne⟩, hmu0, hcompl, hstat⟩
    have hnonneg : 0 ≤ lam ⬝ᵥ (f x - f xBar) :=
      (isWeightingGlobalSol_iff_dotProduct_sub_nonneg.mp (hall xBar lam mu hkt)).2 x hx
    linarith
  obtain ⟨v, hv⟩ := hfeas_lp
  refine ⟨WithLp.toLp 2 v, fun i ↦ ?_, fun j hj ↦ ?_⟩
  · simpa [D, rhs, Matrix.mulVec, dotProduct] using hv (Sum.inl i)
  · rw [← jacobianMatrix_mulVec_ofLp_eq_inner_gradient]
    simpa [D, rhs, Matrix.mulVec, dotProduct] using hv (Sum.inr ⟨j, mem_activeIneqSet_iff.mp hj⟩)

/-- **Theorem 4** (exact compiled-source phrasing): for Fréchet-differentiable `(X, f, g)` on an
open set `X`, every Kuhn–Tucker stationary point `x` is a global solution of `(P_λ)` for every
associated Kuhn–Tucker multiplier pair `(lam, mu)` if and only if `(X, f, g)` is KT-invex. -/
theorem forall_isKTStationaryPoint_isWeightingGlobalSol_iff_isKTInvex
    {X : Set (EuclideanSpace ℝ (Fin s))} {f : EuclideanSpace ℝ (Fin s) → Fin n → ℝ}
    {g : EuclideanSpace ℝ (Fin s) → Fin m → ℝ}
    (hX : IsOpen X) (hf : DifferentiableOn ℝ f X) (hg : DifferentiableOn ℝ g X) :
    (∀ x, IsKTStationaryPoint X f g x →
      ∀ lam mu, IsKuhnTuckerTriple X f g x lam mu →
        IsWeightingGlobalSol (ineqFeasibleSet X g) f lam x) ↔
      IsKTInvex X f g := by
  rw [← forall_isKuhnTuckerTriple_isWeightingGlobalSol_iff_isKTInvex hX hf hg]
  exact ⟨fun h x lam mu hkt ↦ h x (IsKuhnTuckerTriple.isKTStationaryPoint hkt) lam mu hkt,
    fun h x _ lam mu hkt ↦ h x lam mu hkt⟩

/-- **Clarified Theorem 3.6** (with the same multiplier vector `lam`): for Fréchet-differentiable
`(X, f, g)` on an open set `X`, every Kuhn–Tucker triple `(x, lam, mu)` yields both weak Pareto
efficiency on `ineqFeasibleSet X g` and global optimality for `(P_λ)` if and only if `(X, f, g)` is
KT-invex. -/
theorem forall_isKuhnTuckerTriple_isWeaklyEfficient_and_isWeightingGlobalSol_iff_isKTInvex
    {X : Set (EuclideanSpace ℝ (Fin s))} {f : EuclideanSpace ℝ (Fin s) → Fin n → ℝ}
    {g : EuclideanSpace ℝ (Fin s) → Fin m → ℝ}
    (hX : IsOpen X) (hf : DifferentiableOn ℝ f X) (hg : DifferentiableOn ℝ g X) :
    (∀ x lam mu, IsKuhnTuckerTriple X f g x lam mu →
      IsWeaklyEfficient (ineqFeasibleSet X g) f x ∧
        IsWeightingGlobalSol (ineqFeasibleSet X g) f lam x) ↔
      IsKTInvex X f g := by
  rw [← forall_isKuhnTuckerTriple_isWeightingGlobalSol_iff_isKTInvex hX hf hg]
  refine ⟨fun h x lam mu hkt ↦ (h x lam mu hkt).2, fun h x lam mu hkt ↦ ?_⟩
  have hsol := h x lam mu hkt
  exact ⟨isWeaklyEfficient_of_isWeightingGlobalSol_of_nonneg_ne_zero
    hkt.lam_nonneg hkt.lam_ne_zero hsol, hsol⟩

end WeightingEquivalences

/-! ### 4. Multi-Dimensional Non-Convex Witnesses and Separation (`s = 2, n = 2, m = 2`) -/

section Witnesses

private abbrev E2 := EuclideanSpace ℝ (Fin 2)
private noncomputable abbrev pr2 (k : Fin 2) : StrongDual ℝ E2 :=
  EuclideanSpace.proj (𝕜 := ℝ) k
private lemma pr2_apply (k : Fin 2) (x : E2) : pr2 k x = x k := rfl
private def phiCubic (t : ℝ) : ℝ := t + t ^ 3

private lemma phiCubic_strictMono : StrictMono phiCubic := by
  intro a b hab
  have hsq : 0 ≤ a ^ 2 + a * b + b ^ 2 := by
    have : 4 * (a ^ 2 + a * b + b ^ 2) = (2 * a + b) ^ 2 + 3 * b ^ 2 := by ring
    nlinarith [sq_nonneg (2 * a + b), sq_nonneg b]
  have hpos : 0 < (b - a) * (1 + a ^ 2 + a * b + b ^ 2) :=
    mul_pos (sub_pos.mpr hab) (by linarith)
  change a + a ^ 3 < b + b ^ 3
  linarith [show (b + b ^ 3) - (a + a ^ 3) = (b - a) * (1 + a ^ 2 + a * b + b ^ 2) by ring]

private lemma deriv_phiCubic_pos (t : ℝ) : 0 < 1 + 3 * t ^ 2 := by positivity

private def ncObj (x : E2) : Fin 2 → ℝ :=
  ![(phiCubic (x 0) + 2) ^ 2 + (phiCubic (x 1)) ^ 2,
    (phiCubic (x 0)) ^ 2 + (phiCubic (x 1) + 2) ^ 2]
private def ncCon (x : E2) : Fin 2 → ℝ :=
  ![-phiCubic (x 0), (phiCubic (x 0)) ^ 2 + (phiCubic (x 1)) ^ 2 - 1]
private noncomputable def ncKernel (x y : E2) : E2 :=
  WithLp.toLp 2 fun k ↦ (phiCubic (y k) - phiCubic (x k)) / (1 + 3 * (x k) ^ 2)

private lemma hasFDerivAt_phiCubic_coord (k : Fin 2) (x : E2) :
    HasFDerivAt (fun z : E2 ↦ phiCubic (z k)) ((1 + 3 * (x k) ^ 2) • pr2 k) x := by
  have h1 : HasFDerivAt (fun z : E2 ↦ z k) (pr2 k) x := (pr2 k).hasFDerivAt
  have h3 : HasFDerivAt (fun z : E2 ↦ (z k) ^ 3) ((3 * (x k) ^ 2) • pr2 k) x := by
    simpa [Nat.cast_ofNat] using h1.pow 3
  refine (h1.fun_add h3).congr_fderiv ?_
  ext v; simp [add_smul]

private lemma hasFDerivAt_ncObj_zero (x : E2) :
    HasFDerivAt (fun z : E2 ↦ ncObj z 0)
      ((2 * (phiCubic (x 0) + 2) * (1 + 3 * (x 0) ^ 2)) • pr2 0 +
        (2 * phiCubic (x 1) * (1 + 3 * (x 1) ^ 2)) • pr2 1) x := by
  refine (((hasFDerivAt_phiCubic_coord 0 x).add_const (2 : ℝ)).pow 2 |>.fun_add
    ((hasFDerivAt_phiCubic_coord 1 x).pow 2)).congr_fderiv ?_
  ext v; simp [pow_one, pr2]; ring

private lemma hasFDerivAt_ncObj_one (x : E2) :
    HasFDerivAt (fun z : E2 ↦ ncObj z 1)
      ((2 * phiCubic (x 0) * (1 + 3 * (x 0) ^ 2)) • pr2 0 +
        (2 * (phiCubic (x 1) + 2) * (1 + 3 * (x 1) ^ 2)) • pr2 1) x := by
  refine (((hasFDerivAt_phiCubic_coord 0 x).pow 2).fun_add
    (((hasFDerivAt_phiCubic_coord 1 x).add_const (2 : ℝ)).pow 2)).congr_fderiv ?_
  ext v; simp [pow_one, pr2]; ring

private lemma hasFDerivAt_ncCon_zero (x : E2) :
    HasFDerivAt (fun z : E2 ↦ ncCon z 0) (-(1 + 3 * (x 0) ^ 2) • pr2 0) x := by
  refine (hasFDerivAt_phiCubic_coord 0 x).fun_neg.congr_fderiv ?_
  ext v; simp; ring

private lemma hasFDerivAt_ncCon_one (x : E2) :
    HasFDerivAt (fun z : E2 ↦ ncCon z 1)
      ((2 * phiCubic (x 0) * (1 + 3 * (x 0) ^ 2)) • pr2 0 +
        (2 * phiCubic (x 1) * (1 + 3 * (x 1) ^ 2)) • pr2 1) x := by
  refine ((((hasFDerivAt_phiCubic_coord 0 x).pow 2).fun_add
    ((hasFDerivAt_phiCubic_coord 1 x).pow 2)).sub_const (1 : ℝ)).congr_fderiv ?_
  ext v; simp [pow_one, pr2]; ring

private lemma contDiff_ncCon (j : Fin 2) : ContDiff ℝ 2 (fun z : E2 ↦ ncCon z j) := by
  have hpr0 : ContDiff ℝ 2 (fun z : E2 ↦ z 0) := ContinuousLinearMap.contDiff (pr2 0)
  have hpr1 : ContDiff ℝ 2 (fun z : E2 ↦ z 1) := ContinuousLinearMap.contDiff (pr2 1)
  have hphi0 : ContDiff ℝ 2 (fun z : E2 ↦ phiCubic (z 0)) := hpr0.add (hpr0.pow 3)
  have hphi1 : ContDiff ℝ 2 (fun z : E2 ↦ phiCubic (z 1)) := hpr1.add (hpr1.pow 3)
  fin_cases j
  · exact ContDiff.neg hphi0
  · exact ContDiff.sub (ContDiff.add (hphi0.pow 2) (hphi1.pow 2)) contDiff_const

private lemma ncKernel_pair_eval (a b : ℝ) (x y : E2) :
    a * (1 + 3 * (x 0) ^ 2) * ncKernel x y 0 + b * (1 + 3 * (x 1) ^ 2) * ncKernel x y 1 =
      a * (phiCubic (y 0) - phiCubic (x 0)) + b * (phiCubic (y 1) - phiCubic (x 1)) := by
  have hp0 : (1 + 3 * (x 0) ^ 2) * ncKernel x y 0 = phiCubic (y 0) - phiCubic (x 0) :=
    mul_div_cancel₀ _ (deriv_phiCubic_pos (x 0)).ne'
  have hp1 : (1 + 3 * (x 1) ^ 2) * ncKernel x y 1 = phiCubic (y 1) - phiCubic (x 1) :=
    mul_div_cancel₀ _ (deriv_phiCubic_pos (x 1)).ne'
  calc a * (1 + 3 * (x 0) ^ 2) * ncKernel x y 0 + b * (1 + 3 * (x 1) ^ 2) * ncKernel x y 1
      = a * ((1 + 3 * (x 0) ^ 2) * ncKernel x y 0) +
        b * ((1 + 3 * (x 1) ^ 2) * ncKernel x y 1) := by ring
    _ = a * (phiCubic (y 0) - phiCubic (x 0)) +
        b * (phiCubic (y 1) - phiCubic (x 1)) := by rw [hp0, hp1]

private lemma isStrictlyKTInvex_ncWitness : IsStrictlyKTInvex Set.univ ncObj ncCon := by
  have hf_diff : DifferentiableOn ℝ ncObj Set.univ := by
    refine differentiableOn_pi.mpr fun i ↦ ?_
    fin_cases i
    · exact fun x _ ↦ (hasFDerivAt_ncObj_zero x).differentiableAt.differentiableWithinAt
    · exact fun x _ ↦ (hasFDerivAt_ncObj_one x).differentiableAt.differentiableWithinAt
  have hg_diff : DifferentiableOn ℝ ncCon Set.univ := by
    refine differentiableOn_pi.mpr fun j ↦ ?_
    fin_cases j
    · exact fun x _ ↦ (hasFDerivAt_ncCon_zero x).differentiableAt.differentiableWithinAt
    · exact fun x _ ↦ (hasFDerivAt_ncCon_one x).differentiableAt.differentiableWithinAt
  rw [isStrictlyKTInvex_iff_fderiv]
  refine ⟨isOpen_univ, hf_diff, hg_diff, ncKernel, fun x _ y _ hne _ hgy ↦ ?_⟩
  have hne_phi : (phiCubic (y 0) - phiCubic (x 0)) ^ 2 +
      (phiCubic (y 1) - phiCubic (x 1)) ^ 2 > 0 := by
    by_contra hle
    have h0 : phiCubic (y 0) = phiCubic (x 0) := by
      nlinarith [sq_nonneg (phiCubic (y 0) - phiCubic (x 0)),
        sq_nonneg (phiCubic (y 1) - phiCubic (x 1))]
    have h1 : phiCubic (y 1) = phiCubic (x 1) := by
      nlinarith [sq_nonneg (phiCubic (y 0) - phiCubic (x 0)),
        sq_nonneg (phiCubic (y 1) - phiCubic (x 1))]
    apply hne; ext k; fin_cases k
    · exact phiCubic_strictMono.injective h0
    · exact phiCubic_strictMono.injective h1
  refine ⟨fun i ↦ ?_, fun j hj ↦ ?_⟩
  · fin_cases i
    · change (fderiv ℝ (fun z : E2 ↦ ncObj z 0) x) (ncKernel x y) < ncObj y 0 - ncObj x 0
      rw [(hasFDerivAt_ncObj_zero x).fderiv]
      simp only [add_apply, smul_apply, smul_eq_mul, pr2_apply,
        ncKernel_pair_eval, ncObj, Matrix.cons_val_zero]
      nlinarith [hne_phi]
    · change (fderiv ℝ (fun z : E2 ↦ ncObj z 1) x) (ncKernel x y) < ncObj y 1 - ncObj x 1
      rw [(hasFDerivAt_ncObj_one x).fderiv]
      simp only [add_apply, smul_apply, smul_eq_mul, pr2_apply,
        ncKernel_pair_eval, ncObj, Matrix.cons_val_one, Matrix.cons_val_zero]
      nlinarith [hne_phi]
  · fin_cases j
    · have hgx0 : -phiCubic (x 0) = 0 := mem_activeIneqSet_iff.mp hj
      have hgy0 : -phiCubic (y 0) ≤ 0 := hgy 0
      have hp0 : (1 + 3 * (x 0) ^ 2) * ncKernel x y 0 = phiCubic (y 0) - phiCubic (x 0) :=
        mul_div_cancel₀ _ (deriv_phiCubic_pos (x 0)).ne'
      change (fderiv ℝ (fun z : E2 ↦ ncCon z 0) x) (ncKernel x y) ≤ 0
      rw [(hasFDerivAt_ncCon_zero x).fderiv]
      simp only [smul_apply, smul_eq_mul, pr2_apply]
      nlinarith [hp0]
    · have hgx1 : (phiCubic (x 0)) ^ 2 + (phiCubic (x 1)) ^ 2 - 1 = 0 :=
        mem_activeIneqSet_iff.mp hj
      have hgy1 : (phiCubic (y 0)) ^ 2 + (phiCubic (y 1)) ^ 2 - 1 ≤ 0 := hgy 1
      change (fderiv ℝ (fun z : E2 ↦ ncCon z 1) x) (ncKernel x y) ≤ 0
      rw [(hasFDerivAt_ncCon_one x).fderiv]
      simp only [add_apply, smul_apply, smul_eq_mul, pr2_apply, ncKernel_pair_eval]
      nlinarith [sq_nonneg (phiCubic (y 0) - phiCubic (x 0)),
        sq_nonneg (phiCubic (y 1) - phiCubic (x 1))]

/-- **Non-convex multi-dimensional (`s = 2, n = 2, m = 2`) intended-domain witness**: there exist a
smooth bi-objective map `f` and two nonlinear inequality constraints `g` on
`EuclideanSpace ℝ (Fin 2)` such that neither `g · 0` nor `f · 0` is convex on `Set.univ`, yet
`(Set.univ, f, g)` is both strictly KT-invex and KT-invex, and at `xBar = 0` (where `g 0 0 = 0` is
active and `g 0 1 = -1 < 0` is inactive) `HasKuhnTuckerCQ` holds, `(0, ![1, 0], ![4, 0])` is a
Kuhn–Tucker triple with strictly positive active constraint multiplier `mu 0 = 4 > 0`, and `0` is
both globally Pareto efficient and the unique global solution of `(P_λ)` on
`ineqFeasibleSet Set.univ g`. -/
theorem exists_nonconvex_strictlyKTInvex_constrained_witness_fin2 :
    ∃ (f g : EuclideanSpace ℝ (Fin 2) → Fin 2 → ℝ)
      (xBar : EuclideanSpace ℝ (Fin 2)) (lam mu : Fin 2 → ℝ),
      ¬ ConvexOn ℝ Set.univ (fun x ↦ g x 0) ∧ ¬ ConvexOn ℝ Set.univ (fun x ↦ f x 0) ∧
      IsStrictlyKTInvex Set.univ f g ∧ IsKTInvex Set.univ f g ∧
      (0 : Fin 2) ∈ activeIneqSet g xBar ∧ (1 : Fin 2) ∉ activeIneqSet g xBar ∧
      HasKuhnTuckerCQ Set.univ g xBar ∧ lam ∈ stdSimplexSet 2 ∧ 0 < mu 0 ∧
      IsKuhnTuckerTriple Set.univ f g xBar lam mu ∧ IsKTStationaryPoint Set.univ f g xBar ∧
      IsUniqueWeightingGlobalSol (ineqFeasibleSet Set.univ g) f lam xBar ∧
      IsEfficient (ineqFeasibleSet Set.univ g) f xBar := by
  let xBar : E2 := 0; let lam : Fin 2 → ℝ := ![1, 0]; let mu : Fin 2 → ℝ := ![4, 0]
  have hnot_conv_g : ¬ ConvexOn ℝ Set.univ (fun x : E2 ↦ ncCon x 0) := by
    intro hconv
    let u : E2 := WithLp.toLp 2 ![0, 0]; let w : E2 := WithLp.toLp 2 ![2, 0]
    have hineq := hconv.2 (Set.mem_univ u) (Set.mem_univ w)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    norm_num [ncCon, phiCubic, u, w, smul_eq_mul] at hineq
  have hnot_conv_f : ¬ ConvexOn ℝ Set.univ (fun x : E2 ↦ ncObj x 0) := by
    intro hconv
    let a : E2 := WithLp.toLp 2 ![-(3 / 4), 0]; let b : E2 := WithLp.toLp 2 ![-(1 / 4), 0]
    have hineq : ncObj ((1 / 2 : ℝ) • a + (1 / 2 : ℝ) • b) 0 ≤
        (1 / 2 : ℝ) * ncObj a 0 + (1 / 2 : ℝ) * ncObj b 0 :=
      hconv.2 (Set.mem_univ a) (Set.mem_univ b)
        (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    have hmid : (1 / 2 : ℝ) • a + (1 / 2 : ℝ) • b = WithLp.toLp 2 ![-(1 / 2), 0] := by
      ext k; fin_cases k <;> norm_num [a, b]
    rw [hmid] at hineq
    norm_num [ncObj, phiCubic, a, b] at hineq
  have hfeas0 : xBar ∈ ineqFeasibleSet Set.univ ncCon := mem_ineqFeasibleSet_iff.mpr
    ⟨Set.mem_univ _, fun j ↦ by fin_cases j <;> norm_num [ncCon, phiCubic, xBar]⟩
  have hact0 : (0 : Fin 2) ∈ activeIneqSet ncCon xBar := by
    rw [mem_activeIneqSet_iff]; norm_num [ncCon, phiCubic, xBar]
  have hinact1 : (1 : Fin 2) ∉ activeIneqSet ncCon xBar := by
    rw [mem_activeIneqSet_iff]; norm_num [ncCon, phiCubic, xBar]
  have hcq : HasKuhnTuckerCQ Set.univ ncCon xBar := by
    refine hasKuhnTuckerCQ_of_strictActiveDescent_c2 isOpen_univ hfeas0
      (fun j ↦ (contDiff_ncCon j).contDiffAt) ⟨WithLp.toLp 2 ![1, 0], fun j hj ↦ ?_⟩
    fin_cases j
    · change (fderiv ℝ (fun z : E2 ↦ ncCon z 0) xBar) (WithLp.toLp 2 ![1, 0]) < 0
      rw [(hasFDerivAt_ncCon_zero xBar).fderiv]; norm_num [xBar, pr2]
    · exact absurd hj hinact1
  have hlam_simp : lam ∈ stdSimplexSet 2 := mem_stdSimplexSet_iff.mpr
    ⟨fun i ↦ by fin_cases i <;> norm_num [lam], by norm_num [lam, Fin.sum_univ_two]⟩
  have hkt : IsKuhnTuckerTriple Set.univ ncObj ncCon xBar lam mu := by
    refine isKuhnTuckerTriple_iff.mpr ⟨hfeas0, fun i ↦ by fin_cases i <;> norm_num [lam], ?_,
      fun j ↦ by fin_cases j <;> norm_num [mu],
      fun j ↦ by fin_cases j <;> norm_num [mu, ncCon, phiCubic, xBar], ?_⟩
    · intro h0; have h1 : lam 0 = 0 := congr_fun h0 0; norm_num [lam] at h1
    · ext v; simp [Fin.sum_univ_two, lam, mu, (hasFDerivAt_ncObj_zero xBar).fderiv,
        (hasFDerivAt_ncObj_one xBar).fderiv, (hasFDerivAt_ncCon_zero xBar).fderiv,
        (hasFDerivAt_ncCon_one xBar).fderiv, xBar, phiCubic]; ring
  have hsinv := isStrictlyKTInvex_ncWitness
  have huniq := hsinv.isUniqueWeightingGlobalSol_of_isKuhnTuckerTriple hkt
  exact ⟨ncObj, ncCon, xBar, lam, mu, hnot_conv_g, hnot_conv_f, hsinv, hsinv.isKTInvex,
    hact0, hinact1, hcq, hlam_simp, by norm_num [mu], hkt,
    IsKuhnTuckerTriple.isKTStationaryPoint hkt, huniq,
    isEfficient_of_isUniqueWeightingGlobalSol hkt.lam_nonneg huniq⟩

/-- **Separation witness (`IsKTInvex` vs `IsStrictlyKTInvex`)**: on `EuclideanSpace ℝ (Fin 2)` with
two constraints (`g_0(x) = -x_0 ≤ 0`, `g_1(x) = -x_1 ≤ 0`) and bi-objective map
`f(x) = (x_0, x_0)`, the problem is KT-invex (by convexity), yet fails strict KT-invexity because
`(0, 0)` forms a Kuhn–Tucker triple with `lam = ![1, 0]` and `mu = ![1, 0]` while `(0, 1) ≠ (0, 0)`
achieves the same weighted objective value `0`. -/
theorem exists_isKTInvex_not_isStrictlyKTInvex_fin2 :
    ∃ (f g : EuclideanSpace ℝ (Fin 2) → Fin 2 → ℝ),
      IsKTInvex Set.univ f g ∧ ¬ IsStrictlyKTInvex Set.univ f g := by
  let f : E2 → Fin 2 → ℝ := fun x _ ↦ pr2 0 x
  let g : E2 → Fin 2 → ℝ := fun x j ↦ -(pr2 j x)
  have hf_diff : Differentiable ℝ f := differentiable_pi.mpr fun _ ↦ (pr2 0).differentiable
  have hg_diff : Differentiable ℝ g := differentiable_pi.mpr fun j ↦ (pr2 j).differentiable.neg
  have hf_conv : ∀ i : Fin 2, ConvexOn ℝ Set.univ (fun x : E2 ↦ f x i) := fun _ ↦
    (pr2 0).toLinearMap.convexOn convex_univ
  have hg_conv : ∀ j : Fin 2, ConvexOn ℝ Set.univ (fun x : E2 ↦ g x j) := fun j ↦
    (-(pr2 j).toLinearMap).convexOn convex_univ
  refine ⟨f, g, isKTInvex_of_convexOn isOpen_univ convex_univ hf_diff.differentiableOn
    hg_diff.differentiableOn hf_conv hg_conv, fun hsinv ↦ ?_⟩
  obtain ⟨_, _, _, η, hη⟩ := isStrictlyKTInvex_iff_fderiv.mp hsinv
  let x : E2 := WithLp.toLp 2 ![0, 0]; let y : E2 := WithLp.toLp 2 ![0, 1]
  have hyx : y ≠ x := fun heq ↦ by
    have h1 : y 1 = x 1 := congrArg (fun z : E2 ↦ z 1) heq; norm_num [x, y] at h1
  obtain ⟨hdom, hact⟩ := hη x (Set.mem_univ x) y (Set.mem_univ y) hyx
    (fun j ↦ by fin_cases j <;> norm_num [g, pr2_apply, x])
    (fun j ↦ by fin_cases j <;> norm_num [g, pr2_apply, y])
  have hf0 := hdom 0
  have hg0 := hact 0 (by rw [mem_activeIneqSet_iff]; norm_num [g, pr2_apply, x])
  dsimp only [f, g] at hf0 hg0
  rw [((pr2 0).hasFDerivAt (x := x)).fderiv] at hf0
  rw [((pr2 0).hasFDerivAt (x := x)).fun_neg.fderiv] at hg0
  simp only [x, y, pr2_apply, neg_apply, Matrix.cons_val_zero] at hf0 hg0; linarith
end Witnesses

end Papers.arxiv_2509_01108
