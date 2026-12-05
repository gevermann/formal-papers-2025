module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: François Pacaud, Armin Nurkanović, Anton
   Pozharskiy, Alexis Montoison, and Sungho Shin, "An Augmented Lagrangian Method on GPU for
   Security-Constrained AC Optimal Power Flow", arXiv:2510.13333 (v1, 2025-10-15),
   https://arxiv.org/abs/2510.13333v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Basic.Real.Basic

/-!
# Core Carriers and Structures for Corrective AC-SCOPF, Vertical MPCC, and NCL

This module defines the canonical mathematical carriers and structures used throughout
`Papers.arxiv_2510_13333`:

1. **Complementarity predicates (`SCOPF.Complements`, `SCOPF.VecComplements`)**: scalar and
   componentwise vector complementarity $0 \le a \perp b \ge 0$.
2. **Polar AC network and state/control tuples (`SCOPF.ACNetwork`, `SCOPF.BaseControl`,
   `SCOPF.BaseState`, `SCOPF.ContControl`, `SCOPF.ContState`, `SCOPF.CoordProblem`)**:
   concrete transmission network data with PV/PQ bus partition, polar AC conductances and
   susceptances, loads, operational/branch limits, and droop participation factors, together
   with the base-case and post-contingency control and state tuples.
3. **Partitioned Euclidean MPCC variable space and vertical MPCC (`MPCC.VarIdx`,
   `MPCC.VarSpace`, `MPCC.VerticalMPCC`, `MPCC.VerticalMPCC.RelaxedEqIdx`,
   `MPCC.VerticalMPCC.RelaxedIneqIdx`)**: partitioned Euclidean carrier
   `EuclideanSpace ℝ (ι₀ ⊕ (ιₚ ⊕ ιₚ))`, vertical MPCC structure, and relaxed NLP index types
   equipped with canonical `Fintype` instances.
4. **Linearized interior-point Newton step tuple (`NCL.NewtonStep9`, `NCL.BarrierResiduals`)**:
   the 9-component primal-dual interior-point direction and residual carriers for the NCL
   subproblem barrier-KKT Newton system.

## Main declarations

- `SCOPF.Complements`, `SCOPF.VecComplements`.
- `SCOPF.BaseControl`, `SCOPF.BaseState`, `SCOPF.ContControl`, `SCOPF.ContState`,
  `SCOPF.ACNetwork`, `SCOPF.CoordProblem`.
- `MPCC.VarIdx`, `MPCC.VarSpace`, `MPCC.vecW0`, `MPCC.vecW1`, `MPCC.vecW2`, `MPCC.mkVar`,
  `MPCC.VerticalMPCC`, `MPCC.VerticalMPCC.indexPosZero`, `MPCC.VerticalMPCC.indexZeroPos`,
  `MPCC.VerticalMPCC.indexZeroZero`, `MPCC.VerticalMPCC.RelaxedEqIdx`,
  `MPCC.VerticalMPCC.RelaxedIneqIdx`.
- `NCL.DualIdx`, `NCL.NewtonStep9`, `NCL.BarrierResiduals`.

## Source correspondence

- `arxiv.tex` (`arXiv:2510.13333v1`), Section II
  (`\label{eq:agc}`–`\label{eq:screening}`), Section III
  (`\label{eq:mpcc}`–`\label{eq:strongstationarity}`), and Section IV
  (`\label{eq:nclsubpb}`–`\label{eq:newtonsystem}`).

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2510_13333

namespace SCOPF

/-! ### 1. Scalar and Vector Complementarity -/

/-- Scalar complementarity relation `0 ≤ a`, `0 ≤ b`, and `a * b = 0`. -/
def Complements (a b : ℝ) : Prop :=
  0 ≤ a ∧ 0 ≤ b ∧ a * b = 0

/-- Definitional unfolding of `SCOPF.Complements`. -/
theorem complements_def (a b : ℝ) :
    Complements a b = (0 ≤ a ∧ 0 ≤ b ∧ a * b = 0) := rfl

@[simp, grind =] theorem complements_iff (a b : ℝ) :
    Complements a b ↔ 0 ≤ a ∧ 0 ≤ b ∧ a * b = 0 := Iff.rfl

/-- Componentwise vector complementarity on `ι → ℝ`. -/
def VecComplements {ι : Type*} (a b : ι → ℝ) : Prop :=
  ∀ i, Complements (a i) (b i)

/-- Definitional unfolding of `SCOPF.VecComplements`. -/
theorem vecComplements_def {ι : Type*} (a b : ι → ℝ) :
    VecComplements a b = ∀ i, Complements (a i) (b i) := rfl

@[simp, grind =] theorem vecComplements_iff {ι : Type*} (a b : ι → ℝ) :
    VecComplements a b ↔ (∀ i, 0 ≤ a i) ∧ (∀ i, 0 ≤ b i) ∧ ∀ i, a i * b i = 0 := by
  constructor
  · intro h; exact ⟨fun i ↦ (h i).1, fun i ↦ (h i).2.1, fun i ↦ (h i).2.2⟩
  · rintro ⟨ha, hb, hab⟩ i; exact ⟨ha i, hb i, hab i⟩

/-! ### 2. Concrete Polar AC-SCOPF State, Control, and Network Carriers -/

/-- Base-case control vector `(p⁰, vPV⁰)` consisting of active power dispatch on generators
`GIdx` and voltage magnitude setpoints on PV buses `PVIdx`. -/
@[ext]
structure BaseControl (GIdx PVIdx : Type*) where
  /-- Base-case active power generation `p_g^0`. -/
  pGen : GIdx → ℝ
  /-- Base-case PV-bus voltage magnitude setpoint `v_{b,PV}^0`. -/
  vPV : PVIdx → ℝ

/-- Base-case state vector `(θ⁰, vPQ⁰, q⁰)` consisting of voltage angles on all buses
`PVIdx ⊕ PQIdx`, voltage magnitudes on PQ buses `PQIdx`, and reactive power generation on
generators `GIdx`. -/
@[ext]
structure BaseState (PVIdx PQIdx GIdx : Type*) where
  /-- Base-case bus voltage phase angles `θ_b^0`. -/
  theta : PVIdx ⊕ PQIdx → ℝ
  /-- Base-case PQ-bus voltage magnitudes `v_{b,PQ}^0`. -/
  vPQ : PQIdx → ℝ
  /-- Base-case reactive power generation `q_g^0`. -/
  qGen : GIdx → ℝ

/-- Post-contingency control vector `(pᵏ, vPVᵏ)` in contingency `k`. -/
@[ext]
structure ContControl (GIdx PVIdx : Type*) where
  /-- Post-contingency active power generation `p_g^k`. -/
  pGen : GIdx → ℝ
  /-- Post-contingency PV-bus voltage magnitudes `v_{b,PV}^k`. -/
  vPV : PVIdx → ℝ

/-- Post-contingency state vector `(θᵏ, vPQᵏ, qᵏ, Δᵏ, πPlusᵏ, πMinusᵏ, νPlusᵏ, νMinusᵏ)`
including the scalar AGC power adjustment `Δᵏ` and nonnegative recourse complementarity slacks. -/
@[ext]
structure ContState (PVIdx PQIdx GIdx : Type*) where
  /-- Post-contingency bus voltage phase angles `θ_b^k`. -/
  theta : PVIdx ⊕ PQIdx → ℝ
  /-- Post-contingency PQ-bus voltage magnitudes `v_{b,PQ}^k`. -/
  vPQ : PQIdx → ℝ
  /-- Post-contingency reactive power generation `q_g^k`. -/
  qGen : GIdx → ℝ
  /-- Scalar AGC frequency/power adjustment variable `Δ^k`. -/
  delta : ℝ
  /-- Lower-bound AGC droop slack multiplier `π_{g,+}^k`. -/
  piPlus : GIdx → ℝ
  /-- Upper-bound AGC droop slack multiplier `π_{g,-}^k`. -/
  piMinus : GIdx → ℝ
  /-- Lower-reactive-limit PV/PQ voltage slack `ν_{b+}^k`. -/
  nuPlus : PVIdx → ℝ
  /-- Upper-reactive-limit PV/PQ voltage slack `ν_{b-}^k`. -/
  nuMinus : PVIdx → ℝ

/-- Polar AC transmission network data for corrective Security-Constrained Optimal Power Flow:
buses are partitioned into `PVIdx ⊕ PQIdx`, generators are indexed by `GIdx`, transmission lines
by `LineIdx`, and post-contingency scenarios by `KIdx`. Each PV bus `b : PVIdx` has an associated
regulating generator `pvGen b : GIdx` whose reactive power limits govern its PV/PQ switch. -/
@[ext]
structure ACNetwork (PVIdx PQIdx GIdx LineIdx KIdx : Type*) where
  /-- Bus attachment map assigning each generator `g` to its bus in `PVIdx ⊕ PQIdx`. -/
  genBus : GIdx → PVIdx ⊕ PQIdx
  /-- Regulating generator at each PV bus `b : PVIdx`. -/
  pvGen : PVIdx → GIdx
  /-- Base-case nodal conductance matrix `G^0`. -/
  baseCond : (PVIdx ⊕ PQIdx) → (PVIdx ⊕ PQIdx) → ℝ
  /-- Base-case nodal susceptance matrix `B^0`. -/
  baseSusc : (PVIdx ⊕ PQIdx) → (PVIdx ⊕ PQIdx) → ℝ
  /-- Post-contingency nodal conductance matrix `G^k`. -/
  contCond : KIdx → (PVIdx ⊕ PQIdx) → (PVIdx ⊕ PQIdx) → ℝ
  /-- Post-contingency nodal susceptance matrix `B^k`. -/
  contSusc : KIdx → (PVIdx ⊕ PQIdx) → (PVIdx ⊕ PQIdx) → ℝ
  /-- Active power demand `p_d` at each bus. -/
  pLoad : PVIdx ⊕ PQIdx → ℝ
  /-- Reactive power demand `q_d` at each bus. -/
  qLoad : PVIdx ⊕ PQIdx → ℝ
  /-- Generator active power lower bounds. -/
  pMin : GIdx → ℝ
  /-- Generator active power upper bounds. -/
  pMax : GIdx → ℝ
  /-- Generator reactive power lower bounds. -/
  qMin : GIdx → ℝ
  /-- Generator reactive power upper bounds. -/
  qMax : GIdx → ℝ
  /-- Bus voltage magnitude lower bounds. -/
  vMin : PVIdx ⊕ PQIdx → ℝ
  /-- Bus voltage magnitude upper bounds. -/
  vMax : PVIdx ⊕ PQIdx → ℝ
  /-- AGC participation factors `α_g`. -/
  alpha : GIdx → ℝ
  /-- Base-case generation cost objective `f(x_0, u_0)`. -/
  cost : BaseState PVIdx PQIdx GIdx → BaseControl GIdx PVIdx → ℝ
  /-- Base-case line/operational thermal residual `h_{0,\ell}(x_0, u_0) ≤ 0`. -/
  baseLineFlow : BaseState PVIdx PQIdx GIdx → BaseControl GIdx PVIdx → LineIdx → ℝ
  /-- Post-contingency line/operational thermal residual `h_{k,\ell}(x_k, u_k) ≤ 0`. -/
  contLineFlow : KIdx → ContState PVIdx PQIdx GIdx → ContControl GIdx PVIdx → LineIdx → ℝ

/-- Coordinate-space multi-contingency corrective optimization problem with complementarity
constraints over real coordinate spaces `X₀ = (ιX₀ → ℝ)`, `U₀ = (ιU₀ → ℝ)`, `Xₖ = (ιXₖ → ℝ)`,
and `Uₖ = (ιUₖ → ℝ)`, supporting both concrete `ACNetwork` instantiation and exact slack-variable
lifting to `MPCC.VerticalMPCC`. -/
@[ext]
structure CoordProblem (ιX₀ ιU₀ ιXₖ ιUₖ KIdx Eq₀ Ineq₀ Eqₖ Ineqₖ Compₖ : Type*) where
  /-- Base-case objective `f(x_0, u_0)`. -/
  obj : (ιX₀ → ℝ) → (ιU₀ → ℝ) → ℝ
  /-- Base-case equality constraints `g_0(x_0, u_0) = 0`. -/
  baseEq : (ιX₀ → ℝ) → (ιU₀ → ℝ) → Eq₀ → ℝ
  /-- Base-case inequality constraints `h_0(x_0, u_0) ≤ 0`. -/
  baseIneq : (ιX₀ → ℝ) → (ιU₀ → ℝ) → Ineq₀ → ℝ
  /-- Post-contingency equality constraints `g_k(u_0, x_k, u_k) = 0`. -/
  contEq : KIdx → (ιU₀ → ℝ) → (ιXₖ → ℝ) → (ιUₖ → ℝ) → Eqₖ → ℝ
  /-- Post-contingency inequality constraints `h_k(x_k, u_k) ≤ 0`. -/
  contIneq : KIdx → (ιXₖ → ℝ) → (ιUₖ → ℝ) → Ineqₖ → ℝ
  /-- Left complementarity map `G(x_k, u_k)`. -/
  compG : (ιXₖ → ℝ) → (ιUₖ → ℝ) → Compₖ → ℝ
  /-- Right complementarity map `H(x_k, u_k)`. -/
  compH : (ιXₖ → ℝ) → (ιUₖ → ℝ) → Compₖ → ℝ

end SCOPF

namespace MPCC

/-! ### 3. Partitioned Euclidean Variable Space and Vertical MPCC -/

/-- Partitioned index type `ι₀ ⊕ (ιₚ ⊕ ιₚ)` for vertical MPCC variables `w = (w₀, w₁, w₂)`. -/
abbrev VarIdx (ι₀ ιₚ : Type*) := ι₀ ⊕ (ιₚ ⊕ ιₚ)

/-- Ambient Euclidean space `EuclideanSpace ℝ (ι₀ ⊕ (ιₚ ⊕ ιₚ))` for vertical MPCC variables. -/
abbrev VarSpace (ι₀ ιₚ : Type*) := EuclideanSpace ℝ (VarIdx ι₀ ιₚ)

section VarSpaceAccessors

variable {ι₀ ιₚ : Type*}

/-- Extract the `w₀` block from `w : VarSpace ι₀ ιₚ`. -/
def vecW0 (w : VarSpace ι₀ ιₚ) : ι₀ → ℝ := fun i ↦ w (.inl i)

/-- Extract the `w₁` block from `w : VarSpace ι₀ ιₚ`. -/
def vecW1 (w : VarSpace ι₀ ιₚ) : ιₚ → ℝ := fun i ↦ w (.inr (.inl i))

/-- Extract the `w₂` block from `w : VarSpace ι₀ ιₚ`. -/
def vecW2 (w : VarSpace ι₀ ιₚ) : ιₚ → ℝ := fun i ↦ w (.inr (.inr i))

/-- Assemble `(w₀, w₁, w₂)` into `VarSpace ι₀ ιₚ`. -/
def mkVar (w₀ : ι₀ → ℝ) (w₁ w₂ : ιₚ → ℝ) : VarSpace ι₀ ιₚ :=
  WithLp.toLp 2 (Sum.elim w₀ (Sum.elim w₁ w₂))

/-- Definitional unfolding of `MPCC.vecW0`. -/
theorem vecW0_def (w : VarSpace ι₀ ιₚ) : vecW0 w = fun i ↦ w (.inl i) := rfl

/-- Definitional unfolding of `MPCC.vecW1`. -/
theorem vecW1_def (w : VarSpace ι₀ ιₚ) : vecW1 w = fun i ↦ w (.inr (.inl i)) := rfl

/-- Definitional unfolding of `MPCC.vecW2`. -/
theorem vecW2_def (w : VarSpace ι₀ ιₚ) : vecW2 w = fun i ↦ w (.inr (.inr i)) := rfl

/-- Definitional unfolding of `MPCC.mkVar`. -/
theorem mkVar_def (w₀ : ι₀ → ℝ) (w₁ w₂ : ιₚ → ℝ) :
    mkVar w₀ w₁ w₂ = WithLp.toLp 2 (Sum.elim w₀ (Sum.elim w₁ w₂)) := rfl

@[simp, grind =] theorem vecW0_apply (w : VarSpace ι₀ ιₚ) (i : ι₀) :
    vecW0 w i = w (.inl i) := rfl

@[simp, grind =] theorem vecW1_apply (w : VarSpace ι₀ ιₚ) (i : ιₚ) :
    vecW1 w i = w (.inr (.inl i)) := rfl

@[simp, grind =] theorem vecW2_apply (w : VarSpace ι₀ ιₚ) (i : ιₚ) :
    vecW2 w i = w (.inr (.inr i)) := rfl

@[simp, grind =] theorem mkVar_apply_inl (w₀ : ι₀ → ℝ) (w₁ w₂ : ιₚ → ℝ) (i : ι₀) :
    mkVar w₀ w₁ w₂ (.inl i) = w₀ i := rfl

@[simp, grind =] theorem mkVar_apply_inr_inl (w₀ : ι₀ → ℝ) (w₁ w₂ : ιₚ → ℝ) (i : ιₚ) :
    mkVar w₀ w₁ w₂ (.inr (.inl i)) = w₁ i := rfl

@[simp, grind =] theorem mkVar_apply_inr_inr (w₀ : ι₀ → ℝ) (w₁ w₂ : ιₚ → ℝ) (i : ιₚ) :
    mkVar w₀ w₁ w₂ (.inr (.inr i)) = w₂ i := rfl

@[simp, grind =] theorem vecW0_mkVar (w₀ : ι₀ → ℝ) (w₁ w₂ : ιₚ → ℝ) :
    vecW0 (mkVar w₀ w₁ w₂) = w₀ := rfl

@[simp, grind =] theorem vecW1_mkVar (w₀ : ι₀ → ℝ) (w₁ w₂ : ιₚ → ℝ) :
    vecW1 (mkVar w₀ w₁ w₂) = w₁ := rfl

@[simp, grind =] theorem vecW2_mkVar (w₀ : ι₀ → ℝ) (w₁ w₂ : ιₚ → ℝ) :
    vecW2 (mkVar w₀ w₁ w₂) = w₂ := rfl

@[simp] theorem mkVar_vec (w : VarSpace ι₀ ιₚ) :
    mkVar (vecW0 w) (vecW1 w) (vecW2 w) = w := by
  ext (i | i | i) <;> rfl

end VarSpaceAccessors

/-- Vertical-form Mathematical Program with Complementarity Constraints:
minimize `obj w` subject to `eqCon i w = 0`, `w₀ ≥ 0`, and `0 ≤ w₁ ⊥ w₂ ≥ 0`. -/
@[ext]
structure VerticalMPCC (ι₀ ιₚ ιEq : Type*) where
  /-- Objective function `φ(w)`. -/
  obj : VarSpace ι₀ ιₚ → ℝ
  /-- Equality constraints `c(w) = 0`. -/
  eqCon : ιEq → VarSpace ι₀ ιₚ → ℝ

namespace VerticalMPCC

variable {ι₀ ιₚ ιEq : Type*}

/-- Active complementarity index set `{i | 0 < w₁ i ∧ w₂ i = 0}`. -/
def indexPosZero (w : VarSpace ι₀ ιₚ) : Set ιₚ :=
  {i | 0 < vecW1 w i ∧ vecW2 w i = 0}

/-- Active complementarity index set `{i | w₁ i = 0 ∧ 0 < w₂ i}`. -/
def indexZeroPos (w : VarSpace ι₀ ιₚ) : Set ιₚ :=
  {i | vecW1 w i = 0 ∧ 0 < vecW2 w i}

/-- Biactive complementarity index set `{i | w₁ i = 0 ∧ w₂ i = 0}`. -/
def indexZeroZero (w : VarSpace ι₀ ιₚ) : Set ιₚ :=
  {i | vecW1 w i = 0 ∧ vecW2 w i = 0}

/-- Definitional unfolding of `VerticalMPCC.indexPosZero`. -/
theorem indexPosZero_def (w : VarSpace ι₀ ιₚ) :
    indexPosZero w = {i | 0 < vecW1 w i ∧ vecW2 w i = 0} := rfl

/-- Definitional unfolding of `VerticalMPCC.indexZeroPos`. -/
theorem indexZeroPos_def (w : VarSpace ι₀ ιₚ) :
    indexZeroPos w = {i | vecW1 w i = 0 ∧ 0 < vecW2 w i} := rfl

/-- Definitional unfolding of `VerticalMPCC.indexZeroZero`. -/
theorem indexZeroZero_def (w : VarSpace ι₀ ιₚ) :
    indexZeroZero w = {i | vecW1 w i = 0 ∧ vecW2 w i = 0} := rfl

@[simp, grind =] theorem mem_indexPosZero_iff (w : VarSpace ι₀ ιₚ) (i : ιₚ) :
    i ∈ indexPosZero w ↔ 0 < vecW1 w i ∧ vecW2 w i = 0 := Iff.rfl

@[simp, grind =] theorem mem_indexZeroPos_iff (w : VarSpace ι₀ ιₚ) (i : ιₚ) :
    i ∈ indexZeroPos w ↔ vecW1 w i = 0 ∧ 0 < vecW2 w i := Iff.rfl

@[simp, grind =] theorem mem_indexZeroZero_iff (w : VarSpace ι₀ ιₚ) (i : ιₚ) :
    i ∈ indexZeroZero w ↔ vecW1 w i = 0 ∧ vecW2 w i = 0 := Iff.rfl

/-- Equality constraint index type of the Scheel–Scholtes relaxed nonlinear program at `wStar`. -/
inductive RelaxedEqIdx (ι₀ ιₚ ιEq : Type*) (wStar : VarSpace ι₀ ιₚ) where
  /-- Original equality constraint `c_i(w) = 0`. -/
  | orig (i : ιEq)
  /-- Fixed first complementarity branch `w_{1,k} = 0` for `k ∈ indexZeroPos wStar`. -/
  | w1Zero (k : {k : ιₚ // k ∈ indexZeroPos wStar})
  /-- Fixed second complementarity branch `w_{2,k} = 0` for `k ∈ indexPosZero wStar`. -/
  | w2Zero (k : {k : ιₚ // k ∈ indexPosZero wStar})

/-- Inequality constraint index type of the Scheel–Scholtes relaxed nonlinear program at `wStar`. -/
inductive RelaxedIneqIdx (ι₀ ιₚ : Type*) (wStar : VarSpace ι₀ ιₚ) where
  /-- Orthant constraint `w_{0,j} ≥ 0`. -/
  | w0Nonneg (j : ι₀)
  /-- Relaxed first complementarity branch `w_{1,k} ≥ 0` on `indexPosZero ∪ indexZeroZero`. -/
  | w1Nonneg (k : {k : ιₚ // k ∈ indexPosZero wStar ∪ indexZeroZero wStar})
  /-- Relaxed second complementarity branch `w_{2,k} ≥ 0` on `indexZeroPos ∪ indexZeroZero`. -/
  | w2Nonneg (k : {k : ιₚ // k ∈ indexZeroPos wStar ∪ indexZeroZero wStar})

/-- Equivalence between `RelaxedEqIdx` and the disjoint sum of its three constructors. -/
def relaxedEqIdxEquiv (wStar : VarSpace ι₀ ιₚ) :
    RelaxedEqIdx ι₀ ιₚ ιEq wStar ≃
      ιEq ⊕ {k : ιₚ // k ∈ indexZeroPos wStar} ⊕ {k : ιₚ // k ∈ indexPosZero wStar} where
  toFun
    | .orig i => .inl i
    | .w1Zero k => .inr (.inl k)
    | .w2Zero k => .inr (.inr k)
  invFun
    | .inl i => .orig i
    | .inr (.inl k) => .w1Zero k
    | .inr (.inr k) => .w2Zero k
  left_inv x := by cases x <;> rfl
  right_inv x := by rcases x with i | k | k <;> rfl

@[simp, grind =] theorem relaxedEqIdxEquiv_symm_inl (wStar : VarSpace ι₀ ιₚ) (i : ιEq) :
    (relaxedEqIdxEquiv wStar).symm (.inl i) = .orig i := rfl

@[simp, grind =] theorem relaxedEqIdxEquiv_symm_inr_inl (wStar : VarSpace ι₀ ιₚ)
    (k : {k : ιₚ // k ∈ indexZeroPos wStar}) :
    (relaxedEqIdxEquiv (ιEq := ιEq) wStar).symm (.inr (.inl k)) = .w1Zero k := rfl

@[simp, grind =] theorem relaxedEqIdxEquiv_symm_inr_inr (wStar : VarSpace ι₀ ιₚ)
    (k : {k : ιₚ // k ∈ indexPosZero wStar}) :
    (relaxedEqIdxEquiv (ιEq := ιEq) wStar).symm (.inr (.inr k)) = .w2Zero k := rfl

/-- Equivalence between `RelaxedIneqIdx` and the disjoint sum of its three constructors. -/
def relaxedIneqIdxEquiv (wStar : VarSpace ι₀ ιₚ) :
    RelaxedIneqIdx ι₀ ιₚ wStar ≃
      ι₀ ⊕ {k : ιₚ // k ∈ indexPosZero wStar ∪ indexZeroZero wStar} ⊕
        {k : ιₚ // k ∈ indexZeroPos wStar ∪ indexZeroZero wStar} where
  toFun
    | .w0Nonneg j => .inl j
    | .w1Nonneg k => .inr (.inl k)
    | .w2Nonneg k => .inr (.inr k)
  invFun
    | .inl j => .w0Nonneg j
    | .inr (.inl k) => .w1Nonneg k
    | .inr (.inr k) => .w2Nonneg k
  left_inv x := by cases x <;> rfl
  right_inv x := by rcases x with j | k | k <;> rfl

@[simp, grind =] theorem relaxedIneqIdxEquiv_symm_inl (wStar : VarSpace ι₀ ιₚ) (j : ι₀) :
    (relaxedIneqIdxEquiv wStar).symm (.inl j) = .w0Nonneg j := rfl

@[simp, grind =] theorem relaxedIneqIdxEquiv_symm_inr_inl (wStar : VarSpace ι₀ ιₚ)
    (k : {k : ιₚ // k ∈ indexPosZero wStar ∪ indexZeroZero wStar}) :
    (relaxedIneqIdxEquiv (ι₀ := ι₀) wStar).symm (.inr (.inl k)) = .w1Nonneg k := rfl

@[simp, grind =] theorem relaxedIneqIdxEquiv_symm_inr_inr (wStar : VarSpace ι₀ ιₚ)
    (k : {k : ιₚ // k ∈ indexZeroPos wStar ∪ indexZeroZero wStar}) :
    (relaxedIneqIdxEquiv (ι₀ := ι₀) wStar).symm (.inr (.inr k)) = .w2Nonneg k := rfl

/-- Canonical `Fintype` instance on `RelaxedEqIdx` whenever `ιₚ` and `ιEq` are finite. -/
noncomputable instance instFintypeRelaxedEqIdx [Finite ιₚ] [Finite ιEq]
    (wStar : VarSpace ι₀ ιₚ) : Fintype (RelaxedEqIdx ι₀ ιₚ ιEq wStar) := by
  classical
  let _ : Fintype ιₚ := Fintype.ofFinite ιₚ
  let _ : Fintype ιEq := Fintype.ofFinite ιEq
  exact Fintype.ofEquiv _ (relaxedEqIdxEquiv wStar).symm

/-- Canonical `Fintype` instance on `RelaxedIneqIdx` whenever `ι₀` and `ιₚ` are finite. -/
noncomputable instance instFintypeRelaxedIneqIdx [Finite ι₀] [Finite ιₚ]
    (wStar : VarSpace ι₀ ιₚ) : Fintype (RelaxedIneqIdx ι₀ ιₚ wStar) := by
  classical
  let _ : Fintype ι₀ := Fintype.ofFinite ι₀
  let _ : Fintype ιₚ := Fintype.ofFinite ιₚ
  exact Fintype.ofEquiv _ (relaxedIneqIdxEquiv wStar).symm

end VerticalMPCC

end MPCC

namespace NCL

/-! ### 4. Primal-Dual Interior-Point Newton Step and Residual Carriers -/

/-- Dual index type `ιEq ⊕ ιₚ` for condensed multiplier directions `(Δλ, Δν₀)`. -/
abbrev DualIdx (ιEq ιₚ : Type*) := ιEq ⊕ ιₚ

/-- Full 9-component primal-dual interior-point Newton direction
`(Δw, Δr, Δt, Δs, Δλ, Δξ, Δν₀, Δν₁, Δν₂)`. -/
@[ext]
structure NewtonStep9 (ι₀ ιₚ ιEq : Type*) where
  /-- Primal direction `Δw = (Δw₀, Δw₁, Δw₂)`. -/
  dw : MPCC.VarIdx ι₀ ιₚ → ℝ
  /-- Equality-regularization direction `Δr`. -/
  dr : ιEq → ℝ
  /-- Complementarity-regularization direction `Δt`. -/
  dt : ιₚ → ℝ
  /-- Interior-point slack direction `Δs`. -/
  ds : ιₚ → ℝ
  /-- Equality-multiplier direction `Δλ`. -/
  dlam : ιEq → ℝ
  /-- Orthant-multiplier direction `Δξ` for `w₀ ≥ 0`. -/
  dxi : ι₀ → ℝ
  /-- Complementarity-product multiplier direction `Δν₀` for `W₁ W₂ e ≤ t`. -/
  dnu0 : ιₚ → ℝ
  /-- Orthant-multiplier direction `Δν₁` for `w₁ ≥ 0`. -/
  dnu1 : ιₚ → ℝ
  /-- Orthant-multiplier direction `Δν₂` for `w₂ ≥ 0`. -/
  dnu2 : ιₚ → ℝ

/-- Right-hand-side residuals of the 9-block primal-dual barrier-KKT system prior to Schur
condensation. -/
@[ext]
structure BarrierResiduals (ι₀ ιₚ ιEq : Type*) where
  /-- Stationarity residual with respect to `w`. -/
  resW : MPCC.VarIdx ι₀ ιₚ → ℝ
  /-- Stationarity residual `λ^{(n)} + ρ r - λ` with respect to `r`. -/
  resR : ιEq → ℝ
  /-- Stationarity residual `ν₀^{(n)} + ρ t - ν₀` with respect to `t`. -/
  resT : ιₚ → ℝ
  /-- Primal equality residual `c(w) - r`. -/
  resC : ιEq → ℝ
  /-- Slack definition residual `W₁ W₂ e - t + s`. -/
  resSlack : ιₚ → ℝ
  /-- Barrier complementarity residual `W₀ Ξ e - μ e`. -/
  resCompW0 : ι₀ → ℝ
  /-- Barrier complementarity residual `S V₀ e - μ e`. -/
  resCompS : ιₚ → ℝ
  /-- Barrier complementarity residual `W₁ V₁ e - μ e`. -/
  resCompW1 : ιₚ → ℝ
  /-- Barrier complementarity residual `W₂ V₂ e - μ e`. -/
  resCompW2 : ιₚ → ℝ

end NCL

end Papers.arxiv_2510_13333
