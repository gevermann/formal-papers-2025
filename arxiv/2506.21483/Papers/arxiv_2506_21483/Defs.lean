module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jennifer Werner, Jochen Schmid, Lorenz T.
   Biegler, Michael Bortz, "An equation-based batch distillation simulation to evaluate the
   effect of multiplicities in thermodynamic activity coefficients", arXiv:2506.21483v1,
   https://arxiv.org/abs/2506.21483v1, DOI: https://doi.org/10.1016/j.fluid.2025.114465. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
/- Copyright (c) 2026 The Formal Papers contributors. All rights reserved. Apache-2.0 LICENSE. -/
public import Mathlib.Analysis.Calculus.ContDiff.Defs
/-! # Core Definitions for Batch Distillation MESH Equations (`arXiv:2506.21483v1`) -/
public section
namespace Papers.arxiv_2506_21483
open BigOperators

/-- Thermodynamic submodels (`ass:submodels`): VLE mole fractions, enthalpies, and holdup. -/
@[ext] structure ColumnLaws (C : ℕ) where
  /-- Equilibrium vapor mole fraction `f_{vle,i}(P, T, x)`. -/
  fvle : Fin C → ℝ → ℝ → (Fin C → ℝ) → ℝ
  /-- Liquid molar enthalpy `f_{hl}(T, x)`. -/ fhl : ℝ → (Fin C → ℝ) → ℝ
  /-- Vapor molar enthalpy `f_{hv}(T, y)`. -/ fhv : ℝ → (Fin C → ℝ) → ℝ
  /-- Stage liquid holdup `f_{holdup}(L)`. -/ fhold : ℝ → ℝ

section Submodels
variable {C : ℕ}
/-- Continuous differentiability (`ass:submodels`) on open domains. -/
@[expose] def LawsC1On (laws : ColumnLaws C) (Ufvle : Set (ℝ × ℝ × (Fin C → ℝ)))
    (Ufhl Ufhv : Set (ℝ × (Fin C → ℝ))) (Ufhold : Set ℝ) : Prop :=
  IsOpen Ufvle ∧ IsOpen Ufhl ∧ IsOpen Ufhv ∧ IsOpen Ufhold ∧
  (∀ i, ContDiffOn ℝ 1 (fun q : ℝ × ℝ × (Fin C → ℝ) ↦ laws.fvle i q.1 q.2.1 q.2.2) Ufvle) ∧
  ContDiffOn ℝ 1 (fun q : ℝ × (Fin C → ℝ) ↦ laws.fhl q.1 q.2) Ufhl ∧
  ContDiffOn ℝ 1 (fun q : ℝ × (Fin C → ℝ) ↦ laws.fhv q.1 q.2) Ufhv ∧
  ContDiffOn ℝ 1 laws.fhold Ufhold

/-- Pressure partial derivative `∂_P f_{vle,i}(P, T, x)`. -/
@[expose] noncomputable def partialPvle (laws : ColumnLaws C) (i : Fin C) (P T : ℝ)
    (x : Fin C → ℝ) : ℝ := deriv (fun p ↦ laws.fvle i p T x) P
/-- Temperature partial derivative `∂_T f_{vle,i}(P, T, x)`. -/
@[expose] noncomputable def partialTvle (laws : ColumnLaws C) (i : Fin C) (P T : ℝ)
    (x : Fin C → ℝ) : ℝ := deriv (fun t ↦ laws.fvle i P t x) T
/-- Composition partial derivatives `∂_x f_{vle,i}(P, T, x)`. -/
@[expose] noncomputable def partialXvle (laws : ColumnLaws C) (i : Fin C) (P T : ℝ)
    (x : Fin C → ℝ) : Fin C → ℝ :=
  fun k ↦ deriv (fun s : ℝ ↦ laws.fvle i P T (x + s • Pi.single k (1 : ℝ))) 0
/-- Temperature partial derivative `∂_T f_{hl}(T, x)`. -/
@[expose] noncomputable def partialThl (laws : ColumnLaws C) (T : ℝ) (x : Fin C → ℝ) : ℝ :=
  deriv (fun t ↦ laws.fhl t x) T
/-- Composition partial derivatives `∂_x f_{hl}(T, x)`. -/
@[expose] noncomputable def partialXhl (laws : ColumnLaws C) (T : ℝ) (x : Fin C → ℝ) :
    Fin C → ℝ :=
  fun k ↦ deriv (fun s : ℝ ↦ laws.fhl T (x + s • Pi.single k (1 : ℝ))) 0
/-- Derivative `f_{holdup}'(L)` of the stage holdup law. -/
@[expose] noncomputable def derivHold (laws : ColumnLaws C) (L : ℝ) : ℝ := deriv laws.fhold L

/-- Coefficient vector `a(P, T, x)` (`eq:a(P,T,x)-def`). -/
@[expose] noncomputable def aVec (laws : ColumnLaws C) (P T : ℝ) (x : Fin C → ℝ) : Fin C → ℝ :=
  fun k ↦ partialXhl laws T x k - partialThl laws T x *
    (∑ i : Fin C, partialXvle laws i P T x k) / (∑ i : Fin C, partialTvle laws i P T x)

/-- Coefficient scalar `b(P, T, x)` (`eq:b(P,T,x)-def`). -/
@[expose] noncomputable def bScalar (laws : ColumnLaws C) (P T : ℝ) (x : Fin C → ℝ) : ℝ :=
  -partialThl laws T x * (∑ i : Fin C, partialPvle laws i P T x) /
    (∑ i : Fin C, partialTvle laws i P T x)
end Submodels

/-- Time-dependent control inputs `u = (ε, P, Q, T^{cond})` (`sec:setting`). -/
@[ext] structure ColumnControls where
  /-- Efflux ratio `ε(t)`. -/ eps : ℝ → ℝ
  /-- Column pressure `P(t)`. -/ P : ℝ → ℝ
  /-- Reboiler heat duty `Q(t)`. -/ Q : ℝ → ℝ
  /-- Condenser temperature `T^{cond}(t)`. -/ Tcond : ℝ → ℝ

/-- State trajectories of an `S`-stage, `C`-component column (`eq:state-variables`). -/
@[ext] structure ColumnTrajectory (S C : ℕ) where
  /-- Stage molar liquid holdup `n^j(t)`. -/ n : Fin S → ℝ → ℝ
  /-- Stage liquid mole fraction `x_i^j(t)`. -/ x : Fin S → Fin C → ℝ → ℝ
  /-- Stage vapor mole fraction `y_i^j(t)`. -/ y : Fin S → Fin C → ℝ → ℝ
  /-- Stage liquid molar enthalpy `H^j(t)`. -/ H : Fin S → ℝ → ℝ
  /-- Stage temperature `T^j(t)`. -/ T : Fin S → ℝ → ℝ
  /-- Liquid downflow rate `L^j(t)`. -/ L : Fin (S - 1) → ℝ → ℝ
  /-- Vapor upflow rate `V^j(t)`. -/ V : Fin S → ℝ → ℝ

/-- Liquid composition vector `x^j(t)` on stage `j`. -/
@[expose] def ColumnTrajectory.xVec {S C : ℕ} (traj : ColumnTrajectory S C) (j : Fin S)
    (t : ℝ) : Fin C → ℝ := fun i ↦ traj.x j i t
/-- Vapor composition vector `y^j(t)` on stage `j`. -/
@[expose] def ColumnTrajectory.yVec {S C : ℕ} (traj : ColumnTrajectory S C) (j : Fin S)
    (t : ℝ) : Fin C → ℝ := fun i ↦ traj.y j i t
/-- Total apparatus molar holdup `n^{app}(t) = ∑_j n^j(t)` (`(547)`). -/
@[expose] def apparatusHoldup {S C : ℕ} (traj : ColumnTrajectory S C) (t : ℝ) : ℝ :=
  ∑ j : Fin S, traj.n j t
/-- Total apparatus molar composition `x^{app}(t) = (∑_j n^j(t) x^j(t)) / n^{app}(t)` (`(549)`). -/
@[expose] noncomputable def apparatusComp {S C : ℕ} (traj : ColumnTrajectory S C) (t : ℝ) :
    Fin C → ℝ := fun i ↦ (∑ j : Fin S, traj.n j t * traj.x j i t) / apparatusHoldup traj t

section StageResiduals
variable {S C : ℕ}

/-- Stage total mole balance RHS (`eq:tot-mole,tot-and-modif-comp-mole-balance`). -/
@[expose] def totMoleVal (eps : ℝ) (L : Fin (S - 1) → ℝ) (V : Fin S → ℝ) (j : Fin S) : ℝ :=
  if j.val = 0 then (if h0 : 0 < S - 1 then L ⟨0, h0⟩ else 0) - V j
  else if hjs : j.val + 1 < S then L ⟨j.val, Nat.lt_sub_of_add_lt hjs⟩ - V j -
    L ⟨j.val - 1, by have := j.isLt; omega⟩ + V ⟨j.val - 1, by have := j.isLt; omega⟩
  else -eps * V j - (if hprev : j.val - 1 < S - 1 then L ⟨j.val - 1, hprev⟩ else 0) +
    V ⟨j.val - 1, by have := j.isLt; omega⟩

/-- Perturbed component mole balance numerator (`eq:comp-mole,x-sum-differentiation-perturbed`). -/
@[expose] def compNumVal (eps : ℝ) (L : Fin (S - 1) → ℝ) (V : Fin S → ℝ)
    (x y δ : Fin S → Fin C → ℝ) (j : Fin S) (i : Fin C) : ℝ :=
  if j.val = 0 then (if h1 : 1 < S then L ⟨0, by omega⟩ * (x ⟨1, h1⟩ i - x j i - δ j i) else 0) -
    V j * (y j i - x j i - δ j i)
  else if hjs : j.val + 1 < S then L ⟨j.val, Nat.lt_sub_of_add_lt hjs⟩ *
      (x ⟨j.val + 1, hjs⟩ i - x j i - δ j i) - V j * (y j i - x j i - δ j i) +
      V ⟨j.val - 1, by have := j.isLt; omega⟩ *
        (y ⟨j.val - 1, by have := j.isLt; omega⟩ i - x j i - δ j i)
  else eps * V j * (x j i + δ j i - y j i) + V ⟨j.val - 1, by have := j.isLt; omega⟩ *
    (y ⟨j.val - 1, by have := j.isLt; omega⟩ i - x j i - δ j i)

/-- Original conservative component mole balance RHS (`eq:comp-mole,original`). -/
@[expose] def origCompVal (eps : ℝ) (L : Fin (S - 1) → ℝ) (V : Fin S → ℝ)
    (x y : Fin S → Fin C → ℝ) (j : Fin S) (i : Fin C) : ℝ :=
  if j.val = 0 then (if h1 : 1 < S then L ⟨0, by omega⟩ * x ⟨1, h1⟩ i else 0) - V j * y j i
  else if hjs : j.val + 1 < S then L ⟨j.val, Nat.lt_sub_of_add_lt hjs⟩ * x ⟨j.val + 1, hjs⟩ i -
    V j * y j i - L ⟨j.val - 1, by have := j.isLt; omega⟩ * x j i +
    V ⟨j.val - 1, by have := j.isLt; omega⟩ * y ⟨j.val - 1, by have := j.isLt; omega⟩ i
  else -eps * V j * y j i - (if hprev : j.val - 1 < S - 1 then L ⟨j.val - 1, hprev⟩ * x j i
    else 0) + V ⟨j.val - 1, by have := j.isLt; omega⟩ * y ⟨j.val - 1, by have := j.isLt; omega⟩ i

/-- Enthalpy balance RHS `\dot{H}^j` (`eq:enth,tot-and-modif-comp-mole-balance`). -/
@[expose] def enthVal (laws : ColumnLaws C) (eps Q Tcond : ℝ) (L : Fin (S - 1) → ℝ)
    (V : Fin S → ℝ) (x y : Fin S → Fin C → ℝ) (T : Fin S → ℝ) (j : Fin S) : ℝ :=
  if j.val = 0 then (if h1 : 1 < S then L ⟨0, by omega⟩ * laws.fhl (T ⟨1, h1⟩) (x ⟨1, h1⟩) else 0)
    - V j * laws.fhv (T j) (y j) + Q
  else if hjs : j.val + 1 < S then L ⟨j.val, Nat.lt_sub_of_add_lt hjs⟩ *
      laws.fhl (T ⟨j.val + 1, hjs⟩) (x ⟨j.val + 1, hjs⟩) - V j * laws.fhv (T j) (y j) -
      L ⟨j.val - 1, by have := j.isLt; omega⟩ * laws.fhl (T j) (x j) +
      V ⟨j.val - 1, by have := j.isLt; omega⟩ *
        laws.fhv (T ⟨j.val - 1, by have := j.isLt; omega⟩) (y ⟨j.val - 1, by have := j.isLt; omega⟩)
  else (1 - eps) * V j * laws.fhl Tcond (y j) - V j * laws.fhv (T j) (y j) -
    (if hprev : j.val - 1 < S - 1 then L ⟨j.val - 1, hprev⟩ * laws.fhl (T j) (x j) else 0) +
    V ⟨j.val - 1, by have := j.isLt; omega⟩ *
      laws.fhv (T ⟨j.val - 1, by have := j.isLt; omega⟩) (y ⟨j.val - 1, by have := j.isLt; omega⟩)

/-- Auxiliary algebraic residual `aux_\delta^j` (`(28)`). -/
@[expose] noncomputable def auxVal (eps : ℝ) (L : Fin (S - 1) → ℝ) (V : Fin S → ℝ)
    (x y δ : Fin S → Fin C → ℝ) (n : Fin S → ℝ) (j : Fin S) : ℝ :=
  (∑ i : Fin C, compNumVal eps L V x y δ j i) / n j

/-- Algebraicized enthalpy balance residual `aebal^j` (`eq:enth,y-sum-differentiation`). -/
@[expose] noncomputable def aebalVal (laws : ColumnLaws C) (eps P Q Tcond Pdot : ℝ)
    (n : Fin S → ℝ) (L : Fin (S - 1) → ℝ) (V : Fin S → ℝ)
    (x y : Fin S → Fin C → ℝ) (T : Fin S → ℝ) (j : Fin S) : ℝ :=
  totMoleVal eps L V j * laws.fhl (T j) (x j) +
    (∑ i : Fin C, aVec laws P (T j) (x j) i * compNumVal eps L V x y 0 j i) +
    n j * bScalar laws P (T j) (x j) * Pdot - enthVal laws eps Q Tcond L V x y T j

/-- Stage total mole balance RHS evaluated along trajectory `traj` at time `t`. -/
@[expose] def totMoleRHS (ctrl : ColumnControls) (traj : ColumnTrajectory S C) (j : Fin S)
    (t : ℝ) : ℝ := totMoleVal (ctrl.eps t) (fun k ↦ traj.L k t) (fun k ↦ traj.V k t) j
/-- Perturbed component mole balance RHS evaluated along trajectory `traj` at time `t`. -/
@[expose] noncomputable def compMoleRHS (ctrl : ColumnControls) (traj : ColumnTrajectory S C)
    (δ : Fin S → Fin C → ℝ) (j : Fin S) (i : Fin C) (t : ℝ) : ℝ :=
  compNumVal (ctrl.eps t) (fun k ↦ traj.L k t) (fun k ↦ traj.V k t)
    (fun k m ↦ traj.x k m t) (fun k m ↦ traj.y k m t) δ j i / traj.n j t
/-- Conservative component mole balance RHS evaluated along trajectory `traj` at time `t`. -/
@[expose] def origCompMoleRHS (ctrl : ColumnControls) (traj : ColumnTrajectory S C)
    (j : Fin S) (i : Fin C) (t : ℝ) : ℝ :=
  origCompVal (ctrl.eps t) (fun k ↦ traj.L k t) (fun k ↦ traj.V k t)
    (fun k m ↦ traj.x k m t) (fun k m ↦ traj.y k m t) j i
/-- Stage enthalpy balance RHS evaluated along trajectory `traj` at time `t`. -/
@[expose] def enthRHS (laws : ColumnLaws C) (ctrl : ColumnControls) (traj : ColumnTrajectory S C)
    (j : Fin S) (t : ℝ) : ℝ :=
  enthVal laws (ctrl.eps t) (ctrl.Q t) (ctrl.Tcond t) (fun k ↦ traj.L k t)
    (fun k ↦ traj.V k t) (fun k m ↦ traj.x k m t) (fun k m ↦ traj.y k m t) (fun k ↦ traj.T k t) j

end StageResiduals

section SolutionPredicates
variable {S C : ℕ}

/-- Solution to the basic conservative DAE system (`app:simple-equivalences`). -/
structure SolvesBasic (laws : ColumnLaws C) (ctrl : ColumnControls)
    (traj : ColumnTrajectory S C) (I : Set ℝ) : Prop where
  nxDeriv : ∀ j i, ∀ t ∈ I, HasDerivWithinAt (fun s ↦ traj.n j s * traj.x j i s)
    (origCompMoleRHS ctrl traj j i t) I t
  HDeriv : ∀ j, ∀ t ∈ I, HasDerivWithinAt (traj.H j) (enthRHS laws ctrl traj j t) I t
  ysum : ∀ j, ∀ t ∈ I, (∑ i : Fin C, traj.y j i t) = 1
  xsum : ∀ j, ∀ t ∈ I, (∑ i : Fin C, traj.x j i t) = 1
  ydef : ∀ j i, ∀ t ∈ I, traj.y j i t = laws.fvle i (ctrl.P t) (traj.T j t) (traj.xVec j t)
  edef : ∀ j, ∀ t ∈ I, traj.H j t = traj.n j t * laws.fhl (traj.T j t) (traj.xVec j t)
  holdup : ∀ j : Fin (S - 1), ∀ t ∈ I, traj.n ⟨j.val + 1, by omega⟩ t = laws.fhold (traj.L j t)

/-- Solution to the modified basic DAE system (`sec:system-equations`). -/
structure SolvesModBasic (laws : ColumnLaws C) (ctrl : ColumnControls)
    (traj : ColumnTrajectory S C) (I : Set ℝ) : Prop where
  nDeriv : ∀ j, ∀ t ∈ I, HasDerivWithinAt (traj.n j) (totMoleRHS ctrl traj j t) I t
  xDeriv : ∀ j i, ∀ t ∈ I, HasDerivWithinAt (traj.x j i) (compMoleRHS ctrl traj 0 j i t) I t
  HDeriv : ∀ j, ∀ t ∈ I, HasDerivWithinAt (traj.H j) (enthRHS laws ctrl traj j t) I t
  xsum : ∀ j, ∀ t ∈ I, (∑ i : Fin C, traj.x j i t) = 1
  ydef : ∀ j i, ∀ t ∈ I, traj.y j i t = laws.fvle i (ctrl.P t) (traj.T j t) (traj.xVec j t)
  edef : ∀ j, ∀ t ∈ I, traj.H j t = traj.n j t * laws.fhl (traj.T j t) (traj.xVec j t)
  holdup : ∀ j : Fin (S - 1), ∀ t ∈ I, traj.n ⟨j.val + 1, by omega⟩ t = laws.fhold (traj.L j t)

/-- Solution to the perturbed index-reduced DAE system (`eq:ode,perturbed`–`eq:alg,perturbed`). -/
structure SolvesPerturbed (laws : ColumnLaws C) (ctrl : ColumnControls)
    (traj : ColumnTrajectory S C) (δ : Fin S → Fin C → ℝ) (I : Set ℝ) : Prop where
  nDeriv : ∀ j, ∀ t ∈ I, HasDerivWithinAt (traj.n j) (totMoleRHS ctrl traj j t) I t
  xDeriv : ∀ (j : Fin S) (i : Fin (C - 1)), ∀ t ∈ I,
    HasDerivWithinAt (traj.x j ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.sub_le C 1)⟩)
      (compMoleRHS ctrl traj δ j ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.sub_le C 1)⟩ t) I t
  HDeriv : ∀ j, ∀ t ∈ I, HasDerivWithinAt (traj.H j) (enthRHS laws ctrl traj j t) I t
  xsum : ∀ j, ∀ t ∈ I, (∑ i : Fin C, traj.x j i t) = 1
  ydef : ∀ j i, ∀ t ∈ I, traj.y j i t = laws.fvle i (ctrl.P t) (traj.T j t) (traj.xVec j t)
  edef : ∀ j, ∀ t ∈ I, traj.H j t = traj.n j t * laws.fhl (traj.T j t) (traj.xVec j t)
  holdup : ∀ j : Fin (S - 1), ∀ t ∈ I, traj.n ⟨j.val + 1, by omega⟩ t = laws.fhold (traj.L j t)
  auxZero : ∀ j, ∀ t ∈ I, auxVal (ctrl.eps t) (fun k ↦ traj.L k t) (fun k ↦ traj.V k t)
    (fun k m ↦ traj.x k m t) (fun k m ↦ traj.y k m t) δ (fun k ↦ traj.n k t) j = 0
/-- Solution to the intermediary unperturbed system (`δ = 0`, eqs. `(19)`–`(20)`). -/
abbrev SolvesUnpert (laws : ColumnLaws C) (ctrl : ColumnControls)
    (traj : ColumnTrajectory S C) (I : Set ℝ) : Prop := SolvesPerturbed laws ctrl traj 0 I
/-- Solution to the slack-relaxed index-reduced DAE system (`eq:ode,relaxed`–`eq:alg,relaxed`). -/
structure SolvesRelaxed (laws : ColumnLaws C) (ctrl : ColumnControls)
    (traj : ColumnTrajectory S C) (slack : Fin S → ℝ → ℝ) (I : Set ℝ) : Prop where
  unpert : SolvesUnpert laws ctrl traj I
  slackEq : ∀ j, ∀ t ∈ I, (∑ i : Fin C, traj.y j i t) = 1 + slack j t
/-- Solution to the traditional vapor-summation index-reduced DAE system (`(A.11)`–`(A.17)`). -/
structure SolvesAlternative (laws : ColumnLaws C) (ctrl : ColumnControls)
    (traj : ColumnTrajectory S C) (I : Set ℝ) : Prop where
  ctrlPdiff : ∀ t ∈ I, DifferentiableWithinAt ℝ ctrl.P I t
  nDeriv : ∀ j, ∀ t ∈ I, HasDerivWithinAt (traj.n j) (totMoleRHS ctrl traj j t) I t
  xDeriv : ∀ (j : Fin S) (i : Fin (C - 1)), ∀ t ∈ I,
    HasDerivWithinAt (traj.x j ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.sub_le C 1)⟩)
      (compMoleRHS ctrl traj 0 j ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.sub_le C 1)⟩ t) I t
  aebal : ∀ j, ∀ t ∈ I, aebalVal laws (ctrl.eps t) (ctrl.P t) (ctrl.Q t) (ctrl.Tcond t)
    (derivWithin ctrl.P I t) (fun k ↦ traj.n k t) (fun k ↦ traj.L k t)
    (fun k ↦ traj.V k t) (fun k m ↦ traj.x k m t) (fun k m ↦ traj.y k m t)
    (fun k ↦ traj.T k t) j = 0
  xsum : ∀ j, ∀ t ∈ I, (∑ i : Fin C, traj.x j i t) = 1
  ydef : ∀ j i, ∀ t ∈ I, traj.y j i t = laws.fvle i (ctrl.P t) (traj.T j t) (traj.xVec j t)
  edef : ∀ j, ∀ t ∈ I, traj.H j t = traj.n j t * laws.fhl (traj.T j t) (traj.xVec j t)
  holdup : ∀ j : Fin (S - 1), ∀ t ∈ I, traj.n ⟨j.val + 1, by omega⟩ t = laws.fhold (traj.L j t)
  ysumVle : ∀ j, ∀ t ∈ I, (∑ i : Fin C, laws.fvle i (ctrl.P t) (traj.T j t) (traj.xVec j t)) = 1
end SolutionPredicates
end Papers.arxiv_2506_21483
