module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amlan Sinha, Ryne Beeson, "Bi-Level Optimal
   Control Framework For Missed-Thrust-Design With First-Order Bounds On Maximum
   Missed-Thrust-Duration", arXiv:2512.18984, https://arxiv.org/abs/2512.18984v1. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_18984.ProblemFormulation
public import PaperLib.Optimization.Bilevel.DualReformulation
public import PaperLib.Optimization.NonlinearProgramming.MFCQ
public import Mathlib.LinearAlgebra.Matrix.PosDef

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Coupled Bi-Level Programs, Single-Level MPCC Reformulation, and Discrete MTE LQR LICQ

Formalizes `CoupledParamProgram`, dual/MPCC projections, `coupledFollowerNLP`, canonical fiber
`CoupledParamProgram.fiber`, copy-variable lift `toSplitParamProgram`, coupled §3.2 results
(`sections/methodology.tex`), general MPCC MFCQ failure, and the discrete MTE LQR follower
(`mteDiscreteFollowerProgram`, §5.2 `sections/experimental_results.tex`) with convexity,
differentiability, affinity, unconditional LICQ (`mteDiscreteFollowerProgram_hasLICQ`), MPCC
equivalence, multiplier uniqueness, and 2-step 1D witness
(`exists_mteDiscreteFollowerProgram_bilevel_and_mpcc_witness`).

## Formalization Notes

None.
-/

@[expose] public section

open Filter Set
open scoped BigOperators Matrix Topology

namespace Papers.arxiv_2512_18984

/-! ### 1. Fully Coupled Parametric Bilevel Programs and Dual/MPCC API -/

/-- Fully coupled parametric lower-level program with upper set `upperSet : Set X`, objective
`obj : X → Y → ℝ`, inequalities `ineqCon x j y ≤ 0`, and equalities `eqCon x i y = 0`. -/
@[ext]
structure CoupledParamProgram (X Y ιIneq ιEq : Type*) where
  /-- Upper-level feasible decision set. -/
  upperSet : Set X
  /-- Coupled lower-level objective function `obj x y`. -/
  obj : X → Y → ℝ
  /-- Coupled lower-level inequality constraints (`ineqCon x j y ≤ 0`). -/
  ineqCon : X → ιIneq → Y → ℝ
  /-- Coupled lower-level equality constraints (`eqCon x i y = 0`). -/
  eqCon : X → ιEq → Y → ℝ

namespace CoupledParamProgram

section CoreDefs
variable {X Y ιIneq ιEq : Type*} (P : CoupledParamProgram X Y ιIneq ιEq)

/-- Follower feasibility at `x`: all equalities vanish and all inequalities are nonpositive. -/
def IsFollowerFeasible (x : X) (y : Y) : Prop :=
  (∀ i, P.eqCon x i y = 0) ∧ (∀ j, P.ineqCon x j y ≤ 0)
theorem isFollowerFeasible_def (x y) :
    P.IsFollowerFeasible x y = ((∀ i, P.eqCon x i y = 0) ∧ (∀ j, P.ineqCon x j y ≤ 0)) := rfl
@[simp, grind =] theorem isFollowerFeasible_iff (x y) :
    P.IsFollowerFeasible x y ↔ (∀ i, P.eqCon x i y = 0) ∧ (∀ j, P.ineqCon x j y ≤ 0) := Iff.rfl
/-- The follower feasible set `{y | P.IsFollowerFeasible x y}` at `x`. -/
def followerFeasibleSet (x : X) : Set Y := {y | P.IsFollowerFeasible x y}
theorem followerFeasibleSet_def (x) :
    P.followerFeasibleSet x = {y | P.IsFollowerFeasible x y} := rfl
@[simp, grind =] theorem mem_followerFeasibleSet_iff {x y} :
    y ∈ P.followerFeasibleSet x ↔ P.IsFollowerFeasible x y := Iff.rfl
/-- The optimal value `Φ(x) = inf {Q(x, y) | y ∈ F(x)}` of the lower-level program in `EReal`. -/
noncomputable def followerOptVal (x : X) : EReal :=
  sInf ((fun y : Y ↦ (P.obj x y : EReal)) '' P.followerFeasibleSet x)
theorem followerOptVal_def (x) :
    P.followerOptVal x = sInf ((fun y : Y ↦ (P.obj x y : EReal)) '' P.followerFeasibleSet x) :=
  rfl
/-- Universal lower-bound characterization of `CoupledParamProgram.followerOptVal` in `EReal`. -/
theorem le_followerOptVal_iff {x} {r : EReal} :
    r ≤ P.followerOptVal x ↔ ∀ y, P.IsFollowerFeasible x y → r ≤ (P.obj x y : EReal) := by
  rw [followerOptVal_def, le_sInf_iff, Set.forall_mem_image]; rfl
/-- Every follower-feasible point upper-bounds `CoupledParamProgram.followerOptVal`. -/
theorem followerOptVal_le_of_isFollowerFeasible {x y} (hy : P.IsFollowerFeasible x y) :
    P.followerOptVal x ≤ (P.obj x y : EReal) := sInf_le ⟨y, hy, rfl⟩
/-- The optimal follower response set `S(x) = argmin {Q(x, y) | y ∈ F(x)}`. -/
def followerResponse (x : X) : Set Y :=
  {y | P.IsFollowerFeasible x y ∧ ∀ y', P.IsFollowerFeasible x y' → P.obj x y ≤ P.obj x y'}
theorem followerResponse_def (x) : P.followerResponse x =
    {y | P.IsFollowerFeasible x y ∧ ∀ y', P.IsFollowerFeasible x y' → P.obj x y ≤ P.obj x y'} :=
  rfl
@[simp, grind =] theorem mem_followerResponse_iff {x y} : y ∈ P.followerResponse x ↔
    P.IsFollowerFeasible x y ∧ ∀ y', P.IsFollowerFeasible x y' → P.obj x y ≤ P.obj x y' :=
  Iff.rfl
/-- Characterization of `y ∈ P.followerResponse x` via attainment of `P.followerOptVal x`. -/
theorem mem_followerResponse_iff_followerOptVal_eq {x y} : y ∈ P.followerResponse x ↔
    P.IsFollowerFeasible x y ∧ (P.obj x y : EReal) = P.followerOptVal x :=
  ⟨fun ⟨hy, hm⟩ ↦ ⟨hy, le_antisymm ((P.le_followerOptVal_iff).2 fun _ h ↦ EReal.coe_le_coe_iff.2
      (hm _ h)) (P.followerOptVal_le_of_isFollowerFeasible hy)⟩,
    fun ⟨hy, heq⟩ ↦ ⟨hy, fun _ h ↦
      EReal.coe_le_coe_iff.1 (heq ▸ P.followerOptVal_le_of_isFollowerFeasible h)⟩⟩
/-- The bilevel feasible set `{(x, y) | x ∈ P.upperSet ∧ y ∈ P.followerResponse x}`. -/
def bilevelFeasibleSet : Set (X × Y) := {p | p.1 ∈ P.upperSet ∧ p.2 ∈ P.followerResponse p.1}
theorem bilevelFeasibleSet_def :
    P.bilevelFeasibleSet = {p | p.1 ∈ P.upperSet ∧ p.2 ∈ P.followerResponse p.1} := rfl
@[simp, grind =] theorem mem_bilevelFeasibleSet_iff {p : X × Y} :
    p ∈ P.bilevelFeasibleSet ↔ p.1 ∈ P.upperSet ∧ p.2 ∈ P.followerResponse p.1 := Iff.rfl
end CoreDefs

section LagrangianAndDual
variable {X Y ιIneq ιEq : Type*} (P : CoupledParamProgram X Y ιIneq ιEq)
  [Fintype ιIneq] [Fintype ιEq]

/-- Coupled follower Lagrangian `Q(x, y) + ∑ j, u j * G_j(x, y) + ∑ i, v i * H_i(x, y)`. -/
def lagrangian (x : X) (y : Y) (u : ιIneq → ℝ) (v : ιEq → ℝ) : ℝ :=
  P.obj x y + (∑ j, u j * P.ineqCon x j y) + (∑ i, v i * P.eqCon x i y)
theorem lagrangian_def : P.lagrangian = fun x y u v ↦
    P.obj x y + (∑ j, u j * P.ineqCon x j y) + (∑ i, v i * P.eqCon x i y) := rfl
@[simp, grind =] theorem lagrangian_apply (x y u v) : P.lagrangian x y u v =
    P.obj x y + (∑ j, u j * P.ineqCon x j y) + (∑ i, v i * P.eqCon x i y) := rfl
/-- The Lagrangian dual function `d(x, u, v) = inf_{z : Y} L(x, z, u, v)` in `EReal`. -/
noncomputable def dualFun (x : X) (u : ιIneq → ℝ) (v : ιEq → ℝ) : EReal :=
  sInf (Set.range fun z : Y ↦ (P.lagrangian x z u v : EReal))
theorem dualFun_def (x u v) :
    P.dualFun x u v = sInf (Set.range fun z : Y ↦ (P.lagrangian x z u v : EReal)) := rfl
/-- Pointwise lower bound `d(x, u, v) ≤ L(x, z, u, v)`. -/
theorem dualFun_le_lagrangian (x z u v) :
    P.dualFun x u v ≤ (P.lagrangian x z u v : EReal) := sInf_le ⟨z, rfl⟩
/-- Universal lower-bound characterization of `CoupledParamProgram.dualFun`. -/
theorem le_dualFun_iff {x u v} {r : EReal} :
    r ≤ P.dualFun x u v ↔ ∀ z : Y, r ≤ (P.lagrangian x z u v : EReal) := by
  rw [dualFun_def, le_sInf_iff, Set.forall_mem_range]
/-- The dual optimal value `d*(x) = sup_{u ≥ 0, v} d(x, u, v)` in `EReal`. -/
noncomputable def dualOptVal (x : X) : EReal :=
  sSup {r : EReal | ∃ (u : ιIneq → ℝ) (v : ιEq → ℝ), (∀ j, 0 ≤ u j) ∧ P.dualFun x u v = r}
theorem dualOptVal_def (x) : P.dualOptVal x =
    sSup {r : EReal | ∃ (u : ιIneq → ℝ) (v : ιEq → ℝ), (∀ j, 0 ≤ u j) ∧ P.dualFun x u v = r} := rfl
/-- Every nonnegative multiplier pair `(u, v)` lower-bounds `P.dualOptVal x`. -/
theorem dualFun_le_dualOptVal {x} {u : ιIneq → ℝ} (hu : ∀ j, 0 ≤ u j) (v) :
    P.dualFun x u v ≤ P.dualOptVal x := le_sSup ⟨u, v, hu, rfl⟩
/-- Universal upper-bound characterization of `CoupledParamProgram.dualOptVal` in `EReal`. -/
theorem dualOptVal_le_iff {x} {r : EReal} : P.dualOptVal x ≤ r ↔
    ∀ (u : ιIneq → ℝ) (v : ιEq → ℝ), (∀ j, 0 ≤ u j) → P.dualFun x u v ≤ r := by
  rw [dualOptVal_def, sSup_le_iff]
  exact ⟨fun h u v hu ↦ h _ ⟨u, v, hu, rfl⟩, fun h _ ⟨u, v, hu, heq⟩ ↦ heq ▸ h u v hu⟩
/-- The duality gap `τ(x) = Φ(x) - d*(x)` in `EReal`. -/
noncomputable def dualityGap (x : X) : EReal := P.followerOptVal x - P.dualOptVal x
theorem dualityGap_def (x) : P.dualityGap x = P.followerOptVal x - P.dualOptVal x := rfl
/-- The subset `X_D ⊆ X` of upper-level decisions admitting a zero-gap dual certificate. -/
def strongDualSet : Set X := {x ∈ P.upperSet | ∃ (u : ιIneq → ℝ) (v : ιEq → ℝ),
    (∀ j, 0 ≤ u j) ∧ P.dualFun x u v = P.followerOptVal x}
theorem strongDualSet_def : P.strongDualSet = {x ∈ P.upperSet | ∃ (u : ιIneq → ℝ) (v : ιEq → ℝ),
    (∀ j, 0 ≤ u j) ∧ P.dualFun x u v = P.followerOptVal x} := rfl
@[simp, grind =] theorem mem_strongDualSet_iff {x} : x ∈ P.strongDualSet ↔ x ∈ P.upperSet ∧
    ∃ (u : ιIneq → ℝ) (v : ιEq → ℝ), (∀ j, 0 ≤ u j) ∧ P.dualFun x u v = P.followerOptVal x :=
  Iff.rfl
/-- The certifiable subset `{(x, y) | x ∈ P.strongDualSet ∧ y ∈ P.followerResponse x}`. -/
def certifiableSet : Set (X × Y) := {p | p.1 ∈ P.strongDualSet ∧ p.2 ∈ P.followerResponse p.1}
theorem certifiableSet_def :
    P.certifiableSet = {p | p.1 ∈ P.strongDualSet ∧ p.2 ∈ P.followerResponse p.1} := rfl
@[simp, grind =] theorem mem_certifiableSet_iff {p : X × Y} :
    p ∈ P.certifiableSet ↔ p.1 ∈ P.strongDualSet ∧ p.2 ∈ P.followerResponse p.1 := Iff.rfl
/-- `ε`-relaxed Lagrange-dual (LDR) feasibility for `CoupledParamProgram`. -/
def IsLDRFeasibleEps (ε : ℝ) (x : X) (y : Y) (u : ιIneq → ℝ) (v : ιEq → ℝ) : Prop :=
  x ∈ P.upperSet ∧ P.IsFollowerFeasible x y ∧ (∀ j, 0 ≤ u j) ∧
    (P.obj x y : EReal) ≤ P.dualFun x u v + (ε : EReal)
theorem isLDRFeasibleEps_def (ε x y u v) : P.IsLDRFeasibleEps ε x y u v = (x ∈ P.upperSet ∧
    P.IsFollowerFeasible x y ∧ (∀ j, 0 ≤ u j) ∧
    (P.obj x y : EReal) ≤ P.dualFun x u v + (ε : EReal)) := rfl
@[simp, grind =] theorem isLDRFeasibleEps_iff (ε x y u v) : P.IsLDRFeasibleEps ε x y u v ↔
    x ∈ P.upperSet ∧ P.IsFollowerFeasible x y ∧ (∀ j, 0 ≤ u j) ∧
    (P.obj x y : EReal) ≤ P.dualFun x u v + (ε : EReal) := Iff.rfl
/-- Exact (`ε = 0`) LDR feasibility for `CoupledParamProgram`. -/
def IsLDRFeasible (x : X) (y : Y) (u : ιIneq → ℝ) (v : ιEq → ℝ) : Prop :=
  P.IsLDRFeasibleEps 0 x y u v
theorem isLDRFeasible_def (x y u v) : P.IsLDRFeasible x y u v = P.IsLDRFeasibleEps 0 x y u v := rfl
@[simp, grind =] theorem isLDRFeasible_iff (x y u v) :
    P.IsLDRFeasible x y u v ↔ P.IsLDRFeasibleEps 0 x y u v := Iff.rfl
/-- Projection of the `ε`-LDR feasible set onto `(x, y)`. -/
def ldrProjEps (ε : ℝ) : Set (X × Y) := {p | ∃ u v, P.IsLDRFeasibleEps ε p.1 p.2 u v}
theorem ldrProjEps_def (ε) : P.ldrProjEps ε = {p | ∃ u v, P.IsLDRFeasibleEps ε p.1 p.2 u v} := rfl
@[simp, grind =] theorem mem_ldrProjEps_iff {ε} {p : X × Y} :
    p ∈ P.ldrProjEps ε ↔ ∃ u v, P.IsLDRFeasibleEps ε p.1 p.2 u v := Iff.rfl
/-- Projection of the exact LDR feasible set onto `(x, y)`. -/
def ldrProj : Set (X × Y) := P.ldrProjEps 0
theorem ldrProj_def : P.ldrProj = P.ldrProjEps 0 := rfl
@[simp, grind =] theorem mem_ldrProj_iff {p : X × Y} :
    p ∈ P.ldrProj ↔ ∃ u v, P.IsLDRFeasible p.1 p.2 u v := Iff.rfl
end LagrangianAndDual

section ReformulationDefs
variable {X Y ιIneq ιEq : Type*} (P : CoupledParamProgram X Y ιIneq ιEq)
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [Fintype ιIneq] [Fintype ιEq]

/-- KKT-based MPCC feasibility (`eq:general mpcc`). -/
def IsMPCCFeasible (x : X) (y : Y) (u : ιIneq → ℝ) (v : ιEq → ℝ) : Prop :=
  x ∈ P.upperSet ∧ P.IsFollowerFeasible x y ∧ (∀ j, 0 ≤ u j) ∧
    fderiv ℝ (fun w ↦ P.lagrangian x w u v) y = 0 ∧ ∀ j, u j * P.ineqCon x j y = 0
theorem isMPCCFeasible_def (x y u v) : P.IsMPCCFeasible x y u v = (x ∈ P.upperSet ∧
    P.IsFollowerFeasible x y ∧ (∀ j, 0 ≤ u j) ∧ fderiv ℝ (fun w ↦ P.lagrangian x w u v) y = 0 ∧
    ∀ j, u j * P.ineqCon x j y = 0) := rfl
@[simp, grind =] theorem isMPCCFeasible_iff (x y u v) : P.IsMPCCFeasible x y u v ↔
    x ∈ P.upperSet ∧ P.IsFollowerFeasible x y ∧ (∀ j, 0 ≤ u j) ∧
    fderiv ℝ (fun w ↦ P.lagrangian x w u v) y = 0 ∧ ∀ j, u j * P.ineqCon x j y = 0 := Iff.rfl
/-- `ε`-relaxed Wolfe-duality (WDP) feasibility for `CoupledParamProgram`. -/
def IsWDPFeasibleEps (ε : ℝ) (x : X) (y z : Y) (u : ιIneq → ℝ) (v : ιEq → ℝ) : Prop :=
  x ∈ P.upperSet ∧ P.IsFollowerFeasible x y ∧ (∀ j, 0 ≤ u j) ∧
    fderiv ℝ (fun w ↦ P.lagrangian x w u v) z = 0 ∧ P.obj x y - P.lagrangian x z u v ≤ ε
theorem isWDPFeasibleEps_def (ε x y z u v) : P.IsWDPFeasibleEps ε x y z u v = (x ∈ P.upperSet ∧
    P.IsFollowerFeasible x y ∧ (∀ j, 0 ≤ u j) ∧ fderiv ℝ (fun w ↦ P.lagrangian x w u v) z = 0 ∧
    P.obj x y - P.lagrangian x z u v ≤ ε) := rfl
@[simp, grind =] theorem isWDPFeasibleEps_iff (ε x y z u v) : P.IsWDPFeasibleEps ε x y z u v ↔
    x ∈ P.upperSet ∧ P.IsFollowerFeasible x y ∧ (∀ j, 0 ≤ u j) ∧
    fderiv ℝ (fun w ↦ P.lagrangian x w u v) z = 0 ∧ P.obj x y - P.lagrangian x z u v ≤ ε :=
  Iff.rfl
/-- `ε`-relaxed Mond–Weir (MDP) feasibility for `CoupledParamProgram`. -/
def IsMDPFeasibleEps (ε : ℝ) (x : X) (y z : Y) (u : ιIneq → ℝ) (v : ιEq → ℝ) : Prop :=
  x ∈ P.upperSet ∧ P.IsFollowerFeasible x y ∧ (∀ j, 0 ≤ u j) ∧
    fderiv ℝ (fun w ↦ P.lagrangian x w u v) z = 0 ∧ P.obj x y - P.obj x z ≤ ε ∧
    0 ≤ (∑ j, u j * P.ineqCon x j z) + (∑ i, v i * P.eqCon x i z)
theorem isMDPFeasibleEps_def (ε x y z u v) : P.IsMDPFeasibleEps ε x y z u v = (x ∈ P.upperSet ∧
    P.IsFollowerFeasible x y ∧ (∀ j, 0 ≤ u j) ∧ fderiv ℝ (fun w ↦ P.lagrangian x w u v) z = 0 ∧
    P.obj x y - P.obj x z ≤ ε ∧
    0 ≤ (∑ j, u j * P.ineqCon x j z) + (∑ i, v i * P.eqCon x i z)) := rfl
@[simp, grind =] theorem isMDPFeasibleEps_iff (ε x y z u v) : P.IsMDPFeasibleEps ε x y z u v ↔
    x ∈ P.upperSet ∧ P.IsFollowerFeasible x y ∧ (∀ j, 0 ≤ u j) ∧
    fderiv ℝ (fun w ↦ P.lagrangian x w u v) z = 0 ∧ P.obj x y - P.obj x z ≤ ε ∧
    0 ≤ (∑ j, u j * P.ineqCon x j z) + (∑ i, v i * P.eqCon x i z) := Iff.rfl
/-- `ε`-relaxed extended Mond–Weir (eMDP) feasibility for `CoupledParamProgram`. -/
def IsEMDPFeasibleEps (ε : ℝ) (x : X) (y z : Y) (u : ιIneq → ℝ) (v : ιEq → ℝ) : Prop :=
  x ∈ P.upperSet ∧ P.IsFollowerFeasible x y ∧ (∀ j, 0 ≤ u j) ∧
    fderiv ℝ (fun w ↦ P.lagrangian x w u v) z = 0 ∧ P.obj x y - P.obj x z ≤ ε ∧
    (∀ j, 0 ≤ u j * P.ineqCon x j z) ∧ (∀ i, v i * P.eqCon x i z = 0)
theorem isEMDPFeasibleEps_def (ε x y z u v) : P.IsEMDPFeasibleEps ε x y z u v = (x ∈ P.upperSet ∧
    P.IsFollowerFeasible x y ∧ (∀ j, 0 ≤ u j) ∧ fderiv ℝ (fun w ↦ P.lagrangian x w u v) z = 0 ∧
    P.obj x y - P.obj x z ≤ ε ∧
    (∀ j, 0 ≤ u j * P.ineqCon x j z) ∧ (∀ i, v i * P.eqCon x i z = 0)) := rfl
@[simp, grind =] theorem isEMDPFeasibleEps_iff (ε x y z u v) : P.IsEMDPFeasibleEps ε x y z u v ↔
    x ∈ P.upperSet ∧ P.IsFollowerFeasible x y ∧ (∀ j, 0 ≤ u j) ∧
    fderiv ℝ (fun w ↦ P.lagrangian x w u v) z = 0 ∧ P.obj x y - P.obj x z ≤ ε ∧
    (∀ j, 0 ≤ u j * P.ineqCon x j z) ∧ (∀ i, v i * P.eqCon x i z = 0) := Iff.rfl
/-- Projection of the MPCC feasible set onto `(x, y)`. -/
def mpccProj : Set (X × Y) := {p | ∃ u v, P.IsMPCCFeasible p.1 p.2 u v}
theorem mpccProj_def : P.mpccProj = {p | ∃ u v, P.IsMPCCFeasible p.1 p.2 u v} := rfl
@[simp, grind =] theorem mem_mpccProj_iff {p : X × Y} :
    p ∈ P.mpccProj ↔ ∃ u v, P.IsMPCCFeasible p.1 p.2 u v := Iff.rfl
/-- Projection of the `ε`-WDP feasible set onto `(x, y)`. -/
def wdpProjEps (ε : ℝ) : Set (X × Y) := {p | ∃ z u v, P.IsWDPFeasibleEps ε p.1 p.2 z u v}
theorem wdpProjEps_def (ε) :
    P.wdpProjEps ε = {p | ∃ z u v, P.IsWDPFeasibleEps ε p.1 p.2 z u v} := rfl
@[simp, grind =] theorem mem_wdpProjEps_iff {ε} {p : X × Y} :
    p ∈ P.wdpProjEps ε ↔ ∃ z u v, P.IsWDPFeasibleEps ε p.1 p.2 z u v := Iff.rfl
/-- Projection of the `ε`-MDP feasible set onto `(x, y)`. -/
def mdpProjEps (ε : ℝ) : Set (X × Y) := {p | ∃ z u v, P.IsMDPFeasibleEps ε p.1 p.2 z u v}
theorem mdpProjEps_def (ε) :
    P.mdpProjEps ε = {p | ∃ z u v, P.IsMDPFeasibleEps ε p.1 p.2 z u v} := rfl
@[simp, grind =] theorem mem_mdpProjEps_iff {ε} {p : X × Y} :
    p ∈ P.mdpProjEps ε ↔ ∃ z u v, P.IsMDPFeasibleEps ε p.1 p.2 z u v := Iff.rfl
/-- Projection of the `ε`-eMDP feasible set onto `(x, y)`. -/
def emdpProjEps (ε : ℝ) : Set (X × Y) := {p | ∃ z u v, P.IsEMDPFeasibleEps ε p.1 p.2 z u v}
theorem emdpProjEps_def (ε) :
    P.emdpProjEps ε = {p | ∃ z u v, P.IsEMDPFeasibleEps ε p.1 p.2 z u v} := rfl
@[simp, grind =] theorem mem_emdpProjEps_iff {ε} {p : X × Y} :
    p ∈ P.emdpProjEps ε ↔ ∃ z u v, P.IsEMDPFeasibleEps ε p.1 p.2 z u v := Iff.rfl
end ReformulationDefs

/-! ### 2. Canonical Fiber Equivalence and Copy-Variable Lifting -/

section FiberEquivalence
variable {X Y ιIneq ιEq : Type*} (P : CoupledParamProgram X Y ιIneq ιEq)

/-- Canonical fiber of `P` at fixed `x : X`, yielding an `Optimization.Bilevel.ParamProgram`. -/
def fiber (x : X) : Optimization.Bilevel.ParamProgram X Y ιIneq ιEq :=
  ⟨P.upperSet, P.obj x, P.ineqCon x, P.eqCon⟩
theorem fiber_def (x) : P.fiber x = ⟨P.upperSet, P.obj x, P.ineqCon x, P.eqCon⟩ := rfl
@[simp, grind =] theorem fiber_upperSet (x) : (P.fiber x).upperSet = P.upperSet := rfl
@[simp, grind =] theorem fiber_obj (x y) : (P.fiber x).obj y = P.obj x y := rfl
@[simp, grind =] theorem fiber_ineqCon (x j y) : (P.fiber x).ineqCon j y = P.ineqCon x j y := rfl
@[simp, grind =] theorem fiber_eqCon (x x' i y) : (P.fiber x).eqCon x' i y = P.eqCon x' i y := rfl
theorem fiber_isFollowerFeasible_iff (x y) :
    (P.fiber x).IsFollowerFeasible x y ↔ P.IsFollowerFeasible x y := Iff.rfl
theorem fiber_followerFeasibleSet (x) :
    (P.fiber x).followerFeasibleSet x = P.followerFeasibleSet x := rfl
theorem fiber_followerOptVal (x) : (P.fiber x).followerOptVal x = P.followerOptVal x := rfl
theorem fiber_followerResponse (x) : (P.fiber x).followerResponse x = P.followerResponse x := rfl
theorem fiber_mem_bilevelFeasibleSet_iff (x y) :
    (x, y) ∈ (P.fiber x).bilevelFeasibleSet ↔ (x, y) ∈ P.bilevelFeasibleSet := Iff.rfl

section FiberDualAndMPCC
variable [Fintype ιIneq] [Fintype ιEq]
theorem fiber_lagrangian (x y u v) : (P.fiber x).lagrangian x y u v = P.lagrangian x y u v := rfl
theorem fiber_dualFun (x u v) : (P.fiber x).dualFun x u v = P.dualFun x u v := rfl
theorem fiber_dualOptVal (x) : (P.fiber x).dualOptVal x = P.dualOptVal x := rfl
theorem fiber_dualityGap (x) : (P.fiber x).dualityGap x = P.dualityGap x := rfl
theorem fiber_mem_strongDualSet_iff (x) : x ∈ (P.fiber x).strongDualSet ↔ x ∈ P.strongDualSet :=
  Iff.rfl
theorem fiber_mem_certifiableSet_iff (x y) :
    (x, y) ∈ (P.fiber x).certifiableSet ↔ (x, y) ∈ P.certifiableSet := Iff.rfl
theorem fiber_isLDRFeasibleEps_iff (ε x y u v) :
    (P.fiber x).IsLDRFeasibleEps ε x y u v ↔ P.IsLDRFeasibleEps ε x y u v := Iff.rfl
theorem fiber_isLDRFeasible_iff (x y u v) :
    (P.fiber x).IsLDRFeasible x y u v ↔ P.IsLDRFeasible x y u v := Iff.rfl
theorem fiber_mem_ldrProjEps_iff (ε x y) :
    (x, y) ∈ (P.fiber x).ldrProjEps ε ↔ (x, y) ∈ P.ldrProjEps ε := Iff.rfl
theorem fiber_mem_ldrProj_iff (x y) : (x, y) ∈ (P.fiber x).ldrProj ↔ (x, y) ∈ P.ldrProj := Iff.rfl

variable [NormedAddCommGroup Y] [NormedSpace ℝ Y]
theorem fiber_isMPCCFeasible_iff (x y u v) :
    (P.fiber x).IsMPCCFeasible x y u v ↔ P.IsMPCCFeasible x y u v := Iff.rfl
theorem fiber_isWDPFeasibleEps_iff (ε x y z u v) :
    (P.fiber x).IsWDPFeasibleEps ε x y z u v ↔ P.IsWDPFeasibleEps ε x y z u v := Iff.rfl
theorem fiber_isMDPFeasibleEps_iff (ε x y z u v) :
    (P.fiber x).IsMDPFeasibleEps ε x y z u v ↔ P.IsMDPFeasibleEps ε x y z u v := Iff.rfl
theorem fiber_isEMDPFeasibleEps_iff (ε x y z u v) :
    (P.fiber x).IsEMDPFeasibleEps ε x y z u v ↔ P.IsEMDPFeasibleEps ε x y z u v := Iff.rfl
theorem fiber_mem_mpccProj_iff (x y) : (x, y) ∈ (P.fiber x).mpccProj ↔ (x, y) ∈ P.mpccProj :=
  Iff.rfl
theorem fiber_mem_wdpProjEps_iff (ε x y) :
    (x, y) ∈ (P.fiber x).wdpProjEps ε ↔ (x, y) ∈ P.wdpProjEps ε := Iff.rfl
theorem fiber_mem_mdpProjEps_iff (ε x y) :
    (x, y) ∈ (P.fiber x).mdpProjEps ε ↔ (x, y) ∈ P.mdpProjEps ε := Iff.rfl
theorem fiber_mem_emdpProjEps_iff (ε x y) :
    (x, y) ∈ (P.fiber x).emdpProjEps ε ↔ (x, y) ∈ P.emdpProjEps ε := Iff.rfl
end FiberDualAndMPCC
end FiberEquivalence

section CopyVariableLifting
variable {nx : ℕ} {Y ιIneq ιEq : Type*} (P : CoupledParamProgram (Fin nx → ℝ) Y ιIneq ιEq)

/-- Copy-variable lifting of `P` to `Optimization.Bilevel.ParamProgram` on `(Fin nx → ℝ) × Y`
and `ιEq ⊕ Fin nx` with copy constraints `x̂ j - x j = 0`. -/
def toSplitParamProgram :
    Optimization.Bilevel.ParamProgram (Fin nx → ℝ) ((Fin nx → ℝ) × Y) ιIneq (ιEq ⊕ Fin nx) where
  upperSet := P.upperSet
  obj q := P.obj q.1 q.2
  ineqCon j q := P.ineqCon q.1 j q.2
  eqCon x i q := match i with | Sum.inl i₀ => P.eqCon x i₀ q.2 | Sum.inr j => q.1 j - x j
theorem toSplitParamProgram_def : P.toSplitParamProgram =
    ⟨P.upperSet, fun q ↦ P.obj q.1 q.2, fun j q ↦ P.ineqCon q.1 j q.2,
      fun x i q ↦ match i with | Sum.inl i₀ => P.eqCon x i₀ q.2 | Sum.inr j => q.1 j - x j⟩ := rfl
@[simp, grind =] theorem toSplitParamProgram_upperSet :
    P.toSplitParamProgram.upperSet = P.upperSet := rfl
@[simp, grind =] theorem toSplitParamProgram_obj (q) :
    P.toSplitParamProgram.obj q = P.obj q.1 q.2 := rfl
@[simp, grind =] theorem toSplitParamProgram_ineqCon (j q) :
    P.toSplitParamProgram.ineqCon j q = P.ineqCon q.1 j q.2 := rfl
@[simp, grind =] theorem toSplitParamProgram_eqCon_inl (x i q) :
    P.toSplitParamProgram.eqCon x (Sum.inl i) q = P.eqCon x i q.2 := rfl
@[simp, grind =] theorem toSplitParamProgram_eqCon_inr (x j q) :
    P.toSplitParamProgram.eqCon x (Sum.inr j) q = q.1 j - x j := rfl
/-- Exact follower-feasibility equivalence for `toSplitParamProgram`. -/
theorem toSplitParamProgram_isFollowerFeasible_iff (x q) :
    P.toSplitParamProgram.IsFollowerFeasible x q ↔ q.1 = x ∧ P.IsFollowerFeasible x q.2 := by
  rw [Optimization.Bilevel.ParamProgram.isFollowerFeasible_iff, isFollowerFeasible_iff]
  refine ⟨fun ⟨heq, hineq⟩ ↦ ?_, fun ⟨hcopy, heq, hineq⟩ ↦ ?_⟩
  · have hc : q.1 = x := funext fun j ↦ sub_eq_zero.1 (by simpa using heq (Sum.inr j))
    exact ⟨hc, fun i ↦ by simpa using heq (Sum.inl i), fun j ↦ by simpa [hc] using hineq j⟩
  · exact ⟨fun i ↦ by cases i <;> simp [hcopy, heq], fun j ↦ by simpa [hcopy] using hineq j⟩
/-- Exact equality of lower-level optimal value functions under `toSplitParamProgram`. -/
theorem toSplitParamProgram_followerOptVal (x) :
    P.toSplitParamProgram.followerOptVal x = P.followerOptVal x := by
  rw [Optimization.Bilevel.ParamProgram.followerOptVal_def, followerOptVal_def]; congr 1; ext r
  simp only [Set.mem_image, Optimization.Bilevel.ParamProgram.mem_followerFeasibleSet_iff,
    mem_followerFeasibleSet_iff, toSplitParamProgram_isFollowerFeasible_iff,
    toSplitParamProgram_obj]
  exact ⟨fun ⟨⟨_, y⟩, ⟨rfl, hy⟩, h⟩ ↦ ⟨y, hy, h⟩, fun ⟨y, hy, h⟩ ↦ ⟨(x, y), ⟨rfl, hy⟩, h⟩⟩
/-- Exact follower-response equivalence under `toSplitParamProgram`. -/
theorem toSplitParamProgram_followerResponse_iff (x q) :
    q ∈ P.toSplitParamProgram.followerResponse x ↔ q.1 = x ∧ q.2 ∈ P.followerResponse x := by
  rw [Optimization.Bilevel.ParamProgram.mem_followerResponse_iff, mem_followerResponse_iff,
    toSplitParamProgram_isFollowerFeasible_iff]
  refine ⟨fun ⟨⟨hc, hy⟩, hm⟩ ↦ ⟨hc, hy, fun y' hy' ↦ by
    simpa [hc] using hm (x, y') ((P.toSplitParamProgram_isFollowerFeasible_iff x (x, y')).2
      ⟨rfl, hy'⟩)⟩, fun ⟨hc, hy, hm⟩ ↦ ⟨⟨hc, hy⟩, fun q' hq' ↦ by
    obtain ⟨hq1, hq2⟩ := (P.toSplitParamProgram_isFollowerFeasible_iff x q').1 hq'
    simpa [hc, hq1] using hm q'.2 hq2⟩⟩
/-- Exact bilevel-feasibility equivalence under `toSplitParamProgram`. -/
theorem toSplitParamProgram_bilevelFeasibleSet_iff (x y) :
    (x, y) ∈ P.bilevelFeasibleSet ↔ (x, (x, y)) ∈ P.toSplitParamProgram.bilevelFeasibleSet := by
  rw [mem_bilevelFeasibleSet_iff, Optimization.Bilevel.ParamProgram.mem_bilevelFeasibleSet_iff,
    toSplitParamProgram_upperSet, toSplitParamProgram_followerResponse_iff]; simp
/-- Exact value-function inequality equivalence under `toSplitParamProgram`. -/
theorem toSplitParamProgram_valueFun_iff (x y) : (P.obj x y : EReal) ≤ P.followerOptVal x ↔
    (P.toSplitParamProgram.obj (x, y) : EReal) ≤ P.toSplitParamProgram.followerOptVal x := by
  rw [toSplitParamProgram_obj, toSplitParamProgram_followerOptVal]
end CopyVariableLifting
end CoupledParamProgram

/-! ### 3. Coupled §3.2 Value-Function, MPCC, and Constraint Qualification Theorems -/

section CoupledSection32
section ValueFunctionAndCoupledNLP
variable {X Y ιIneq ιEq : Type*}

/-- Value-function membership characterization (§3.2) for `CoupledParamProgram`. -/
theorem coupled_mem_bilevelFeasibleSet_iff_valueFun
    (P : CoupledParamProgram X Y ιIneq ιEq) (x : X) (y : Y) :
    (x, y) ∈ P.bilevelFeasibleSet ↔
      x ∈ P.upperSet ∧ P.IsFollowerFeasible x y ∧ (P.obj x y : EReal) ≤ P.followerOptVal x := by
  rw [P.mem_bilevelFeasibleSet_iff, P.mem_followerResponse_iff_followerOptVal_eq]
  exact and_congr_right fun _ ↦ ⟨fun ⟨hf, heq⟩ ↦ ⟨hf, heq.le⟩,
    fun ⟨hf, hle⟩ ↦ ⟨hf, le_antisymm hle (P.followerOptVal_le_of_isFollowerFeasible hf)⟩⟩

/-- Set equality between `P.bilevelFeasibleSet` and the value-function feasible set. -/
theorem coupled_bilevelFeasibleSet_eq_valueFun_set (P : CoupledParamProgram X Y ιIneq ιEq) :
    P.bilevelFeasibleSet = {p : X × Y | p.1 ∈ P.upperSet ∧ P.IsFollowerFeasible p.1 p.2 ∧
      (P.obj p.1 p.2 : EReal) ≤ P.followerOptVal p.1} :=
  Set.ext fun ⟨x, y⟩ ↦ coupled_mem_bilevelFeasibleSet_iff_valueFun P x y

/-- Minimizing `F_UL` over `P.bilevelFeasibleSet ∩ U_con` matches the value-function problem. -/
theorem coupled_bilevel_isMinOn_iff_valueFun (P : CoupledParamProgram X Y ιIneq ιEq)
    (F_UL : X × Y → ℝ) (U_con : Set (X × Y)) (p : X × Y) :
    IsMinOn F_UL (P.bilevelFeasibleSet ∩ U_con) p ↔
      IsMinOn F_UL ({q : X × Y | q.1 ∈ P.upperSet ∧ P.IsFollowerFeasible q.1 q.2 ∧
        (P.obj q.1 q.2 : EReal) ≤ P.followerOptVal q.1} ∩ U_con) p := by
  rw [coupled_bilevelFeasibleSet_eq_valueFun_set P]

/-- Parametric follower NLP of `P` at `x : X` with inequalities `0 ≤ -P.ineqCon x j y`. -/
def coupledFollowerNLP (P : CoupledParamProgram X Y ιIneq ιEq) (x : X) :
    Optimization.NonlinearProgram Y ιEq ιIneq :=
  ⟨P.obj x, fun i y ↦ P.eqCon x i y, fun j y ↦ -P.ineqCon x j y⟩
theorem coupledFollowerNLP_def (P : CoupledParamProgram X Y ιIneq ιEq) (x : X) :
    coupledFollowerNLP P x = ⟨P.obj x, fun i y ↦ P.eqCon x i y, fun j y ↦ -P.ineqCon x j y⟩ :=
  rfl
@[simp, grind =] theorem coupledFollowerNLP_obj (P : CoupledParamProgram X Y ιIneq ιEq)
    (x : X) (y : Y) : (coupledFollowerNLP P x).obj y = P.obj x y := rfl
@[simp, grind =] theorem coupledFollowerNLP_eqCon (P : CoupledParamProgram X Y ιIneq ιEq)
    (x : X) (i : ιEq) (y : Y) : (coupledFollowerNLP P x).eqCon i y = P.eqCon x i y := rfl
@[simp, grind =] theorem coupledFollowerNLP_ineqCon (P : CoupledParamProgram X Y ιIneq ιEq)
    (x : X) (j : ιIneq) (y : Y) : (coupledFollowerNLP P x).ineqCon j y = -P.ineqCon x j y := rfl

/-- Feasibility of `coupledFollowerNLP P x` coincides with `P.IsFollowerFeasible x`. -/
theorem coupledFollowerNLP_isFeasible_iff (P : CoupledParamProgram X Y ιIneq ιEq) (x : X) (y : Y) :
    (coupledFollowerNLP P x).IsFeasible y ↔ P.IsFollowerFeasible x y := by
  simp only [Optimization.NonlinearProgram.isFeasible_iff,
    CoupledParamProgram.isFollowerFeasible_iff,
    coupledFollowerNLP_eqCon, coupledFollowerNLP_ineqCon, Left.nonneg_neg_iff]

/-- The Lagrangian of `coupledFollowerNLP P x` at `(y, μ, lam)` equals `P.lagrangian x y lam (-μ)`.
-/
theorem coupledFollowerNLP_lagrangian_eq [Fintype ιIneq] [Fintype ιEq]
    (P : CoupledParamProgram X Y ιIneq ιEq) (x : X) (y : Y) (μ : ιEq → ℝ) (lam : ιIneq → ℝ) :
    (coupledFollowerNLP P x).lagrangian y μ lam = P.lagrangian x y lam (-μ) := by
  simp only [Optimization.NonlinearProgram.lagrangian_apply, CoupledParamProgram.lagrangian_apply,
    coupledFollowerNLP_obj, coupledFollowerNLP_eqCon, coupledFollowerNLP_ineqCon, mul_neg,
    Finset.sum_neg_distrib, Pi.neg_apply, neg_mul]; ring
end ValueFunctionAndCoupledNLP

section CoupledConvexMPCCAndLICQ
variable {X Y ιIneq ιEq : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [Fintype ιIneq] [Fintype ιEq]

/-- KKT points of `coupledFollowerNLP P x` correspond to `P.IsMPCCFeasible x y lam (-μ)`. -/
theorem isKKTPoint_coupledFollowerNLP_iff_mpcc (P : CoupledParamProgram X Y ιIneq ιEq)
    {x : X} (hx : x ∈ P.upperSet) {y : Y} (hQ_diff : DifferentiableAt ℝ (P.obj x) y)
    (hG_diff : ∀ j, DifferentiableAt ℝ (P.ineqCon x j) y)
    (hH_diff : ∀ i, DifferentiableAt ℝ (P.eqCon x i) y) (μ : ιEq → ℝ) (lam : ιIneq → ℝ) :
    (coupledFollowerNLP P x).IsKKTPoint y μ lam ↔ P.IsMPCCFeasible x y lam (-μ) := by
  have hL : (fun w ↦ (coupledFollowerNLP P x).lagrangian w μ lam) =
      fun w ↦ P.lagrangian x w lam (-μ) :=
    funext fun w ↦ coupledFollowerNLP_lagrangian_eq P x w μ lam
  rw [Optimization.NonlinearProgram.isKKTPoint_iff_fderiv_lagrangian _ μ lam hQ_diff
      (fun i ↦ hH_diff i) (fun j ↦ (hG_diff j).neg),
    coupledFollowerNLP_isFeasible_iff, hL, CoupledParamProgram.isMPCCFeasible_iff]
  simp only [hx, true_and, coupledFollowerNLP_ineqCon, mul_neg, neg_eq_zero]
  exact ⟨fun ⟨hf, hnn, hcomp, hst⟩ ↦ ⟨hf, hnn, hst, hcomp⟩,
    fun ⟨hf, hnn, hst, hcomp⟩ ↦ ⟨hf, hnn, hcomp, hst⟩⟩

/-- Under fiberwise convexity/differentiability/affinity in `y` at each fixed `x`, MPCC
feasibility implies bilevel feasibility and lifts to WDP, MDP, eMDP, and LDR for all `ε ≥ 0`. -/
theorem coupled_mpcc_implies_bilevel_and_lifts_of_convex (P : CoupledParamProgram X Y ιIneq ιEq)
    (hQ_conv : ∀ x, ConvexOn ℝ Set.univ (P.obj x)) (hQ_diff : ∀ x, Differentiable ℝ (P.obj x))
    (hG_conv : ∀ x j, ConvexOn ℝ Set.univ (P.ineqCon x j))
    (hG_diff : ∀ x j, Differentiable ℝ (P.ineqCon x j))
    (hH_aff : ∀ x i, ∃ (L : Y →L[ℝ] ℝ) (c : ℝ), P.eqCon x i = fun y ↦ L y + c) :
    P.mpccProj = P.certifiableSet ∧ P.mpccProj ⊆ P.bilevelFeasibleSet ∧
      ∀ {x y u v}, P.IsMPCCFeasible x y u v →
        (x, y) ∈ P.bilevelFeasibleSet ∧ x ∈ P.strongDualSet ∧ ∀ ε : ℝ, 0 ≤ ε →
          (x, y) ∈ P.wdpProjEps ε ∧ (x, y) ∈ P.mdpProjEps ε ∧
            (x, y) ∈ P.emdpProjEps ε ∧ (x, y) ∈ P.ldrProjEps ε := by
  have hfib : ∀ x, (P.fiber x).mpccProj = (P.fiber x).certifiableSet := fun x ↦
    (P.fiber x).mpccProj_eq_certifiableSet (hQ_conv x) (hQ_diff x) (hG_conv x) (hG_diff x) hH_aff
  refine ⟨by ext ⟨x, y⟩; rw [← P.fiber_mem_mpccProj_iff, ← P.fiber_mem_certifiableSet_iff, hfib],
    fun ⟨x, y⟩ hp ↦ ?_, fun {x y u v} h ↦ ?_⟩
  · rw [← P.fiber_mem_mpccProj_iff x y, hfib x] at hp
    exact (P.fiber_mem_bilevelFeasibleSet_iff x y).1
      ((P.fiber x).certifiableSet_subset_bilevelFeasibleSet hp)
  · have hcf : (x, y) ∈ (P.fiber x).certifiableSet :=
      (hfib x) ▸ ⟨u, v, (P.fiber_isMPCCFeasible_iff x y u v).2 h⟩
    have hl := ((P.fiber x).exact_lifts_of_mem_strongDualSet hcf.1 hcf.2
      (hQ_diff x) (hG_diff x) hH_aff).2
    refine ⟨(P.fiber_mem_bilevelFeasibleSet_iff x y).1
        ((P.fiber x).certifiableSet_subset_bilevelFeasibleSet hcf),
      (P.fiber_mem_strongDualSet_iff x).1 hcf.1, fun ε hε ↦ ?_⟩
    obtain ⟨h1, h2, h3, h4⟩ := hl ε hε
    exact ⟨(P.fiber_mem_wdpProjEps_iff ε x y).1 h1, (P.fiber_mem_mdpProjEps_iff ε x y).1 h2,
      (P.fiber_mem_emdpProjEps_iff ε x y).1 h3, (P.fiber_mem_ldrProjEps_iff ε x y).1 h4⟩

/-- On a Banach space `Y`, under fiberwise convexity, differentiability, and affinity, MFCQ at all
bilevel-feasible pairs yields `P.mpccProj = P.bilevelFeasibleSet`. -/
theorem coupled_mpccProj_eq_bilevelFeasibleSet_of_hasMFCQ [CompleteSpace Y]
    (P : CoupledParamProgram X Y ιIneq ιEq)
    (hQ_conv : ∀ x, ConvexOn ℝ Set.univ (P.obj x)) (hQ_diff : ∀ x, Differentiable ℝ (P.obj x))
    (hG_conv : ∀ x j, ConvexOn ℝ Set.univ (P.ineqCon x j))
    (hG_diff : ∀ x j, Differentiable ℝ (P.ineqCon x j))
    (hH_aff : ∀ x i, ∃ (L : Y →L[ℝ] ℝ) (c : ℝ), P.eqCon x i = fun y ↦ L y + c)
    (hmfcq : ∀ x y, (x, y) ∈ P.bilevelFeasibleSet → (coupledFollowerNLP P x).HasMFCQ y) :
    P.mpccProj = P.bilevelFeasibleSet := by
  refine subset_antisymm
    ((coupled_mpcc_implies_bilevel_and_lifts_of_convex P
      hQ_conv hQ_diff hG_conv hG_diff hH_aff).2.1) ?_
  rintro ⟨x, y⟩ hbi
  have hmin : IsLocalMinOn (coupledFollowerNLP P x).obj (coupledFollowerNLP P x).feasibleSet y :=
    eventually_nhdsWithin_of_forall fun z hz ↦
      hbi.2.2 z ((coupledFollowerNLP_isFeasible_iff P x z).1 hz)
  have hHs : ∀ i, HasStrictFDerivAt ((coupledFollowerNLP P x).eqCon i)
      (fderiv ℝ ((coupledFollowerNLP P x).eqCon i) y) y := fun i ↦ by
    obtain ⟨L, c, heq⟩ := hH_aff x i
    rw [show (coupledFollowerNLP P x).eqCon i = fun w ↦ L w + c from heq]
    have hs : HasStrictFDerivAt (fun w ↦ L w + c) L y := L.hasStrictFDerivAt.add_const c
    rwa [hs.hasFDerivAt.fderiv]
  have hHd : ∀ i, DifferentiableAt ℝ (P.eqCon x i) y := fun i ↦ by
    obtain ⟨L, c, heq⟩ := hH_aff x i; rw [heq]; exact (L.differentiable.add_const c) y
  obtain ⟨μ, lam, hkkt⟩ := (coupledFollowerNLP P x).exists_isKKTPoint_of_isLocalMinOn_hasMFCQ
    ((coupledFollowerNLP_isFeasible_iff P x y).2 hbi.2.1) hmin (hQ_diff x y) hHs
    (fun j ↦ (hG_diff x j y).neg) (hmfcq x y hbi)
  exact ⟨lam, -μ, (isKKTPoint_coupledFollowerNLP_iff_mpcc P hbi.1 (hQ_diff x y)
    (fun j ↦ hG_diff x j y) hHd μ lam).1 hkkt⟩

/-- LICQ specialization of `coupled_mpccProj_eq_bilevelFeasibleSet_of_hasMFCQ`. -/
theorem coupled_mpccProj_eq_bilevelFeasibleSet_of_hasLICQ [CompleteSpace Y]
    (P : CoupledParamProgram X Y ιIneq ιEq)
    (hQ_conv : ∀ x, ConvexOn ℝ Set.univ (P.obj x)) (hQ_diff : ∀ x, Differentiable ℝ (P.obj x))
    (hG_conv : ∀ x j, ConvexOn ℝ Set.univ (P.ineqCon x j))
    (hG_diff : ∀ x j, Differentiable ℝ (P.ineqCon x j))
    (hH_aff : ∀ x i, ∃ (L : Y →L[ℝ] ℝ) (c : ℝ), P.eqCon x i = fun y ↦ L y + c)
    (hlicq : ∀ x y, (x, y) ∈ P.bilevelFeasibleSet → (coupledFollowerNLP P x).HasLICQ y) :
    P.mpccProj = P.bilevelFeasibleSet :=
  coupled_mpccProj_eq_bilevelFeasibleSet_of_hasMFCQ P hQ_conv hQ_diff hG_conv hG_diff hH_aff
    fun x y h ↦ (hlicq x y h).hasMFCQ

/-- Under lower-level LICQ at `(x, y)`, MPCC Lagrange multipliers `(lam, v)` are unique. -/
theorem coupled_unique_mpcc_multipliers_of_hasLICQ (P : CoupledParamProgram X Y ιIneq ιEq)
    {x : X} {y : Y} (hQ_diff : DifferentiableAt ℝ (P.obj x) y)
    (hG_diff : ∀ j, DifferentiableAt ℝ (P.ineqCon x j) y)
    (hH_diff : ∀ i, DifferentiableAt ℝ (P.eqCon x i) y)
    (hlicq : (coupledFollowerNLP P x).HasLICQ y) {lam₁ lam₂ : ιIneq → ℝ} {v₁ v₂ : ιEq → ℝ}
    (h₁ : P.IsMPCCFeasible x y lam₁ v₁) (h₂ : P.IsMPCCFeasible x y lam₂ v₂) :
    lam₁ = lam₂ ∧ v₁ = v₂ := by
  have hk₁ : (coupledFollowerNLP P x).IsKKTPoint y (-v₁) lam₁ := by
    rwa [isKKTPoint_coupledFollowerNLP_iff_mpcc P h₁.1 hQ_diff hG_diff hH_diff (-v₁) lam₁, neg_neg]
  have hk₂ : (coupledFollowerNLP P x).IsKKTPoint y (-v₂) lam₂ := by
    rwa [isKKTPoint_coupledFollowerNLP_iff_mpcc P h₂.1 hQ_diff hG_diff hH_diff (-v₂) lam₂, neg_neg]
  obtain ⟨hv, hlam⟩ := hk₁.unique_multipliers_of_hasLICQ hlicq hk₂
  exact ⟨hlam, neg_injective hv⟩
end CoupledConvexMPCCAndLICQ
end CoupledSection32

/-! ### 4. General MPCC Failure of MFCQ (§3.2) -/

section MPCCMFCQFailure
private lemma fderiv_mul_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {lam g : E → ℝ} {z : E} (hlam : DifferentiableAt ℝ lam z) (hg : DifferentiableAt ℝ g z) :
    fderiv ℝ (fun w ↦ lam w * g w) z = lam z • fderiv ℝ g z + g z • fderiv ℝ lam z :=
  (hlam.hasFDerivAt.mul hg.hasFDerivAt).fderiv

/-- General MPCC failure of MFCQ at biactive complementarity (`lam z = 0` and `g z = 0`). -/
theorem not_hasMFCQ_of_biactive_mpcc {E ιEq ιIneq : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (P : Optimization.NonlinearProgram E ιEq ιIneq) {z : E} (i₀ : ιEq) (lam g : E → ℝ)
    (heq : P.eqCon i₀ = fun w ↦ lam w * g w) (hlam_diff : DifferentiableAt ℝ lam z)
    (hg_diff : DifferentiableAt ℝ g z) (hlam0 : lam z = 0) (hg0 : g z = 0) : ¬ P.HasMFCQ z := by
  rintro ⟨hindep, -⟩
  exact hindep.ne_zero i₀
    (by rw [heq, fderiv_mul_eq hlam_diff hg_diff, hlam0, hg0, zero_smul, zero_smul, add_zero])

/-- General MPCC failure of MFCQ at all feasible points when `lam ≥ 0`, `-g ≥ 0`, and `lam * g = 0`
are present in `P`. -/
theorem not_hasMFCQ_of_mpcc_complementarity {E ιEq ιIneq : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (P : Optimization.NonlinearProgram E ιEq ιIneq) {z : E} (hz : P.IsFeasible z)
    (i₀ : ιEq) (j₁ j₂ : ιIneq) (lam g : E → ℝ) (heq : P.eqCon i₀ = fun w ↦ lam w * g w)
    (hineq₁ : P.ineqCon j₁ = lam) (hineq₂ : P.ineqCon j₂ = fun w ↦ -g w)
    (hlam_diff : DifferentiableAt ℝ lam z) (hg_diff : DifferentiableAt ℝ g z) :
    ¬ P.HasMFCQ z := by
  have hcomp : lam z * g z = 0 := by have h0 := hz.1 i₀; rwa [heq] at h0
  rcases eq_or_ne (lam z) 0 with hlam0 | hlam_ne
  · rcases eq_or_ne (g z) 0 with hg0 | hg_ne
    · exact not_hasMFCQ_of_biactive_mpcc P i₀ lam g heq hlam_diff hg_diff hlam0 hg0
    · rintro ⟨-, d, hdEq, hdIneq⟩
      have hd₁ : 0 < fderiv ℝ lam z d := by
        have h := hdIneq j₁ (by rw [Optimization.NonlinearProgram.mem_activeSet_iff, hineq₁, hlam0])
        rwa [hineq₁] at h
      have h0 : g z * fderiv ℝ lam z d = 0 := by
        have hi := hdEq i₀
        rw [heq, fderiv_mul_eq hlam_diff hg_diff, hlam0, zero_smul, zero_add] at hi; simpa using hi
      linarith [(mul_eq_zero.1 h0).resolve_left hg_ne]
  · have hg0 : g z = 0 := (mul_eq_zero.1 hcomp).resolve_left hlam_ne
    rintro ⟨-, d, hdEq, hdIneq⟩
    have hj₂ : j₂ ∈ P.activeSet z := by
      rw [Optimization.NonlinearProgram.mem_activeSet_iff, hineq₂]; dsimp only; rw [hg0, neg_zero]
    have hd₂ : 0 < -(fderiv ℝ g z d) := by
      have h := hdIneq j₂ hj₂
      have hn : fderiv ℝ (fun w ↦ -g w) z = -fderiv ℝ g z := hg_diff.hasFDerivAt.neg.fderiv
      rwa [hineq₂, hn, neg_apply] at h
    have h0 : lam z * fderiv ℝ g z d = 0 := by
      have hi := hdEq i₀
      rw [heq, fderiv_mul_eq hlam_diff hg_diff, hg0, zero_smul, add_zero] at hi; simpa using hi
    linarith [(mul_eq_zero.1 h0).resolve_left hlam_ne]

private abbrev R2 := EuclideanSpace ℝ (Fin 2)
private noncomputable abbrev proj2 (i : Fin 2) : StrongDual ℝ R2 := EuclideanSpace.proj (𝕜 := ℝ) i

/-- Concrete planar MPCC witness on `EuclideanSpace ℝ (Fin 2)` (`min x₀ + x₁` s.t. `x₀ ≥ 0`,
`x₁ ≥ 0`, `x₀ * x₁ = 0`) showing MFCQ failure at the biactive global minimizer `(0, 0)`. -/
theorem exists_biactive_mpcc_not_hasMFCQ :
    ∃ (P : Optimization.NonlinearProgram (EuclideanSpace ℝ (Fin 2)) (Fin 1) (Fin 2))
      (z : EuclideanSpace ℝ (Fin 2)),
      P.IsFeasible z ∧ IsMinOn P.obj P.feasibleSet z ∧ z 0 = 0 ∧ z 1 = 0 ∧ ¬ P.HasMFCQ z := by
  let P : Optimization.NonlinearProgram R2 (Fin 1) (Fin 2) :=
    ⟨fun y ↦ y 0 + y 1, fun _ y ↦ y 0 * y 1, fun j y ↦ if j = 0 then y 0 else y 1⟩
  refine ⟨P, 0, ⟨fun _ ↦ by simp [P], fun j ↦ by fin_cases j <;> simp [P]⟩, fun y hy ↦ ?_,
    rfl, rfl, not_hasMFCQ_of_biactive_mpcc P 0 (fun y : R2 ↦ y 0) (fun y : R2 ↦ y 1)
      rfl (proj2 0).differentiableAt (proj2 1).differentiableAt rfl rfl⟩
  have h0 : 0 ≤ y 0 := by simpa [P] using hy.2 0
  have h1 : 0 ≤ y 1 := by simpa [P] using hy.2 1
  change (0 : R2) 0 + (0 : R2) 1 ≤ y 0 + y 1; simp; linarith
end MPCCMFCQFailure

/-! ### 5. Discrete MTE LQR Follower Subproblem and Unconditional LICQ -/

section MTEDiscreteFollowerLQR

section MTELQRExplicit
variable {N n m : ℕ} (Q Qf : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ)
  (A : Fin N → Matrix (Fin n) (Fin n) ℝ) (B : Fin N → Matrix (Fin n) (Fin m) ℝ)
  (d : Fin N → Fin n → ℝ) (outageIdx : Finset (Fin N))

/-- Discrete missed-thrust LQR follower subproblem as a `CoupledParamProgram` with upper
parameters `x = ((Xref, Uref), x₀)`, follower variables `y = (Xω, Uω)`, `Empty` inequalities,
and initial, LTV rollout, and missed-thrust outage equalities. -/
def mteDiscreteFollowerProgram :
    CoupledParamProgram
      (((Fin (N + 1) → Fin n → ℝ) × (Fin N → Fin m → ℝ)) × (Fin n → ℝ))
      ((Fin (N + 1) → Fin n → ℝ) × (Fin N → Fin m → ℝ))
      Empty (Fin n ⊕ (Fin N × Fin n) ⊕ ({k : Fin N // k ∈ outageIdx} × Fin m)) where
  upperSet := Set.univ
  obj x y := (∑ k : Fin N,
      ((y.1 k.castSucc - x.1.1 k.castSucc) ⬝ᵥ (Q *ᵥ (y.1 k.castSucc - x.1.1 k.castSucc)) +
        (y.2 k - x.1.2 k) ⬝ᵥ (R *ᵥ (y.2 k - x.1.2 k)))) +
      (y.1 (Fin.last N) - x.1.1 (Fin.last N)) ⬝ᵥ
        (Qf *ᵥ (y.1 (Fin.last N) - x.1.1 (Fin.last N)))
  ineqCon _ j _ := isEmptyElim j
  eqCon x i y := match i with
    | Sum.inl i₀ => y.1 0 i₀ - x.2 i₀
    | Sum.inr (Sum.inl (k, i₀)) => y.1 k.succ i₀ - (A k *ᵥ y.1 k.castSucc + B k *ᵥ y.2 k + d k) i₀
    | Sum.inr (Sum.inr (k, j₀)) => y.2 k.1 j₀

@[simp, grind =] theorem mteDiscreteFollowerProgram_upperSet :
    (mteDiscreteFollowerProgram Q Qf R A B d outageIdx).upperSet = Set.univ := rfl
@[simp, grind =] theorem mteDiscreteFollowerProgram_obj (x y) :
    (mteDiscreteFollowerProgram Q Qf R A B d outageIdx).obj x y =
      (∑ k : Fin N,
        ((y.1 k.castSucc - x.1.1 k.castSucc) ⬝ᵥ (Q *ᵥ (y.1 k.castSucc - x.1.1 k.castSucc)) +
          (y.2 k - x.1.2 k) ⬝ᵥ (R *ᵥ (y.2 k - x.1.2 k)))) +
        (y.1 (Fin.last N) - x.1.1 (Fin.last N)) ⬝ᵥ
          (Qf *ᵥ (y.1 (Fin.last N) - x.1.1 (Fin.last N))) := rfl
@[simp, grind =] theorem mteDiscreteFollowerProgram_ineqCon (x j y) :
    (mteDiscreteFollowerProgram Q Qf R A B d outageIdx).ineqCon x j y = isEmptyElim j := rfl
@[simp, grind =] theorem mteDiscreteFollowerProgram_eqCon_inl (x i₀ y) :
    (mteDiscreteFollowerProgram Q Qf R A B d outageIdx).eqCon x (Sum.inl i₀) y =
      y.1 0 i₀ - x.2 i₀ := rfl
@[simp, grind =] theorem mteDiscreteFollowerProgram_eqCon_inr_inl (x k i₀ y) :
    (mteDiscreteFollowerProgram Q Qf R A B d outageIdx).eqCon x (Sum.inr (Sum.inl (k, i₀))) y =
      y.1 k.succ i₀ - (A k *ᵥ y.1 k.castSucc + B k *ᵥ y.2 k + d k) i₀ := rfl
@[simp, grind =] theorem mteDiscreteFollowerProgram_eqCon_inr_inr (x k j₀ y) :
    (mteDiscreteFollowerProgram Q Qf R A B d outageIdx).eqCon x (Sum.inr (Sum.inr (k, j₀))) y =
      y.2 k.1 j₀ := rfl

/-- Explicit follower feasibility characterization for `mteDiscreteFollowerProgram`. -/
theorem mteDiscreteFollowerProgram_isFollowerFeasible_iff (x y) :
    (mteDiscreteFollowerProgram Q Qf R A B d outageIdx).IsFollowerFeasible x y ↔
      y.1 0 = x.2 ∧ (∀ k : Fin N, y.1 k.succ = A k *ᵥ y.1 k.castSucc + B k *ᵥ y.2 k + d k) ∧
      (∀ k ∈ outageIdx, y.2 k = 0) := by
  rw [CoupledParamProgram.isFollowerFeasible_iff]; constructor
  · rintro ⟨heq, -⟩
    exact ⟨funext fun i ↦ sub_eq_zero.1 (heq (Sum.inl i)),
      fun k ↦ funext fun i ↦ sub_eq_zero.1 (heq (Sum.inr (Sum.inl (k, i)))),
      fun k hk ↦ funext fun j ↦ heq (Sum.inr (Sum.inr (⟨k, hk⟩, j)))⟩
  · rintro ⟨h0, hroll, hout⟩; refine ⟨fun i ↦ ?_, isEmptyElim⟩
    rcases i with i₀ | ⟨k, i₀⟩ | ⟨k, j₀⟩
    · simp [h0]
    · simp [hroll k]
    · simp [hout k.1 k.2]

private noncomputable def mteCoordX (k : Fin (N + 1)) (i : Fin n) :
    ((Fin (N + 1) → Fin n → ℝ) × (Fin N → Fin m → ℝ)) →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i).comp
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (N + 1) ↦ Fin n → ℝ) k).comp
      (ContinuousLinearMap.fst ℝ (Fin (N + 1) → Fin n → ℝ) (Fin N → Fin m → ℝ)))
private noncomputable def mteCoordU (k : Fin N) (j : Fin m) :
    ((Fin (N + 1) → Fin n → ℝ) × (Fin N → Fin m → ℝ)) →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m ↦ ℝ) j).comp
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ Fin m → ℝ) k).comp
      (ContinuousLinearMap.snd ℝ (Fin (N + 1) → Fin n → ℝ) (Fin N → Fin m → ℝ)))
private lemma mteCoordX_apply (k i y) : (mteCoordX (N := N) (n := n) (m := m) k i) y = y.1 k i :=
  rfl
private lemma mteCoordU_apply (k j y) : (mteCoordU (N := N) (n := n) (m := m) k j) y = y.2 k j :=
  rfl

private lemma differentiable_quad_shift {p : ℕ} {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (S : Matrix (Fin p) (Fin p) ℝ) (v : Fin p → Y → ℝ) (ref : Fin p → ℝ)
    (hv : ∀ i, Differentiable ℝ (v i)) :
    Differentiable ℝ (fun y : Y ↦ (fun i ↦ v i y - ref i) ⬝ᵥ (S *ᵥ fun i ↦ v i y - ref i)) := by
  have hc : ∀ i, Differentiable ℝ (fun y : Y ↦ v i y - ref i) := fun i ↦ (hv i).sub_const _
  rw [show (fun y : Y ↦ (fun i ↦ v i y - ref i) ⬝ᵥ (S *ᵥ fun i ↦ v i y - ref i)) =
      fun y ↦ ∑ i : Fin p, (v i y - ref i) * ∑ j : Fin p, S i j * (v j y - ref j) from
    funext fun y ↦ by simp [dotProduct, Matrix.mulVec]]
  exact Differentiable.fun_sum fun i _ ↦
    (hc i).mul (Differentiable.fun_sum fun j _ ↦ (hc j).const_mul (S i j))

/-- Global Fréchet differentiability of the discrete MTE LQR follower objective in `(Xω, Uω)`. -/
theorem mteDiscreteFollowerProgram_differentiable_obj (x) :
    Differentiable ℝ ((mteDiscreteFollowerProgram Q Qf R A B d outageIdx).obj x) := by
  have heq : (mteDiscreteFollowerProgram Q Qf R A B d outageIdx).obj x = fun y ↦
      (∑ k : Fin N, (((fun i ↦ mteCoordX k.castSucc i y - x.1.1 k.castSucc i) ⬝ᵥ
            (Q *ᵥ fun i ↦ mteCoordX k.castSucc i y - x.1.1 k.castSucc i)) +
          ((fun j ↦ mteCoordU k j y - x.1.2 k j) ⬝ᵥ
            (R *ᵥ fun j ↦ mteCoordU k j y - x.1.2 k j)))) +
        ((fun i ↦ mteCoordX (Fin.last N) i y - x.1.1 (Fin.last N) i) ⬝ᵥ
          (Qf *ᵥ fun i ↦ mteCoordX (Fin.last N) i y - x.1.1 (Fin.last N) i)) := funext fun y ↦ rfl
  rw [heq]
  exact (Differentiable.fun_sum fun k _ ↦
      (differentiable_quad_shift Q (fun i ↦ mteCoordX k.castSucc i) (x.1.1 k.castSucc)
          fun i ↦ (mteCoordX k.castSucc i).differentiable).add
        (differentiable_quad_shift R (fun j ↦ mteCoordU k j) (x.1.2 k)
          fun j ↦ (mteCoordU k j).differentiable)).add
    (differentiable_quad_shift Qf (fun i ↦ mteCoordX (Fin.last N) i) (x.1.1 (Fin.last N))
      fun i ↦ (mteCoordX (Fin.last N) i).differentiable)

private noncomputable def mteEqCLM :
    Fin n ⊕ (Fin N × Fin n) ⊕ ({k : Fin N // k ∈ outageIdx} × Fin m) →
      ((Fin (N + 1) → Fin n → ℝ) × (Fin N → Fin m → ℝ)) →L[ℝ] ℝ
  | Sum.inl i₀ => mteCoordX 0 i₀
  | Sum.inr (Sum.inl (k, i₀)) => mteCoordX k.succ i₀ -
      (∑ j : Fin n, A k i₀ j • mteCoordX k.castSucc j) -
      (∑ r : Fin m, B k i₀ r • mteCoordU k r)
  | Sum.inr (Sum.inr (k, j₀)) => mteCoordU k.1 j₀

private lemma mteEqCLM_apply_eq (x i) :
    ∃ c : ℝ, (mteDiscreteFollowerProgram Q Qf R A B d outageIdx).eqCon x i =
      fun y ↦ mteEqCLM A B outageIdx i y + c := by
  rcases i with i₀ | ⟨k, i₀⟩ | ⟨k, j₀⟩
  · exact ⟨-x.2 i₀, funext fun y ↦ by simp [mteEqCLM, mteCoordX_apply, sub_eq_add_neg]⟩
  · refine ⟨-d k i₀, funext fun y ↦ ?_⟩
    simp only [mteDiscreteFollowerProgram_eqCon_inr_inl, mteEqCLM, sub_apply, sum_apply,
      smul_apply, mteCoordX_apply, mteCoordU_apply, smul_eq_mul, Pi.add_apply, Matrix.mulVec,
      dotProduct]; ring
  · exact ⟨0, funext fun y ↦ by simp [mteEqCLM, mteCoordU_apply]⟩

/-- Continuous affinity in `(Xω, Uω)` of every equality constraint of `mteDiscreteFollowerProgram`.
-/
theorem mteDiscreteFollowerProgram_affine_eqCon (x i) :
    ∃ (L : ((Fin (N + 1) → Fin n → ℝ) × (Fin N → Fin m → ℝ)) →L[ℝ] ℝ) (c : ℝ),
      (mteDiscreteFollowerProgram Q Qf R A B d outageIdx).eqCon x i = fun y ↦ L y + c :=
  let ⟨c, hc⟩ := mteEqCLM_apply_eq Q Qf R A B d outageIdx x i
  ⟨mteEqCLM A B outageIdx i, c, hc⟩

/-- Unconditional LICQ of the discrete MTE LQR follower NLP for arbitrary `(A, B, d, outageIdx)`
and every `(x, y)` via block lower-triangular `Pi.single` test vectors. -/
theorem mteDiscreteFollowerProgram_hasLICQ (x y) :
    (coupledFollowerNLP (mteDiscreteFollowerProgram Q Qf R A B d outageIdx) x).HasLICQ y := by
  let P := mteDiscreteFollowerProgram Q Qf R A B d outageIdx
  rw [(coupledFollowerNLP P x).hasLICQ_iff_forall_sum_eq_zero y]
  intro μ lam _ hsum
  have hfderiv : ∀ i, fderiv ℝ ((coupledFollowerNLP P x).eqCon i) y = mteEqCLM A B outageIdx i :=
    fun i ↦ by
    obtain ⟨c, hc⟩ := mteEqCLM_apply_eq Q Qf R A B d outageIdx x i
    rw [show (coupledFollowerNLP P x).eqCon i = fun w ↦ mteEqCLM A B outageIdx i w + c from
      funext fun w ↦ by rw [coupledFollowerNLP_eqCon]; exact congr_fun hc w]
    exact ((mteEqCLM A B outageIdx i).hasFDerivAt.add_const c).fderiv
  have hsum_eval : ∀ (δX : Fin (N + 1) → Fin n → ℝ) (δU : Fin N → Fin m → ℝ),
      (∑ i₀ : Fin n, μ (Sum.inl i₀) * δX 0 i₀) +
      ((∑ k : Fin N, ∑ i₀ : Fin n, μ (Sum.inr (Sum.inl (k, i₀))) *
        (δX k.succ i₀ - (A k *ᵥ δX k.castSucc + B k *ᵥ δU k) i₀)) +
      (∑ k : {k : Fin N // k ∈ outageIdx}, ∑ j₀ : Fin m,
        μ (Sum.inr (Sum.inr (k, j₀))) * δU k.1 j₀)) = 0 := fun δX δU ↦ by
    have hev := congr_arg (fun L : StrongDual ℝ _ ↦ L (δX, δU)) hsum
    simp only [Fintype.sum_empty, add_zero, hfderiv, Fintype.sum_sum_type,
      Fintype.sum_prod_type, add_apply, sum_apply, smul_apply, smul_eq_mul, zero_apply] at hev
    rw [← hev]; refine congrArg₂ (· + ·) rfl (congrArg₂ (· + ·) ?_ rfl)
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i₀ _ ↦ ?_
    simp only [mteEqCLM, sub_apply, sum_apply, smul_apply, mteCoordX_apply, mteCoordU_apply,
      smul_eq_mul, Pi.add_apply, Matrix.mulVec, dotProduct]; ring
  have hdyn_zero : ∀ r : ℕ, ∀ k₀ : Fin N, N - k₀.1 ≤ r → ∀ i₀ : Fin n,
      μ (Sum.inr (Sum.inl (k₀, i₀))) = 0 := fun r ↦ by
    induction r with
    | zero => intro k₀ hk₀; exact absurd hk₀ (by omega)
    | succ r ih =>
      intro k₀ hk₀ i₀
      let δX : Fin (N + 1) → Fin n → ℝ := Pi.single k₀.succ (Pi.single i₀ 1)
      have hev := hsum_eval δX 0
      have hi : ∑ i : Fin n, μ (Sum.inl i) * δX 0 i = 0 := by simp [δX]
      have ho : ∑ k : {k : Fin N // k ∈ outageIdx}, ∑ j : Fin m,
          μ (Sum.inr (Sum.inr (k, j))) * (0 : Fin N → Fin m → ℝ) k.1 j = 0 := by simp
      rw [hi, ho, zero_add, add_zero] at hev
      have hterm : ∑ k : Fin N, ∑ i : Fin n, μ (Sum.inr (Sum.inl (k, i))) *
          (δX k.succ i - (A k *ᵥ δX k.castSucc + B k *ᵥ (0 : Fin N → Fin m → ℝ) k) i) =
          μ (Sum.inr (Sum.inl (k₀, i₀))) := by
        rw [Finset.sum_eq_single k₀]
        · simp [δX, Pi.single_eq_same, Pi.single_eq_of_ne (Fin.castSucc_lt_succ (i := k₀)).ne,
            Pi.single_apply]
        · intro k _ hkne; rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hkne) with hlt | hgt
          · simp [δX, Pi.single_eq_of_ne (Fin.ne_of_val_ne (by simp; omega) : k.succ ≠ k₀.succ),
              Pi.single_eq_of_ne (Fin.ne_of_val_ne (by simp; omega) : k.castSucc ≠ k₀.succ)]
          · simp [ih k (by omega)]
        · intro hm; exact absurd (Finset.mem_univ k₀) hm
      linarith
  have hdyn : ∀ k : Fin N, ∀ i₀ : Fin n, μ (Sum.inr (Sum.inl (k, i₀))) = 0 :=
    fun k i₀ ↦ hdyn_zero N k (Nat.sub_le N k.1) i₀
  have hinit : ∀ i₀ : Fin n, μ (Sum.inl i₀) = 0 := fun i₀ ↦ by
    have hev := hsum_eval (Pi.single 0 (Pi.single i₀ 1) : Fin (N + 1) → Fin n → ℝ) 0
    simp only [hdyn, zero_mul, Finset.sum_const_zero, Pi.zero_apply, mul_zero, add_zero] at hev
    simpa [Pi.single_apply] using hev
  have hout : ∀ k₀ : {k : Fin N // k ∈ outageIdx}, ∀ j₀ : Fin m,
      μ (Sum.inr (Sum.inr (k₀, j₀))) = 0 := fun k₀ j₀ ↦ by
    have hev := hsum_eval 0 (Pi.single k₀.1 (Pi.single j₀ 1) : Fin N → Fin m → ℝ)
    simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero, zero_add, hdyn, zero_sub,
      zero_mul] at hev
    rw [Finset.sum_eq_single k₀] at hev
    · simpa [Pi.single_apply] using hev
    · intro k _ hne; simp [Pi.single_eq_of_ne (fun h ↦ hne (Subtype.ext h))]
    · intro hm; exact absurd (Finset.mem_univ k₀) hm
  refine ⟨funext fun i ↦ ?_, funext isEmptyElim⟩
  rcases i with i₀ | ⟨k, i₀⟩ | ⟨k, j₀⟩
  · exact hinit i₀
  · exact hdyn k i₀
  · exact hout k j₀

/-- Unconditional uniqueness of the MPCC Lagrange multipliers for `mteDiscreteFollowerProgram`. -/
theorem mteDiscreteFollowerProgram_unique_multipliers {x y lam₁ lam₂ v₁ v₂}
    (h₁ : (mteDiscreteFollowerProgram Q Qf R A B d outageIdx).IsMPCCFeasible x y lam₁ v₁)
    (h₂ : (mteDiscreteFollowerProgram Q Qf R A B d outageIdx).IsMPCCFeasible x y lam₂ v₂) :
    lam₁ = lam₂ ∧ v₁ = v₂ :=
  coupled_unique_mpcc_multipliers_of_hasLICQ
    (mteDiscreteFollowerProgram Q Qf R A B d outageIdx)
    (mteDiscreteFollowerProgram_differentiable_obj Q Qf R A B d outageIdx x y) isEmptyElim
    (fun i ↦ let ⟨L, c, hc⟩ := mteDiscreteFollowerProgram_affine_eqCon Q Qf R A B d outageIdx x i
      hc ▸ (L.differentiableAt.add_const c))
    (mteDiscreteFollowerProgram_hasLICQ Q Qf R A B d outageIdx x y) h₁ h₂
end MTELQRExplicit

private lemma quadForm_convex_step {p : ℕ} {S : Matrix (Fin p) (Fin p) ℝ}
    (hS : S.PosSemidef) (v₁ v₂ : Fin p → ℝ) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : a + b = 1) :
    (a • v₁ + b • v₂) ⬝ᵥ (S *ᵥ (a • v₁ + b • v₂)) ≤
      a * (v₁ ⬝ᵥ (S *ᵥ v₁)) + b * (v₂ ⬝ᵥ (S *ᵥ v₂)) := by
  have hcomm : v₁ ⬝ᵥ (S *ᵥ v₂) = v₂ ⬝ᵥ (S *ᵥ v₁) :=
    hS.isHermitian.isSymm.dotProduct_mulVec_comm (x := v₁) (y := v₂)
  have hnn : 0 ≤ (v₁ - v₂) ⬝ᵥ (S *ᵥ (v₁ - v₂)) := by
    simpa only [star_trivial] using hS.dotProduct_mulVec_nonneg (v₁ - v₂)
  have ha_id : a - a * a = a * b := by linear_combination -a * hab
  have hb_id : b - b * b = a * b := by linear_combination -b * hab
  have hexp : a * (v₁ ⬝ᵥ (S *ᵥ v₁)) + b * (v₂ ⬝ᵥ (S *ᵥ v₂)) -
      (a • v₁ + b • v₂) ⬝ᵥ (S *ᵥ (a • v₁ + b • v₂)) =
      (a * b) * ((v₁ - v₂) ⬝ᵥ (S *ᵥ (v₁ - v₂))) := by
    simp only [Matrix.mulVec_add, Matrix.mulVec_sub, Matrix.mulVec_smul, dotProduct_add,
      dotProduct_sub, add_dotProduct, sub_dotProduct, dotProduct_smul, smul_dotProduct,
      smul_eq_mul, hcomm]
    linear_combination (v₁ ⬝ᵥ (S *ᵥ v₁)) * ha_id + (v₂ ⬝ᵥ (S *ᵥ v₂)) * hb_id
  linarith [mul_nonneg (mul_nonneg ha hb) hnn]

/-- Convexity of the discrete MTE LQR follower objective in `(Xω, Uω)` under `Q, Qf, R ⪰ 0`. -/
theorem mteDiscreteFollowerProgram_convexOn_obj {N n m : ℕ}
    {Q Qf : Matrix (Fin n) (Fin n) ℝ} {R : Matrix (Fin m) (Fin m) ℝ}
    (hQ : Q.PosSemidef) (hQf : Qf.PosSemidef) (hR : R.PosSemidef)
    (A : Fin N → Matrix (Fin n) (Fin n) ℝ) (B : Fin N → Matrix (Fin n) (Fin m) ℝ)
    (d : Fin N → Fin n → ℝ) (outageIdx : Finset (Fin N))
    (x : ((Fin (N + 1) → Fin n → ℝ) × (Fin N → Fin m → ℝ)) × (Fin n → ℝ)) :
    ConvexOn ℝ Set.univ ((mteDiscreteFollowerProgram Q Qf R A B d outageIdx).obj x) := by
  refine ⟨convex_univ, fun y₁ _ y₂ _ a b ha hb hab ↦ ?_⟩
  have hX : ∀ k : Fin (N + 1), (a • y₁ + b • y₂).1 k - x.1.1 k =
      a • (y₁.1 k - x.1.1 k) + b • (y₂.1 k - x.1.1 k) := fun k ↦ funext fun i ↦ by
    simp only [Prod.smul_fst, Prod.fst_add, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    linear_combination x.1.1 k i * hab
  have hU : ∀ k : Fin N, (a • y₁ + b • y₂).2 k - x.1.2 k =
      a • (y₁.2 k - x.1.2 k) + b • (y₂.2 k - x.1.2 k) := fun k ↦ funext fun j ↦ by
    simp only [Prod.smul_snd, Prod.snd_add, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    linear_combination x.1.2 k j * hab
  simp only [mteDiscreteFollowerProgram_obj, smul_eq_mul, mul_add, Finset.mul_sum]
  have hle : ∀ k : Fin N,
      ((a • y₁ + b • y₂).1 k.castSucc - x.1.1 k.castSucc) ⬝ᵥ
          (Q *ᵥ ((a • y₁ + b • y₂).1 k.castSucc - x.1.1 k.castSucc)) +
        ((a • y₁ + b • y₂).2 k - x.1.2 k) ⬝ᵥ (R *ᵥ ((a • y₁ + b • y₂).2 k - x.1.2 k)) ≤
      (a * ((y₁.1 k.castSucc - x.1.1 k.castSucc) ⬝ᵥ (Q *ᵥ (y₁.1 k.castSucc - x.1.1 k.castSucc))) +
        a * ((y₁.2 k - x.1.2 k) ⬝ᵥ (R *ᵥ (y₁.2 k - x.1.2 k)))) +
      (b * ((y₂.1 k.castSucc - x.1.1 k.castSucc) ⬝ᵥ (Q *ᵥ (y₂.1 k.castSucc - x.1.1 k.castSucc))) +
        b * ((y₂.2 k - x.1.2 k) ⬝ᵥ (R *ᵥ (y₂.2 k - x.1.2 k)))) := fun k ↦ by
    rw [hX k.castSucc, hU k]
    linarith [quadForm_convex_step hQ (y₁.1 k.castSucc - x.1.1 k.castSucc)
        (y₂.1 k.castSucc - x.1.1 k.castSucc) ha hb hab,
      quadForm_convex_step hR (y₁.2 k - x.1.2 k) (y₂.2 k - x.1.2 k) ha hb hab]
  have hsum := Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) ↦ hle k
  conv at hsum => rhs; rw [Finset.sum_add_distrib]
  have hterm := quadForm_convex_step hQf (y₁.1 (Fin.last N) - x.1.1 (Fin.last N))
    (y₂.1 (Fin.last N) - x.1.1 (Fin.last N)) ha hb hab
  rw [← hX (Fin.last N)] at hterm; linarith

/-- Exact MPCC-to-bilevel equivalence for `mteDiscreteFollowerProgram` under `Q, Qf, R ⪰ 0`. -/
theorem mteDiscreteFollowerProgram_mpccProj_eq_bilevelFeasibleSet {N n m : ℕ}
    {Q Qf : Matrix (Fin n) (Fin n) ℝ} {R : Matrix (Fin m) (Fin m) ℝ}
    (hQ : Q.PosSemidef) (hQf : Qf.PosSemidef) (hR : R.PosSemidef)
    (A : Fin N → Matrix (Fin n) (Fin n) ℝ) (B : Fin N → Matrix (Fin n) (Fin m) ℝ)
    (d : Fin N → Fin n → ℝ) (outageIdx : Finset (Fin N)) :
    (mteDiscreteFollowerProgram Q Qf R A B d outageIdx).mpccProj =
      (mteDiscreteFollowerProgram Q Qf R A B d outageIdx).bilevelFeasibleSet :=
  coupled_mpccProj_eq_bilevelFeasibleSet_of_hasLICQ
    (mteDiscreteFollowerProgram Q Qf R A B d outageIdx)
    (mteDiscreteFollowerProgram_convexOn_obj hQ hQf hR A B d outageIdx)
    (mteDiscreteFollowerProgram_differentiable_obj Q Qf R A B d outageIdx)
    (fun _ j ↦ isEmptyElim j) (fun _ j ↦ isEmptyElim j)
    (mteDiscreteFollowerProgram_affine_eqCon Q Qf R A B d outageIdx)
    fun x y _ ↦ mteDiscreteFollowerProgram_hasLICQ Q Qf R A B d outageIdx x y

/-- Concrete 1D, 2-step (`n = 1, m = 1, N = 2, outageIdx = {0}`) non-vacuity witness for
`mteDiscreteFollowerProgram`: `Xω* = (1, 1, 5/2)` and `Uω* = (0, 3/2)` lie in both
`bilevelFeasibleSet` and `mpccProj`. -/
theorem exists_mteDiscreteFollowerProgram_bilevel_and_mpcc_witness :
    let Q : Matrix (Fin 1) (Fin 1) ℝ := 1
    let Qf : Matrix (Fin 1) (Fin 1) ℝ := 1
    let R : Matrix (Fin 1) (Fin 1) ℝ := 1
    let A : Fin 2 → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ 1
    let B : Fin 2 → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ 1
    let d : Fin 2 → Fin 1 → ℝ := fun _ _ ↦ 0
    let outageIdx : Finset (Fin 2) := {0}
    let P := mteDiscreteFollowerProgram Q Qf R A B d outageIdx
    let Xref : Fin 3 → Fin 1 → ℝ := fun k _ ↦ if k = 0 then 1 else if k = 1 then 2 else 3
    let Uref : Fin 2 → Fin 1 → ℝ := fun _ _ ↦ 1
    let x₀ : Fin 1 → ℝ := fun _ ↦ 1
    let Xω : Fin 3 → Fin 1 → ℝ := fun k _ ↦ if k = 0 then 1 else if k = 1 then 1 else 5 / 2
    let Uω : Fin 2 → Fin 1 → ℝ := fun k _ ↦ if k = 0 then 0 else 3 / 2
    let x := ((Xref, Uref), x₀)
    let y := (Xω, Uω)
    (x, y) ∈ P.bilevelFeasibleSet ∧ (x, y) ∈ P.mpccProj ∧
      P.mpccProj = P.bilevelFeasibleSet ∧ P.obj x y = 5 / 2 ∧ Uω 0 0 = 0 ∧ Uω 1 0 = 3 / 2 := by
  intro Q Qf R A B d outageIdx P Xref Uref x₀ Xω Uω x y
  have hmpcc := mteDiscreteFollowerProgram_mpccProj_eq_bilevelFeasibleSet
    Matrix.PosSemidef.one Matrix.PosSemidef.one Matrix.PosSemidef.one A B d outageIdx
  have hyf : P.IsFollowerFeasible x y := by
    rw [mteDiscreteFollowerProgram_isFollowerFeasible_iff]
    refine ⟨rfl, fun k ↦ ?_, fun k hk ↦ ?_⟩
    · dsimp only [x, y]; fin_cases k <;> ext i <;> fin_cases i <;>
        simp [Xω, Uω, A, B, d, Matrix.one_mulVec]; norm_num
    · have hk0 : k = 0 := Finset.mem_singleton.1 hk; subst hk0; ext j; fin_cases j; simp [y, Uω]
  have hobj : P.obj x y = 5 / 2 := by
    dsimp only [P, x, y]; simp [mteDiscreteFollowerProgram_obj, Fin.sum_univ_two, Xω, Uω, Xref,
      Uref, Q, R, Qf, dotProduct, Matrix.one_mulVec]; norm_num
  have hbi : (x, y) ∈ P.bilevelFeasibleSet := by
    refine ⟨trivial, hyf, fun y' hy' ↦ ?_⟩
    obtain ⟨h0', hroll', hout'⟩ := (mteDiscreteFollowerProgram_isFollowerFeasible_iff Q Qf R A B d
      outageIdx x y').1 hy'
    have hy'0 : y'.1 0 0 = 1 := by simpa [x, x₀] using congr_fun h0' 0
    have hy'u0 : y'.2 0 0 = 0 := congr_fun (hout' 0 (Finset.mem_singleton_self 0)) 0
    have hy'1 : y'.1 1 0 = 1 := by
      simpa [A, B, d, Matrix.one_mulVec, hy'0, hy'u0] using congr_fun (hroll' 0) 0
    have hy'2 : y'.1 (Fin.last 2) 0 = 1 + y'.2 1 0 := by
      simpa [A, B, d, Matrix.one_mulVec, hy'1] using congr_fun (hroll' 1) 0
    rw [hobj]; dsimp only [P, x]
    simp only [mteDiscreteFollowerProgram_obj, Fin.sum_univ_two, Fin.isValue, Fin.castSucc_zero,
      Fin.castSucc_one, Q, R, Qf, Matrix.one_mulVec, dotProduct, Finset.univ_unique,
      Fin.default_eq_zero, Finset.sum_singleton, Pi.sub_apply]
    have hx0 : Xref 0 0 = 1 := rfl
    have hx1 : Xref 1 0 = 2 := rfl
    have hx2 : Xref (Fin.last 2) 0 = 3 := rfl
    dsimp only [Uref]; rw [hy'0, hy'u0, hy'1, hy'2, hx0, hx1, hx2]
    nlinarith [sq_nonneg (y'.2 1 0 - 3 / 2)]
  exact ⟨hbi, hmpcc.symm ▸ hbi, hmpcc, hobj, rfl, by simp [Uω]⟩

end MTEDiscreteFollowerLQR
end Papers.arxiv_2512_18984
