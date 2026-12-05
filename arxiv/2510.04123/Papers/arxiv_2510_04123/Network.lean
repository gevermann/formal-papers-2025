module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wei Chen, Shumo Cui, Kailiang Wu, Tao
   Xiong, Baoyue Yu, "Bound-Preserving WENO Schemes for Temple-class systems", arXiv:2510.04123,
   https://arxiv.org/abs/2510.04123. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Lagrange
public import Papers.arxiv_2510_04123.Models

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Road Network Coupling, Boundary Interpolation, and Diverging Junction Bounds

Formalizes Section 5.2 of `arXiv:2510.04123` (`paper.tex:1273-1352`): Haut–Bastin (HB)
junction coupling on a directed road network, 5-point degree-4 boundary Lagrange interpolation
and lower clamping, and Example 5.6 (diverging junction) comparing local vs. global velocity
bounds for `arzPosLaw 1 1`.

## Main declarations

* `RoadNetwork`, `incomingRoadFlux`, `outgoingRoadFlux`, `junctionFluxConservation`,
  `IsHBProportionalFlux`, `hbProportionalFlux_eq`, `hbProportionalFlux_nonneg`: road network
  topology, incoming/outgoing fluxes, conservation, and HB demand-proportional coupling.
* `bdryInterp`, `bdryInterp_natDegree_le_four`, `eval_bdryInterp_node`, `bdryClamp`,
  `bdryReconstructState`, `bdryReconstructState_mem_omega_bounds`: 5-point degree-4 boundary
  interpolation, threshold clamping, and curvilinear invariant-domain bounds.
* `divergingNetwork`, `divergingFlux`, `divergingFlux_isHBProportional`,
  `divergingFlux_conservation`, `ex56InitPhi`, `ex56InitV`, `ex56InitState`,
  `ex56_local_vs_global_overshoot`: Example 5.6 diverging junction and local vs. global bounds.

## Source correspondence

* `paper.tex:1275-1317`: `RoadNetwork`, `incomingRoadFlux`,
  `outgoingRoadFlux`, `junctionFluxConservation`, `IsHBProportionalFlux`,
  `hbProportionalFlux_eq`, `hbProportionalFlux_nonneg`.
* `paper.tex:1303-1311` (Figure `\ref{08}`): `bdryInterp`, `bdryInterp_natDegree_le_four`,
  `eval_bdryInterp_node`, `bdryClamp`, `bdryReconstructState`,
  `bdryReconstructState_mem_omega_bounds`.
* `paper.tex:1319-1351`: `divergingNetwork`, `divergingFlux`,
  `divergingFlux_isHBProportional`, `divergingFlux_conservation`, `ex56InitPhi`, `ex56InitV`,
  `ex56InitState`, `ex56_local_vs_global_overshoot`.

## Source notes

* `paper.tex:1309` sets `J_M^{(r)} = max { J_M^{(r),*}, ε }`, giving `ε ≤ J_M^{(r)}`; strict
  `omega M ε` membership holds when `ε < J_M^{(r),*}` (or in `omega M ε'` for any `ε' < ε`).
-/

public section

noncomputable section

namespace Papers.arxiv_2510_04123

open Set Polynomial

/-! ### 1. Road Network Topology and Haut–Bastin (HB) Junction Coupling -/

/-- Directed road network with `numRoads` road segments and `numJunctions` junctions
(`paper.tex:1276-1277`). -/
@[ext]
structure RoadNetwork where
  /-- Number of road segments `N_R`. -/
  numRoads : ℕ
  /-- Number of junctions `N_S`. -/
  numJunctions : ℕ
  /-- Incoming road indices `δ_ℓ^-` at junction `ℓ`. -/
  deltaMinus : Fin numJunctions → Finset (Fin numRoads)
  /-- Outgoing road indices `δ_ℓ^+` at junction `ℓ`. -/
  deltaPlus : Fin numJunctions → Finset (Fin numRoads)

/-- Total incoming-side flux `q_i^- = ∑_{j ∈ δ_ℓ^+} q_{ji}` (`paper.tex:1315`). -/
def incomingRoadFlux (N : RoadNetwork) (ℓ : Fin N.numJunctions)
    (q : Fin N.numRoads → Fin N.numRoads → ℝ) (i : Fin N.numRoads) : ℝ :=
  ∑ j ∈ N.deltaPlus ℓ, q j i

theorem incomingRoadFlux_def (N : RoadNetwork) (ℓ : Fin N.numJunctions)
    (q : Fin N.numRoads → Fin N.numRoads → ℝ) (i : Fin N.numRoads) :
    incomingRoadFlux N ℓ q i = ∑ j ∈ N.deltaPlus ℓ, q j i := by rfl

@[simp, grind =] lemma incomingRoadFlux_apply (N : RoadNetwork) (ℓ : Fin N.numJunctions)
    (q : Fin N.numRoads → Fin N.numRoads → ℝ) (i : Fin N.numRoads) :
    incomingRoadFlux N ℓ q i = ∑ j ∈ N.deltaPlus ℓ, q j i := by rfl

/-- Total outgoing-side flux `q_j^+ = ∑_{i ∈ δ_ℓ^-} q_{ji}` (`paper.tex:1315`). -/
def outgoingRoadFlux (N : RoadNetwork) (ℓ : Fin N.numJunctions)
    (q : Fin N.numRoads → Fin N.numRoads → ℝ) (j : Fin N.numRoads) : ℝ :=
  ∑ i ∈ N.deltaMinus ℓ, q j i

theorem outgoingRoadFlux_def (N : RoadNetwork) (ℓ : Fin N.numJunctions)
    (q : Fin N.numRoads → Fin N.numRoads → ℝ) (j : Fin N.numRoads) :
    outgoingRoadFlux N ℓ q j = ∑ i ∈ N.deltaMinus ℓ, q j i := by rfl

@[simp, grind =] lemma outgoingRoadFlux_apply (N : RoadNetwork) (ℓ : Fin N.numJunctions)
    (q : Fin N.numRoads → Fin N.numRoads → ℝ) (j : Fin N.numRoads) :
    outgoingRoadFlux N ℓ q j = ∑ i ∈ N.deltaMinus ℓ, q j i := by rfl

/-- Exact flux conservation at junction `ℓ` (`paper.tex:1315`). -/
theorem junctionFluxConservation (N : RoadNetwork) (ℓ : Fin N.numJunctions)
    (q : Fin N.numRoads → Fin N.numRoads → ℝ) :
    ∑ i ∈ N.deltaMinus ℓ, incomingRoadFlux N ℓ q i =
      ∑ j ∈ N.deltaPlus ℓ, outgoingRoadFlux N ℓ q j := by
  simp only [incomingRoadFlux_apply, outgoingRoadFlux_apply]
  exact Finset.sum_comm

/-- Haut–Bastin (HB) proportional junction coupling at junction `ℓ` (`paper.tex:1316`). -/
def IsHBProportionalFlux (N : RoadNetwork) (ℓ : Fin N.numJunctions)
    (q : Fin N.numRoads → Fin N.numRoads → ℝ) (β : Fin N.numRoads → ℝ) : Prop :=
  ∀ j ∈ N.deltaPlus ℓ, ∃ α : ℝ, ∀ i ∈ N.deltaMinus ℓ, q j i = α * β i

theorem IsHBProportionalFlux_def (N : RoadNetwork) (ℓ : Fin N.numJunctions)
    (q : Fin N.numRoads → Fin N.numRoads → ℝ) (β : Fin N.numRoads → ℝ) :
    IsHBProportionalFlux N ℓ q β =
      (∀ j ∈ N.deltaPlus ℓ, ∃ α : ℝ, ∀ i ∈ N.deltaMinus ℓ, q j i = α * β i) := by rfl

@[simp] lemma isHBProportionalFlux_iff (N : RoadNetwork) (ℓ : Fin N.numJunctions)
    (q : Fin N.numRoads → Fin N.numRoads → ℝ) (β : Fin N.numRoads → ℝ) :
    IsHBProportionalFlux N ℓ q β ↔
      ∀ j ∈ N.deltaPlus ℓ, ∃ α : ℝ, ∀ i ∈ N.deltaMinus ℓ, q j i = α * β i := by rfl

/-- Closed-form HB flux weight formula when `∑ i' ∈ δ_ℓ^-, β i' ≠ 0` (`paper.tex:1315-1316`). -/
theorem hbProportionalFlux_eq {N : RoadNetwork} {ℓ : Fin N.numJunctions}
    {q : Fin N.numRoads → Fin N.numRoads → ℝ} {β : Fin N.numRoads → ℝ}
    (hHB : IsHBProportionalFlux N ℓ q β) (hβ : ∑ i' ∈ N.deltaMinus ℓ, β i' ≠ 0)
    {j : Fin N.numRoads} (hj : j ∈ N.deltaPlus ℓ)
    {i : Fin N.numRoads} (hi : i ∈ N.deltaMinus ℓ) :
    q j i = (β i / ∑ i' ∈ N.deltaMinus ℓ, β i') * outgoingRoadFlux N ℓ q j := by
  obtain ⟨α, hα⟩ := (isHBProportionalFlux_iff N ℓ q β).mp hHB j hj
  have hOut : outgoingRoadFlux N ℓ q j = α * ∑ i' ∈ N.deltaMinus ℓ, β i' := by
    rw [outgoingRoadFlux_apply, Finset.sum_congr rfl fun i' hi' ↦ hα i' hi', ← Finset.mul_sum]
  rw [hα i hi, hOut]
  field_simp [hβ]

/-- Nonnegativity of HB proportional cross-fluxes from `0 ≤ β` and `0 ≤ outgoingRoadFlux`
(`paper.tex:1315-1316`). -/
theorem hbProportionalFlux_nonneg {N : RoadNetwork} {ℓ : Fin N.numJunctions}
    {q : Fin N.numRoads → Fin N.numRoads → ℝ} {β : Fin N.numRoads → ℝ}
    (hHB : IsHBProportionalFlux N ℓ q β) (hβ : ∀ i ∈ N.deltaMinus ℓ, 0 ≤ β i)
    {j : Fin N.numRoads} (hj : j ∈ N.deltaPlus ℓ)
    (hOut : 0 ≤ outgoingRoadFlux N ℓ q j)
    {i : Fin N.numRoads} (hi : i ∈ N.deltaMinus ℓ) : 0 ≤ q j i := by
  by_cases hsum : ∑ i' ∈ N.deltaMinus ℓ, β i' = 0
  · have hβi : β i = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun i' hi' ↦ hβ i' hi').mp hsum i hi
    obtain ⟨α, hα⟩ := (isHBProportionalFlux_iff N ℓ q β).mp hHB j hj
    rw [hα i hi, hβi, mul_zero]
  · rw [hbProportionalFlux_eq hHB hsum hj hi]
    have hsum_pos : 0 < ∑ i' ∈ N.deltaMinus ℓ, β i' :=
      lt_of_le_of_ne (Finset.sum_nonneg fun i' hi' ↦ hβ i' hi') (Ne.symm hsum)
    exact mul_nonneg (div_nonneg (hβ i hi) hsum_pos.le) hOut

/-- Normalized demand weights `(β i / ∑ i', β i') * qOut j` satisfy `IsHBProportionalFlux`
and realize prescribed outgoing fluxes `qOut` when `∑ i', β i' ≠ 0`. -/
theorem isHBProportionalFlux_of_normalized (N : RoadNetwork) (ℓ : Fin N.numJunctions)
    (β qOut : Fin N.numRoads → ℝ) :
    let q : Fin N.numRoads → Fin N.numRoads → ℝ :=
      fun j i ↦ (β i / ∑ i' ∈ N.deltaMinus ℓ, β i') * qOut j
    IsHBProportionalFlux N ℓ q β ∧
      (∑ i' ∈ N.deltaMinus ℓ, β i' ≠ 0 → ∀ j, outgoingRoadFlux N ℓ q j = qOut j) := by
  intro q; refine ⟨?_, ?_⟩
  · rw [isHBProportionalFlux_iff]
    intro j _
    exact ⟨qOut j / ∑ i' ∈ N.deltaMinus ℓ, β i', fun i _ ↦ by dsimp only [q]; ring⟩
  · intro hβ j
    rw [outgoingRoadFlux_apply]
    simp_rw [q, div_eq_mul_inv]
    rw [← Finset.sum_mul, ← Finset.sum_mul, mul_inv_cancel₀ hβ, one_mul]

/-! ### 2. Five-Point Boundary Interpolation and Lower Clamping -/

/-- Five-point fourth-degree boundary Lagrange interpolation polynomial (`paper.tex:1307`). -/
def bdryInterp (x f : Fin 5 → ℝ) : ℝ[X] := Lagrange.interpolate Finset.univ x f

theorem bdryInterp_def (x f : Fin 5 → ℝ) :
    bdryInterp x f = Lagrange.interpolate Finset.univ x f := by rfl

/-- When `x : Fin 5 → ℝ` is injective, `bdryInterp x f` has degree at most `4`
(`paper.tex:1307`). -/
theorem bdryInterp_natDegree_le_four {x : Fin 5 → ℝ} (hx : Function.Injective x)
    (f : Fin 5 → ℝ) : (bdryInterp x f).natDegree ≤ 4 := by
  rw [bdryInterp_def, Polynomial.natDegree_le_iff_degree_le]
  have h := Lagrange.degree_interpolate_le (s := (Finset.univ : Finset (Fin 5))) f hx.injOn
  rw [Finset.card_univ, Fintype.card_fin] at h
  exact h

/-- `bdryInterp x f` reproduces the nodal data `f` at every node `x i` (`paper.tex:1307`). -/
@[simp] theorem eval_bdryInterp_node {x : Fin 5 → ℝ} (hx : Function.Injective x)
    (f : Fin 5 → ℝ) (i : Fin 5) : (bdryInterp x f).eval (x i) = f i :=
  Lagrange.eval_interpolate_at_node f hx.injOn (Finset.mem_univ i)

/-- Lower threshold clamping `max {val, ε}` (`paper.tex:1309`). -/
def bdryClamp (ε val : ℝ) : ℝ := max val ε

theorem bdryClamp_def (ε val : ℝ) : bdryClamp ε val = max val ε := by rfl

@[simp, grind =] lemma bdryClamp_apply (ε val : ℝ) : bdryClamp ε val = max val ε := by rfl

lemma bdryClamp_ge_eps (ε val : ℝ) : ε ≤ bdryClamp ε val := le_max_right val ε

lemma bdryClamp_pos {ε : ℝ} (hε : 0 < ε) (val : ℝ) : 0 < bdryClamp ε val :=
  hε.trans_le (bdryClamp_ge_eps ε val)

lemma bdryClamp_lt_one {ε val : ℝ} (hval : val < 1) (hε1 : ε < 1) : bdryClamp ε val < 1 := by
  rw [bdryClamp_apply]; exact max_lt hval hε1

/-- Reconstructed curvilinear boundary state `\mathbf{U}_h^{(r)}(x_M^{(r)})` from clamped
values (`paper.tex:1309-1311`). -/
def bdryReconstructState (M : TempleLaw) (ε phiStar vStar JStar : ℝ) : ℝ × ℝ × ℝ :=
  mkCurvState (bdryClamp ε JStar) (bdryClamp ε phiStar)
    (M.yFn (bdryClamp ε vStar) (bdryClamp ε phiStar))

theorem bdryReconstructState_def (M : TempleLaw) (ε phiStar vStar JStar : ℝ) :
    bdryReconstructState M ε phiStar vStar JStar =
      mkCurvState (bdryClamp ε JStar) (bdryClamp ε phiStar)
        (M.yFn (bdryClamp ε vStar) (bdryClamp ε phiStar)) := by rfl

@[simp, grind =] lemma bdryReconstructState_apply (M : TempleLaw)
    (ε phiStar vStar JStar : ℝ) :
    bdryReconstructState M ε phiStar vStar JStar =
      mkCurvState (bdryClamp ε JStar) (bdryClamp ε phiStar)
        (M.yFn (bdryClamp ε vStar) (bdryClamp ε phiStar)) := by rfl

lemma curvJ_bdryReconstructState_ge (M : TempleLaw) (ε phiStar vStar JStar : ℝ) :
    ε ≤ curvJ (bdryReconstructState M ε phiStar vStar JStar) := by
  rw [bdryReconstructState_def, curvJ_mkCurvState]; exact bdryClamp_ge_eps ε JStar

lemma curvPhi_bdryReconstructState_eq (M : TempleLaw) {ε : ℝ} (hε : 0 < ε)
    (phiStar vStar JStar : ℝ) :
    curvPhi (bdryReconstructState M ε phiStar vStar JStar) = bdryClamp ε phiStar := by
  rw [bdryReconstructState_def, curvPhi_mkCurvState (bdryClamp_pos hε JStar).ne']

lemma curvPhi_bdryReconstructState_ge (M : TempleLaw) {ε : ℝ} (hε : 0 < ε)
    (phiStar vStar JStar : ℝ) :
    ε ≤ curvPhi (bdryReconstructState M ε phiStar vStar JStar) := by
  rw [curvPhi_bdryReconstructState_eq M hε]; exact bdryClamp_ge_eps ε phiStar

lemma curvK_bdryReconstructState_eq (M : TempleLaw) {ε : ℝ} (hε : 0 < ε)
    (phiStar vStar JStar : ℝ) :
    curvK (bdryReconstructState M ε phiStar vStar JStar) =
      M.yFn (bdryClamp ε vStar) (bdryClamp ε phiStar) / bdryClamp ε phiStar := by
  rw [bdryReconstructState_def,
    curvK_mkCurvState (bdryClamp_pos hε JStar).ne' (bdryClamp_pos hε phiStar).ne']

lemma curvV_bdryReconstructState_eq (M : TempleLaw) {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1)
    {phiStar : ℝ} (hphi : phiStar < 1) (vStar JStar : ℝ) :
    curvV M (bdryReconstructState M ε phiStar vStar JStar) = bdryClamp ε vStar := by
  rw [bdryReconstructState_def, curvV_mkCurvState M (bdryClamp_pos hε JStar).ne']
  exact M.vFn_yFn (bdryClamp ε vStar) (bdryClamp ε phiStar)
    (M.Ioo_subset_phiDomain ⟨bdryClamp_pos hε phiStar, bdryClamp_lt_one hphi hε1⟩)

/-- Clamped curvilinear bounds for `bdryReconstructState` (`paper.tex:1309-1311`), yielding
`ε ≤ curvJ` without assuming `ε < JStar`. -/
theorem bdryReconstructState_clamped_bounds (M : TempleLaw)
    {ε phiStar vStar JStar kMin kMax vMin vMax : ℝ}
    (hε : 0 < ε) (hε1 : ε < 1) (hphi : phiStar < 1)
    (hk : M.yFn (bdryClamp ε vStar) (bdryClamp ε phiStar) / bdryClamp ε phiStar ∈ Icc kMin kMax)
    (hv : bdryClamp ε vStar ∈ Icc vMin vMax) :
    let U := bdryReconstructState M ε phiStar vStar JStar
    ε ≤ curvJ U ∧ curvPhi U ∈ Ioo 0 1 ∧ curvK U ∈ Icc kMin kMax ∧
      curvV M U ∈ Icc vMin vMax := by
  intro U
  refine ⟨curvJ_bdryReconstructState_ge M ε phiStar vStar JStar, ?_, ?_, ?_⟩
  · rw [curvPhi_bdryReconstructState_eq M hε]
    exact ⟨bdryClamp_pos hε phiStar, bdryClamp_lt_one hphi hε1⟩
  · rw [curvK_bdryReconstructState_eq M hε]; exact hk
  · rw [curvV_bdryReconstructState_eq M hε hε1 hphi]; exact hv

/-- For any `ε' < ε`, `bdryReconstructState` belongs to `omega M ε' kMin kMax vMin vMax`. -/
theorem bdryReconstructState_mem_omega_of_lt (M : TempleLaw)
    {ε ε' phiStar vStar JStar kMin kMax vMin vMax : ℝ}
    (hε' : ε' < ε) (hε : 0 < ε) (hε1 : ε < 1) (hphi : phiStar < 1)
    (hk : M.yFn (bdryClamp ε vStar) (bdryClamp ε phiStar) / bdryClamp ε phiStar ∈ Icc kMin kMax)
    (hv : bdryClamp ε vStar ∈ Icc vMin vMax) :
    bdryReconstructState M ε phiStar vStar JStar ∈ omega M ε' kMin kMax vMin vMax := by
  have hb := bdryReconstructState_clamped_bounds M (JStar := JStar) hε hε1 hphi hk hv
  rw [mem_omega_iff]
  exact ⟨hε'.trans_le hb.1, hb.2.1, hb.2.2.1, hb.2.2.2⟩

/-- When `ε < JStar`, `bdryReconstructState` belongs to `omega M ε kMin kMax vMin vMax`
(`paper.tex:1309-1311`). -/
theorem bdryReconstructState_mem_omega_bounds (M : TempleLaw)
    {ε phiStar vStar JStar kMin kMax vMin vMax : ℝ}
    (hε : 0 < ε) (hε1 : ε < 1) (hphi : phiStar < 1) (hJ : ε < JStar)
    (hk : M.yFn (bdryClamp ε vStar) (bdryClamp ε phiStar) / bdryClamp ε phiStar ∈ Icc kMin kMax)
    (hv : bdryClamp ε vStar ∈ Icc vMin vMax) :
    bdryReconstructState M ε phiStar vStar JStar ∈ omega M ε kMin kMax vMin vMax := by
  have hb := bdryReconstructState_clamped_bounds M (JStar := JStar) hε hε1 hphi hk hv
  rw [mem_omega_iff]
  refine ⟨?_, hb.2.1, hb.2.2.1, hb.2.2.2⟩
  rw [bdryReconstructState_def, curvJ_mkCurvState, bdryClamp_apply]
  exact lt_max_of_lt_left hJ

/-! ### 3. Example 5.6: Diverging Junction and Local vs. Global Velocity Bounds -/

/-- Three-road, one-junction diverging network (`paper.tex:1320`, Example 5.6): Road 1 (`0`)
is incoming and Roads 2 and 3 (`1`, `2`) are outgoing. -/
def divergingNetwork : RoadNetwork where
  numRoads := 3
  numJunctions := 1
  deltaMinus _ := {0}
  deltaPlus _ := {1, 2}

@[simp, grind =] lemma divergingNetwork_numRoads : divergingNetwork.numRoads = 3 := by rfl
@[simp, grind =] lemma divergingNetwork_numJunctions : divergingNetwork.numJunctions = 1 := by rfl

/-- Incoming Road 1 (`0`) of `divergingNetwork`. -/
def divergingRoad1 : Fin divergingNetwork.numRoads := ⟨0, by rw [divergingNetwork_numRoads]; decide⟩
/-- Outgoing Road 2 (`1`) of `divergingNetwork`. -/
def divergingRoad2 : Fin divergingNetwork.numRoads := ⟨1, by rw [divergingNetwork_numRoads]; decide⟩
/-- Outgoing Road 3 (`2`) of `divergingNetwork`. -/
def divergingRoad3 : Fin divergingNetwork.numRoads := ⟨2, by rw [divergingNetwork_numRoads]; decide⟩

theorem divergingRoad1_def :
    divergingRoad1 = ⟨0, by rw [divergingNetwork_numRoads]; decide⟩ := by rfl
theorem divergingRoad2_def :
    divergingRoad2 = ⟨1, by rw [divergingNetwork_numRoads]; decide⟩ := by rfl
theorem divergingRoad3_def :
    divergingRoad3 = ⟨2, by rw [divergingNetwork_numRoads]; decide⟩ := by rfl

@[simp, grind =] lemma divergingRoad1_val : divergingRoad1.val = 0 := by rfl
@[simp, grind =] lemma divergingRoad2_val : divergingRoad2.val = 1 := by rfl
@[simp, grind =] lemma divergingRoad3_val : divergingRoad3.val = 2 := by rfl

@[simp, grind =] lemma divergingNetwork_deltaMinus (ℓ : Fin divergingNetwork.numJunctions) :
    divergingNetwork.deltaMinus ℓ = {divergingRoad1} := by rfl

@[simp, grind =] lemma divergingNetwork_deltaPlus (ℓ : Fin divergingNetwork.numJunctions) :
    divergingNetwork.deltaPlus ℓ = {divergingRoad2, divergingRoad3} := by rfl

/-- Equal-split diverging junction flux routing half of Road 1's flux `qIn` to each of
Roads 2 and 3 (`paper.tex:1339`). -/
def divergingFlux (qIn : ℝ) (j i : Fin divergingNetwork.numRoads) : ℝ :=
  if (j.val = 1 ∨ j.val = 2) ∧ i.val = 0 then (1 / 2 : ℝ) * qIn else 0

theorem divergingFlux_def (qIn : ℝ) (j i : Fin divergingNetwork.numRoads) :
    divergingFlux qIn j i =
      if (j.val = 1 ∨ j.val = 2) ∧ i.val = 0 then (1 / 2 : ℝ) * qIn else 0 := by rfl

@[simp, grind =] lemma divergingFlux_apply (qIn : ℝ) (j i : Fin divergingNetwork.numRoads) :
    divergingFlux qIn j i =
      if (j.val = 1 ∨ j.val = 2) ∧ i.val = 0 then (1 / 2 : ℝ) * qIn else 0 := by rfl

/-- Incoming flux from Road 1 under `divergingFlux qIn` equals `qIn` (`paper.tex:1339`). -/
lemma incomingRoadFlux_divergingFlux (qIn : ℝ) (ℓ : Fin divergingNetwork.numJunctions) :
    incomingRoadFlux divergingNetwork ℓ (divergingFlux qIn) divergingRoad1 = qIn := by
  rw [incomingRoadFlux_apply, divergingNetwork_deltaPlus]
  have h12 : divergingRoad2 ≠ divergingRoad3 := by
    intro h; have hv := congrArg Fin.val h
    simp only [divergingRoad2_val, divergingRoad3_val] at hv; omega
  rw [Finset.sum_pair h12]
  simp only [divergingFlux_apply, divergingRoad1_val, divergingRoad2_val, divergingRoad3_val]
  norm_num; ring

/-- Outgoing flux into Road 2 or Road 3 under `divergingFlux qIn` equals `(1 / 2) * qIn`. -/
lemma outgoingRoadFlux_divergingFlux (qIn : ℝ) (ℓ : Fin divergingNetwork.numJunctions)
    {j : Fin divergingNetwork.numRoads} (hj : j ∈ divergingNetwork.deltaPlus ℓ) :
    outgoingRoadFlux divergingNetwork ℓ (divergingFlux qIn) j = (1 / 2 : ℝ) * qIn := by
  rw [outgoingRoadFlux_apply, divergingNetwork_deltaMinus, Finset.sum_singleton]
  rw [divergingNetwork_deltaPlus, Finset.mem_insert, Finset.mem_singleton] at hj
  rcases hj with rfl | rfl <;>
    simp [divergingFlux_apply, divergingRoad1_val, divergingRoad2_val, divergingRoad3_val]

/-- Equal-split flux `divergingFlux qIn` satisfies HB proportional coupling for any demand
`β` with `β divergingRoad1 ≠ 0` (`paper.tex:1316, 1339`). -/
theorem divergingFlux_isHBProportional (qIn : ℝ) (ℓ : Fin divergingNetwork.numJunctions)
    {β : Fin divergingNetwork.numRoads → ℝ} (hβ : β divergingRoad1 ≠ 0) :
    IsHBProportionalFlux divergingNetwork ℓ (divergingFlux qIn) β := by
  rw [isHBProportionalFlux_iff]
  intro j hj
  rw [divergingNetwork_deltaPlus, Finset.mem_insert, Finset.mem_singleton] at hj
  refine ⟨(1 / 2 : ℝ) * qIn / β divergingRoad1, fun i hi ↦ ?_⟩
  rw [divergingNetwork_deltaMinus, Finset.mem_singleton] at hi; subst hi
  rcases hj with rfl | rfl <;>
    simp [divergingFlux_apply, divergingRoad1_val, divergingRoad2_val, divergingRoad3_val,
      div_mul_cancel₀ _ hβ]

/-- Equal-split flux `divergingFlux qIn` satisfies exact junction flux conservation. -/
theorem divergingFlux_conservation (qIn : ℝ) (ℓ : Fin divergingNetwork.numJunctions) :
    ∑ i ∈ divergingNetwork.deltaMinus ℓ,
        incomingRoadFlux divergingNetwork ℓ (divergingFlux qIn) i =
      ∑ j ∈ divergingNetwork.deltaPlus ℓ,
        outgoingRoadFlux divergingNetwork ℓ (divergingFlux qIn) j :=
  junctionFluxConservation divergingNetwork ℓ (divergingFlux qIn)

/-- Initial density `φ^(r)(ξ, 0)` on road `r` in Example 5.6 (`paper.tex:1324-1335`). -/
def ex56InitPhi (r : Fin divergingNetwork.numRoads) (ξ : ℝ) : ℝ :=
  if r.val = 0 then 1 / 2
  else if r.val = 1 then if ξ < 1 / 2 then 1 / 2 else 1 / 10
  else if (2 / 10 ≤ ξ ∧ ξ ≤ 4 / 10) ∨ (6 / 10 ≤ ξ ∧ ξ ≤ 8 / 10) then 6 / 10 else 1 / 2

theorem ex56InitPhi_def (r : Fin divergingNetwork.numRoads) (ξ : ℝ) :
    ex56InitPhi r ξ =
      if r.val = 0 then 1 / 2
      else if r.val = 1 then if ξ < 1 / 2 then 1 / 2 else 1 / 10
      else if (2 / 10 ≤ ξ ∧ ξ ≤ 4 / 10) ∨ (6 / 10 ≤ ξ ∧ ξ ≤ 8 / 10) then 6 / 10
      else 1 / 2 := by rfl

@[simp, grind =] lemma ex56InitPhi_apply (r : Fin divergingNetwork.numRoads) (ξ : ℝ) :
    ex56InitPhi r ξ =
      if r.val = 0 then 1 / 2
      else if r.val = 1 then if ξ < 1 / 2 then 1 / 2 else 1 / 10
      else if (2 / 10 ≤ ξ ∧ ξ ≤ 4 / 10) ∨ (6 / 10 ≤ ξ ∧ ξ ≤ 8 / 10) then 6 / 10
      else 1 / 2 := by rfl

/-- Initial velocity `v^(r)(ξ, 0)` on road `r` in Example 5.6 (`paper.tex:1336`). -/
def ex56InitV (r : Fin divergingNetwork.numRoads) (ξ : ℝ) : ℝ :=
  if r.val = 2 then 1 - ex56InitPhi r ξ else 1 / 2

theorem ex56InitV_def (r : Fin divergingNetwork.numRoads) (ξ : ℝ) :
    ex56InitV r ξ = if r.val = 2 then 1 - ex56InitPhi r ξ else 1 / 2 := by rfl

@[simp, grind =] lemma ex56InitV_apply (r : Fin divergingNetwork.numRoads) (ξ : ℝ) :
    ex56InitV r ξ = if r.val = 2 then 1 - ex56InitPhi r ξ else 1 / 2 := by rfl

/-- Initial state `(φ^(r), y(v^(r), φ^(r)))` for Example 5.6 under `arzPosLaw 1 1`. -/
def ex56InitState (r : Fin divergingNetwork.numRoads) (ξ : ℝ) : ℝ × ℝ :=
  (ex56InitPhi r ξ,
    (arzPosLaw 1 1 zero_lt_one zero_lt_one).yFn (ex56InitV r ξ) (ex56InitPhi r ξ))

theorem ex56InitState_def (r : Fin divergingNetwork.numRoads) (ξ : ℝ) :
    ex56InitState r ξ =
      (ex56InitPhi r ξ,
        (arzPosLaw 1 1 zero_lt_one zero_lt_one).yFn (ex56InitV r ξ) (ex56InitPhi r ξ)) := by
  rfl

@[simp, grind =] lemma ex56InitState_apply (r : Fin divergingNetwork.numRoads) (ξ : ℝ) :
    ex56InitState r ξ =
      (ex56InitPhi r ξ,
        (arzPosLaw 1 1 zero_lt_one zero_lt_one).yFn (ex56InitV r ξ) (ex56InitPhi r ξ)) := by
  rfl

private lemma ex56InitPhi_mem_Ioo (r : Fin divergingNetwork.numRoads) (ξ : ℝ) :
    ex56InitPhi r ξ ∈ Ioo (0 : ℝ) 1 := by
  rw [ex56InitPhi_def]; split_ifs <;> norm_num

private lemma ex56InitState_vFn_eq (r : Fin divergingNetwork.numRoads) (ξ : ℝ) :
    let M := arzPosLaw 1 1 zero_lt_one zero_lt_one
    M.vFn (ex56InitState r ξ).1 (ex56InitState r ξ).2 = ex56InitV r ξ := by
  intro M; rw [ex56InitState_apply]
  exact M.vFn_yFn (ex56InitV r ξ) (ex56InitPhi r ξ)
    (M.Ioo_subset_phiDomain (ex56InitPhi_mem_Ioo r ξ))

private lemma ex56InitV_le_half (r : Fin divergingNetwork.numRoads) (ξ : ℝ) :
    ex56InitV r ξ ≤ 1 / 2 := by
  rw [ex56InitV_def, ex56InitPhi_def]; split_ifs <;> first | omega | norm_num

/-- Exact velocity bounds for Example 5.6: `v^(1) = 1/2`, `v^(2) = 1/2`,
`v^(3) ∈ [4/10, 1/2]` (`paper.tex:1336`). -/
theorem ex56_init_velocity_bounds (ξ : ℝ) :
    let M := arzPosLaw 1 1 zero_lt_one zero_lt_one
    M.vFn (ex56InitState divergingRoad1 ξ).1 (ex56InitState divergingRoad1 ξ).2 = 1 / 2 ∧
      M.vFn (ex56InitState divergingRoad2 ξ).1 (ex56InitState divergingRoad2 ξ).2 = 1 / 2 ∧
      M.vFn (ex56InitState divergingRoad3 ξ).1 (ex56InitState divergingRoad3 ξ).2 ∈
        Icc (4 / 10 : ℝ) (1 / 2) := by
  intro M; refine ⟨?_, ?_, ?_⟩
  · rw [ex56InitState_vFn_eq, ex56InitV_def, divergingRoad1_val]; norm_num
  · rw [ex56InitState_vFn_eq, ex56InitV_def, divergingRoad2_val]; norm_num
  · rw [ex56InitState_vFn_eq, ex56InitV_def, ex56InitPhi_def, divergingRoad3_val]
    norm_num; split_ifs <;> norm_num

/-- Exact Riemann invariant bounds for Example 5.6: `k^(1) = 1`, `k^(2) ∈ [3/5, 1]`,
`k^(3) = 1` (`paper.tex:1324-1337`). -/
theorem ex56_init_kRatio_bounds (ξ : ℝ) :
    kRatio (ex56InitState divergingRoad1 ξ) = 1 ∧
      kRatio (ex56InitState divergingRoad2 ξ) ∈ Icc (3 / 5 : ℝ) 1 ∧
      kRatio (ex56InitState divergingRoad3 ξ) = 1 := by
  have hk_eq : ∀ r : Fin divergingNetwork.numRoads, ex56InitPhi r ξ ≠ 0 →
      kRatio (ex56InitState r ξ) = ex56InitV r ξ + ex56InitPhi r ξ := by
    intro r hne
    rw [ex56InitState_apply, kRatio_apply, arzPosLaw_yFn, Real.rpow_one]
    field_simp [hne]
  refine ⟨?_, ?_, ?_⟩
  · rw [hk_eq divergingRoad1 (ex56InitPhi_mem_Ioo divergingRoad1 ξ).1.ne',
      ex56InitV_def, ex56InitPhi_def, divergingRoad1_val]; norm_num
  · rw [hk_eq divergingRoad2 (ex56InitPhi_mem_Ioo divergingRoad2 ξ).1.ne',
      ex56InitV_def, ex56InitPhi_def, divergingRoad2_val]
    norm_num; split_ifs <;> norm_num
  · rw [hk_eq divergingRoad3 (ex56InitPhi_mem_Ioo divergingRoad3 ξ).1.ne',
      ex56InitV_def, divergingRoad3_val]; norm_num

/-- Equal-split low-density junction root for Example 5.6: Road 1 sends flux `1 / 4`, Road 2
receives `1 / 8`, and the low-density `k = 1` state attains `vLow = (1 + √(1/2)) / 2 > 0.85`
(`paper.tex:1339`). -/
theorem ex56_junction_lowDensity_root (ξ : ℝ) :
    let M := arzPosLaw 1 1 zero_lt_one zero_lt_one
    let vLow := (1 + Real.sqrt (1 / 2)) / 2
    (flux M (ex56InitState divergingRoad1 ξ)).1 = 1 / 4 ∧
      (1 - vLow) * vLow = 1 / 8 ∧ (85 / 100 : ℝ) < vLow ∧ vLow < 86 / 100 := by
  intro M vLow; refine ⟨?_, ?_, ?_, ?_⟩
  · rw [flux_fst, ex56InitState_vFn_eq, ex56InitV_def, ex56InitState_apply, ex56InitPhi_def,
      divergingRoad1_val]; norm_num
  · have hsq : (Real.sqrt (1 / 2)) ^ 2 = 1 / 2 := Real.sq_sqrt (by norm_num)
    dsimp only [vLow]; nlinarith [hsq]
  · have hrt : (7 / 10 : ℝ) < Real.sqrt (1 / 2) := by
      rw [Real.lt_sqrt (by norm_num)]; norm_num
    dsimp only [vLow]; linarith
  · have hrt : Real.sqrt (1 / 2) < (72 / 100 : ℝ) := by
      rw [Real.sqrt_lt' (by norm_num)]; norm_num
    dsimp only [vLow]; linarith

/-- Local initial velocity upper bound `localVMax ≤ 1 / 2` on all roads (`paper.tex:1339`). -/
theorem ex56_localVMax_le_half (r : Fin divergingNetwork.numRoads) {x t t₀ α : ℝ}
    (hα : 0 ≤ α * (t - t₀)) :
    let M := arzPosLaw 1 1 zero_lt_one zero_lt_one
    localVMax M (ex56InitState r) x t t₀ α ≤ 1 / 2 := by
  intro M; rw [localVMax_def]
  refine csSup_le ?_ ?_
  · refine ⟨M.vFn (ex56InitState r x).1 (ex56InitState r x).2, x, ?_, rfl⟩
    rw [mem_domainOfDetermination_iff]; exact ⟨by linarith, by linarith⟩
  · rintro _ ⟨ξ, _, rfl⟩
    dsimp only [M]; rw [ex56InitState_vFn_eq]; exact ex56InitV_le_half r ξ

/-- Exact local velocity upper bound `localVMax = 1 / 2` on Roads 1 and 2 (`paper.tex:1339`). -/
theorem ex56_localVMax_eq_half {r : Fin divergingNetwork.numRoads}
    (hr : r = divergingRoad1 ∨ r = divergingRoad2) {x t t₀ α : ℝ}
    (hα : 0 ≤ α * (t - t₀)) :
    let M := arzPosLaw 1 1 zero_lt_one zero_lt_one
    localVMax M (ex56InitState r) x t t₀ α = 1 / 2 := by
  intro M; refine le_antisymm (ex56_localVMax_le_half r hα) ?_
  rw [localVMax_def]
  have hBdd : BddAbove ((fun ξ ↦ M.vFn (ex56InitState r ξ).1 (ex56InitState r ξ).2) ''
      domainOfDetermination x t t₀ α) := by
    refine ⟨1 / 2, ?_⟩
    rintro _ ⟨ξ, _, rfl⟩; dsimp only [M]; rw [ex56InitState_vFn_eq]; exact ex56InitV_le_half r ξ
  have hx : x ∈ domainOfDetermination x t t₀ α := by
    rw [mem_domainOfDetermination_iff]; exact ⟨by linarith, by linarith⟩
  have hval : M.vFn (ex56InitState r x).1 (ex56InitState r x).2 = 1 / 2 := by
    have hb := ex56_init_velocity_bounds x
    rcases hr with rfl | rfl
    · exact hb.1
    · exact hb.2.1
  calc (1 / 2 : ℝ) = M.vFn (ex56InitState r x).1 (ex56InitState r x).2 := hval.symm
    _ ≤ sSup ((fun ξ ↦ M.vFn (ex56InitState r ξ).1 (ex56InitState r ξ).2) ''
        domainOfDetermination x t t₀ α) := le_csSup hBdd ⟨x, hx, rfl⟩

/-- Local vs. global velocity-bound comparison (`paper.tex:1339`): any velocity
`vStar ∈ (1 / 2, min vMaxG 1)` gives a state in `globalInvariantDomain` (and `omega`) under
`vMaxG` that violates `localInvariantDomain` and `localVMax ≤ 1 / 2`. -/
theorem ex56_local_vs_global_overshoot (r : Fin divergingNetwork.numRoads) {x t t₀ α : ℝ}
    (hα : 0 ≤ α * (t - t₀)) {vMaxG vStar ε : ℝ} (hε1 : ε < 1)
    (hvLow : 1 / 2 < vStar) (hvHigh : vStar ≤ vMaxG) (hvLtOne : vStar < 1) :
    let M := arzPosLaw 1 1 zero_lt_one zero_lt_one
    let U : ℝ × ℝ := (1 - vStar, M.yFn vStar (1 - vStar))
    let W : ℝ × ℝ × ℝ := mkCurvState 1 U.1 U.2
    U ∈ globalInvariantDomain M (4 / 10) vMaxG (3 / 5) 1 ∧
      W ∈ omega M ε (3 / 5) 1 (4 / 10) vMaxG ∧
      U ∉ localInvariantDomain M (ex56InitState r) x t t₀ α ∧
      W ∉ omega M ε (3 / 5) 1 (4 / 10) (localVMax M (ex56InitState r) x t t₀ α) := by
  intro M U W
  have hphi : 1 - vStar ∈ Ioo (0 : ℝ) 1 := ⟨sub_pos.mpr hvLtOne, by linarith⟩
  have hvU : M.vFn U.1 U.2 = vStar := by
    dsimp only [U]; exact M.vFn_yFn vStar (1 - vStar) (M.Ioo_subset_phiDomain hphi)
  have hkU : kRatio U = 1 := by
    dsimp only [U]; rw [kRatio_apply, arzPosLaw_yFn, Real.rpow_one]
    have hne : 1 - vStar ≠ 0 := hphi.1.ne'; field_simp [hne]; ring
  have hloc : localVMax M (ex56InitState r) x t t₀ α ≤ 1 / 2 :=
    ex56_localVMax_le_half r hα
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [mem_globalInvariantDomain_iff, hvU, hkU]
    exact ⟨⟨by linarith, hvHigh⟩, ⟨by norm_num, le_rfl⟩⟩
  · rw [mem_omega_iff]
    refine ⟨by rw [curvJ_mkCurvState]; exact hε1,
      by rw [curvPhi_mkCurvState one_ne_zero]; exact hphi, ?_,
      by rw [curvV_mkCurvState M one_ne_zero, hvU]; exact ⟨by linarith, hvHigh⟩⟩
    rw [curvK_mkCurvState one_ne_zero hphi.1.ne']
    have hkW : M.yFn vStar (1 - vStar) / (1 - vStar) = 1 := by
      simpa only [U, kRatio_apply] using hkU
    rw [hkW]; norm_num
  · intro hmem; rw [localInvariantDomain_def, mem_globalInvariantDomain_iff, hvU] at hmem
    linarith [hmem.1.2]
  · intro hmem; rw [mem_omega_iff, curvV_mkCurvState M one_ne_zero, hvU] at hmem
    linarith [hmem.2.2.2.2]

/-- Concrete overshoot witnesses at `vMaxG = 0.85` (`85 / 100`) and at the low-density
junction root `vLow = (1 + √(1/2)) / 2` (`paper.tex:1339`). -/
theorem ex56_overshoot_witnesses (r : Fin divergingNetwork.numRoads) {x t t₀ α : ℝ}
    (hα : 0 ≤ α * (t - t₀)) :
    let M := arzPosLaw 1 1 zero_lt_one zero_lt_one
    let vLow := (1 + Real.sqrt (1 / 2)) / 2
    let U85 : ℝ × ℝ := (1 - 85 / 100, M.yFn (85 / 100) (1 - 85 / 100))
    let ULow : ℝ × ℝ := (1 - vLow, M.yFn vLow (1 - vLow))
    (U85 ∈ globalInvariantDomain M (4 / 10) (85 / 100) (3 / 5) 1 ∧
      U85 ∉ localInvariantDomain M (ex56InitState r) x t t₀ α) ∧
    (ULow ∈ globalInvariantDomain M (4 / 10) vLow (3 / 5) 1 ∧
      ULow ∉ localInvariantDomain M (ex56InitState r) x t t₀ α) := by
  intro M vLow U85 ULow
  have hroot := ex56_junction_lowDensity_root x
  have hv1 : (85 / 100 : ℝ) < vLow := hroot.2.2.1
  have hv2 : vLow < 86 / 100 := hroot.2.2.2
  have h85 := ex56_local_vs_global_overshoot r (x := x) hα (ε := 1 / 10) (vMaxG := 85 / 100)
    (vStar := 85 / 100) (by norm_num) (by norm_num) le_rfl (by norm_num)
  have hLow := ex56_local_vs_global_overshoot r (x := x) hα (ε := 1 / 10) (vMaxG := vLow)
    (vStar := vLow) (by norm_num) (by linarith) le_rfl (by linarith)
  exact ⟨⟨h85.1, h85.2.2.1⟩, ⟨hLow.1, hLow.2.2.1⟩⟩

end Papers.arxiv_2510_04123
