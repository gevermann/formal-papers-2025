module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Hötten, Jenny Niebsch, Ronny Ramlau,
   Walter Zulehner, "Heat Conduction with Phase Change in Permafrost Modules of Vegetation
   Models", arXiv:2504.02475, https://arxiv.org/abs/2504.02475. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.NonlinearEquations.PiecewiseAffine
public import Papers.arxiv_2504_02475.MatrixSpectralTheory
public import Papers.arxiv_2504_02475.NonlinearSystem

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Homeomorphism Property and Unique Solvability of the Implicit System

Formalization of Section 5.2 (`\subsection{Homeomorphism property of the implicit system}`,
lines 605–775) of David Hötten, Jenny Niebsch, Ronny Ramlau, and Walter Zulehner, *"Heat
Conduction with Phase Change in Permafrost Modules of Vegetation Models"* (`arXiv:2504.02475v1`).

## Main declarations

- `implicitSystemMap`, `implicitSystemMap_def`, `implicitSystemMap_eq_zero_iff`,
  `isFullyDiscreteStep_iff_implicitSystemMap`: the nonlinear residual map `\Phi : ℝ^κ → ℝ^κ`
  (`def:Phi`, lines 608–612) whose roots characterize solutions of the fully discrete time step.
- `PhaseZone`, `PhaseZone.toInt`, `phaseZoneOf`, `phasePolyhedron`, `mem_phasePolyhedron_iff`,
  `disjoint_phasePolyhedron`, `iUnion_phasePolyhedron_eq_univ`, `phaseZoneClosedInterval`,
  `closure_phasePolyhedron_eq`, `isClosed_closure_phasePolyhedron`: the `3^κ`-cell box-shaped
  polyhedral partition `(P_z)_{z ∈ \mathcal{Z}}` of `ℝ^κ` and its closed polyhedral cells
  (`eq:prop_dom_part1`–`eq:prop_dom_part3`, lines 623–648).
- `elemConductanceRate`, `nodalInvHeatCap`, `zoneShiftVec`, `bdryFluxVec`, `fluxZoneDiag`,
  `fluxZoneSubdiag`, `fluxZoneSuperdiag`, `fluxZoneMatrix`, `nodalBeta_eq_on_phasePolyhedron`,
  `stepFluxOp_nodalBeta_eq_on_phasePolyhedron`: exact piecewise affine representation of
  `F^n ∘ \mathcal{B}` on each phase polyhedron `P_z` (`th:pieceAffFnbeta`, `eq:def:A(z)`,
  lines 653–754).
- `continuous_implicitSystemMap`, `implicitZoneOffset`, `implicitSystemPieces`,
  `isPiecewiseAffine_implicitSystemMap`: global continuity and finite piecewise affine structure of
  `\Phi` (lines 620, 757–761).
- `implicitJacobian`, `implicitJacobian_eq`, `implicitJacDiag_pos`,
  `isStrictlyColDiagDominant_implicitJacobian`, `isColumnSignCoupledTridiag_implicitJacobian`,
  `leadingPrincipalMinor_implicitJacobian_pos`: structural properties of the cell Jacobians
  `J_z = (1 / Δt) M_h + θ A(z)` and strict positivity of all leading principal minors
  (lines 757–770).
- `implicitSystemHomeomorph`, `bijective_implicitSystemMap`,
  `existsUnique_implicitSystemMap_eq_zero`, `isFullyDiscreteStep_interior_unique`,
  `existsUnique_isFullyDiscreteStep`: global homeomorphism property of `\Phi` via the
  Fujisawa–Kuh theorem and unique solvability of the fully discrete implicit step
  (`th:implUniqueSol`, lines 772–774).
- `samplePermafrost_implicitStep_existsUnique`: Crank–Nicolson (`θ = 1 / 2`) non-vacuity witness
  with phase-change boundary forcing (`s_prev = 2`, `s_next = -3`).

## Source correspondence

- Implicit system residual `\Phi` (`def:Phi`): `main.tex`
  (lines 606–618).
- Continuity of `\Phi` and box-shaped polyhedral partition (`eq:prop_dom_part1`–
  `eq:prop_dom_part3`, `fig:ill_partition`): `main.tex`
  (lines 620–648).
- Piecewise affine formula for `F^n ∘ \mathcal{B}` (`th:pieceAffFnbeta`, `eq:def:A(z)`):
  `main.tex` (lines 650–754).
- Jacobian `J_z` diagonal dominance, column sign-coupling, and global homeomorphism
  (`th:implUniqueSol`): `main.tex` (lines 757–774).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2504_02475

open Filter Set Topology
open scoped BigOperators Matrix

/-! ### 1. Implicit System Map `\Phi` -/

/-- Nonlinear residual map `\Phi : ℝ^κ → ℝ^κ` of the fully discrete implicit time step
(`def:Phi`, lines 608–612):
`\Phi(x) = (1 / Δt) M_h (x - η^n) + θ (F^{n+1} ∘ \mathcal{B})(x) +
(1 - θ) (F^n ∘ \mathcal{B})(η^n)`. -/
noncomputable def implicitSystemMap {κ : ℕ} (m : SpatialMesh κ) (d : DiscreteSoilData κ)
    (θ Δt s_prev s_next : ℝ) (η_prev : Fin κ → ℝ) (x : Fin κ → ℝ) : Fin κ → ℝ :=
  (1 / Δt) • (massMatrix m *ᵥ (x - η_prev)) +
    θ • stepFluxOp m d s_next (nodalBeta d x) +
    (1 - θ) • stepFluxOp m d s_prev (nodalBeta d η_prev)

/-- Definitional unfolding of `implicitSystemMap`. -/
theorem implicitSystemMap_def {κ : ℕ} (m : SpatialMesh κ) (d : DiscreteSoilData κ)
    (θ Δt s_prev s_next : ℝ) (η_prev x : Fin κ → ℝ) :
    implicitSystemMap m d θ Δt s_prev s_next η_prev x =
      (1 / Δt) • (massMatrix m *ᵥ (x - η_prev)) +
        θ • stepFluxOp m d s_next (nodalBeta d x) +
        (1 - θ) • stepFluxOp m d s_prev (nodalBeta d η_prev) :=
  rfl

/-- Root characterization (`line 613`): `x` is a root of `\Phi` if and only if `x` satisfies the
nonlinear algebraic system `eq:fully_disc_implicit`. -/
theorem implicitSystemMap_eq_zero_iff {κ : ℕ} (m : SpatialMesh κ) (d : DiscreteSoilData κ)
    (θ Δt s_prev s_next : ℝ) (η_prev x : Fin κ → ℝ) :
    implicitSystemMap m d θ Δt s_prev s_next η_prev x = 0 ↔
      (1 / Δt) • (massMatrix m *ᵥ (x - η_prev)) =
        -((1 - θ) • stepFluxOp m d s_prev (nodalBeta d η_prev) +
          θ • stepFluxOp m d s_next (nodalBeta d x)) := by
  rw [implicitSystemMap_def]
  constructor
  · intro h
    ext i
    have hi := congr_fun h i
    simp only [Pi.add_apply, Pi.neg_apply, Pi.zero_apply] at hi ⊢
    linarith
  · intro h
    ext i
    have hi := congr_fun h i
    simp only [Pi.add_apply, Pi.neg_apply, Pi.zero_apply] at hi ⊢
    linarith

/-- Equivalence between `IsFullyDiscreteStep` and vanishing of `implicitSystemMap` on the interior
and right nodal enthalpies `Fin.tail η_next`. -/
theorem isFullyDiscreteStep_iff_implicitSystemMap {κ : ℕ} (m : SpatialMesh κ)
    (d : DiscreteSoilData κ) (θ Δt s_prev s_next : ℝ)
    (η_prev γ_prev η_next γ_next : Fin (κ + 1) → ℝ) :
    IsFullyDiscreteStep m d θ Δt s_prev s_next η_prev γ_prev η_next γ_next ↔
      0 ≤ θ ∧ θ ≤ 1 ∧ 0 < Δt ∧
        γ_prev = Fin.cons s_prev (nodalBeta d (Fin.tail η_prev)) ∧
        enthalpyTemp (d.c_f 0) (d.c_u 0) (d.L 0) (η_prev 0) = s_prev ∧
        γ_next = Fin.cons s_next (nodalBeta d (Fin.tail η_next)) ∧
        enthalpyTemp (d.c_f 0) (d.c_u 0) (d.L 0) (η_next 0) = s_next ∧
        implicitSystemMap m d θ Δt s_prev s_next (Fin.tail η_prev) (Fin.tail η_next) = 0 := by
  rw [isFullyDiscreteStep_iff_nonlinearSystem, implicitSystemMap_eq_zero_iff]

/-! ### 2. Box-Shaped Polyhedral Partition `(P_z)_{z ∈ \mathcal{Z}}` -/

/-- The three thermodynamic phase regimes (`{-1, 0, 1}` in `eq:prop_dom_part1`): frozen (`η < 0`),
mushy (`0 ≤ η ≤ L`), and unfrozen (`L < η`). -/
inductive PhaseZone where
  | frozen
  | mushy
  | unfrozen
  deriving DecidableEq

/-- Integer label `{-1, 0, 1}` corresponding to a `PhaseZone` (`eq:prop_dom_part1`). -/
def PhaseZone.toInt : PhaseZone → ℤ
  | .frozen => -1
  | .mushy => 0
  | .unfrozen => 1

@[simp]
theorem PhaseZone.toInt_frozen : PhaseZone.frozen.toInt = -1 := rfl

@[simp]
theorem PhaseZone.toInt_mushy : PhaseZone.mushy.toInt = 0 := rfl

@[simp]
theorem PhaseZone.toInt_unfrozen : PhaseZone.unfrozen.toInt = 1 := rfl

/-- Injectivity of the integer coding `PhaseZone.toInt : PhaseZone → ℤ`. -/
theorem PhaseZone.toInt_injective : Function.Injective PhaseZone.toInt := by
  intro a b
  cases a <;> cases b <;> decide

instance : Fintype PhaseZone where
  elems := {.frozen, .mushy, .unfrozen}
  complete z := by cases z <;> simp

/-- `PhaseZone` has cardinality `3`. -/
theorem card_phaseZone : Fintype.card PhaseZone = 3 := rfl

/-- Coordinatewise phase classification map `q_i : ℝ → {-1, 0, 1}` (`eq:prop_dom_part1`,
lines 624–632). -/
noncomputable def phaseZoneOf (L η : ℝ) : PhaseZone :=
  if η < 0 then .frozen else if η ≤ L then .mushy else .unfrozen

/-- Definitional unfolding of `phaseZoneOf`. -/
theorem phaseZoneOf_def (L η : ℝ) :
    phaseZoneOf L η = if η < 0 then .frozen else if η ≤ L then .mushy else .unfrozen :=
  rfl

/-- Characterization of the frozen zone `q_i(η) = -1`. -/
@[simp]
theorem phaseZoneOf_eq_frozen_iff {L η : ℝ} :
    phaseZoneOf L η = .frozen ↔ η < 0 := by
  rw [phaseZoneOf_def]
  split_ifs with h1 h2 <;> simp [h1]

/-- Characterization of the mushy zone `q_i(η) = 0`. -/
@[simp]
theorem phaseZoneOf_eq_mushy_iff {L η : ℝ} :
    phaseZoneOf L η = .mushy ↔ 0 ≤ η ∧ η ≤ L := by
  rw [phaseZoneOf_def]
  split_ifs with h1 h2
  · simp [h1]
  · simp [not_lt.mp h1, h2]
  · simp [h2]

/-- Characterization of the unfrozen zone `q_i(η) = 1` when `0 < L`. -/
@[simp]
theorem phaseZoneOf_eq_unfrozen_iff {L η : ℝ} (hL : 0 < L) :
    phaseZoneOf L η = .unfrozen ↔ L < η := by
  rw [phaseZoneOf_def]
  split_ifs with h1 h2
  · simp; linarith
  · simp [h2]
  · simp [not_le.mp h2]

/-- Box-shaped polyhedron `P_z := ∏_{i=1}^κ q_i^{-1}(z_i) ⊆ ℝ^κ` associated with a phase
signature `z : Fin κ → PhaseZone` (`eq:prop_dom_part3`, lines 637–640). -/
def phasePolyhedron {κ : ℕ} (d : DiscreteSoilData κ) (z : Fin κ → PhaseZone) :
    Set (Fin κ → ℝ) :=
  {x | ∀ i : Fin κ, phaseZoneOf (d.L i.succ) (x i) = z i}

/-- Definitional unfolding of `phasePolyhedron`. -/
theorem phasePolyhedron_def {κ : ℕ} (d : DiscreteSoilData κ) (z : Fin κ → PhaseZone) :
    phasePolyhedron d z = {x | ∀ i : Fin κ, phaseZoneOf (d.L i.succ) (x i) = z i} :=
  rfl

/-- Membership characterization for `phasePolyhedron d z`. -/
@[simp]
theorem mem_phasePolyhedron_iff {κ : ℕ} {d : DiscreteSoilData κ} {z : Fin κ → PhaseZone}
    {x : Fin κ → ℝ} :
    x ∈ phasePolyhedron d z ↔ ∀ i : Fin κ, phaseZoneOf (d.L i.succ) (x i) = z i :=
  Iff.rfl

/-- Distinct phase signatures `z₁ ≠ z₂` define pairwise disjoint polyhedra `P_{z₁}` and `P_{z₂}`
(`line 648`). -/
theorem disjoint_phasePolyhedron {κ : ℕ} (d : DiscreteSoilData κ)
    {z₁ z₂ : Fin κ → PhaseZone} (hne : z₁ ≠ z₂) :
    Disjoint (phasePolyhedron d z₁) (phasePolyhedron d z₂) := by
  rw [Set.disjoint_left]
  intro x hx₁ hx₂
  apply hne
  ext i
  rw [← hx₁ i, ← hx₂ i]

/-- The family `(P_z)_{z ∈ \mathcal{Z}}` covers `ℝ^κ` (`line 648`). -/
theorem iUnion_phasePolyhedron_eq_univ {κ : ℕ} (d : DiscreteSoilData κ) :
    (⋃ z, phasePolyhedron d z) = Set.univ := by
  ext x
  simp only [Set.mem_iUnion, mem_phasePolyhedron_iff, Set.mem_univ, iff_true]
  exact ⟨fun i ↦ phaseZoneOf (d.L i.succ) (x i), fun _ ↦ rfl⟩

/-- Closed 1D phase interval `(-∞, 0]`, `[0, L]`, or `[L, ∞)` corresponding to each `PhaseZone`. -/
def phaseZoneClosedInterval (L : ℝ) : PhaseZone → Set ℝ
  | .frozen => Set.Iic 0
  | .mushy => Set.Icc 0 L
  | .unfrozen => Set.Ici L

@[simp]
theorem phaseZoneClosedInterval_frozen (L : ℝ) :
    phaseZoneClosedInterval L .frozen = Set.Iic 0 :=
  rfl

@[simp]
theorem phaseZoneClosedInterval_mushy (L : ℝ) :
    phaseZoneClosedInterval L .mushy = Set.Icc 0 L :=
  rfl

@[simp]
theorem phaseZoneClosedInterval_unfrozen (L : ℝ) :
    phaseZoneClosedInterval L .unfrozen = Set.Ici L :=
  rfl

/-- Explicit characterization of the topological closure `\overline{P_z}` as the Cartesian product
of the closed intervals `(-∞, 0]`, `[0, L_{i+1}]`, and `[L_{i+1}, ∞)`. -/
theorem closure_phasePolyhedron_eq {κ : ℕ} (d : DiscreteSoilData κ) (z : Fin κ → PhaseZone) :
    closure (phasePolyhedron d z) =
      {x : Fin κ → ℝ | ∀ i : Fin κ, x i ∈ phaseZoneClosedInterval (d.L i.succ) (z i)} := by
  have hpi : phasePolyhedron d z =
      Set.univ.pi fun i : Fin κ ↦ {t : ℝ | phaseZoneOf (d.L i.succ) t = z i} := by
    ext x
    simp [phasePolyhedron_def]
  rw [hpi, closure_pi_set]
  ext x
  simp only [Set.mem_pi, Set.mem_univ, forall_true_left, Set.mem_ofPred_eq]
  refine forall_congr' fun i ↦ ?_
  have hL : 0 < d.L i.succ := d.hL i.succ
  cases hzi : z i
  · have hset : {t : ℝ | phaseZoneOf (d.L i.succ) t = .frozen} = Set.Iio 0 := by
      ext t
      simp
    rw [hset, closure_Iio]
    rfl
  · have hset : {t : ℝ | phaseZoneOf (d.L i.succ) t = .mushy} = Set.Icc 0 (d.L i.succ) := by
      ext t
      simp
    rw [hset, isClosed_Icc.closure_eq]
    rfl
  · have hset : {t : ℝ | phaseZoneOf (d.L i.succ) t = .unfrozen} = Set.Ioi (d.L i.succ) := by
      ext t
      simp [hL]
    rw [hset, closure_Ioi]
    rfl

/-- Explicit coordinatewise membership characterization for `closure (phasePolyhedron d z)`. -/
theorem mem_closure_phasePolyhedron_iff {κ : ℕ} (d : DiscreteSoilData κ)
    (z : Fin κ → PhaseZone) (x : Fin κ → ℝ) :
    x ∈ closure (phasePolyhedron d z) ↔
      ∀ i : Fin κ,
        match z i with
        | .frozen => x i ≤ 0
        | .mushy => 0 ≤ x i ∧ x i ≤ d.L i.succ
        | .unfrozen => d.L i.succ ≤ x i := by
  rw [closure_phasePolyhedron_eq]
  refine forall_congr' fun i ↦ ?_
  cases z i <;> rfl

/-- The closure `\overline{P_z}` of every phase polyhedron `P_z` is closed in `ℝ^κ`. -/
theorem isClosed_closure_phasePolyhedron {κ : ℕ} (d : DiscreteSoilData κ)
    (z : Fin κ → PhaseZone) :
    IsClosed (closure (phasePolyhedron d z)) :=
  isClosed_closure

/-! ### 3. Piecewise Affine Representation of `F^n ∘ \mathcal{B}` -/

/-- Elementwise thermal conductance rate `r_i^z := k_i(z) / h_i` (`line 670`). -/
noncomputable def elemConductanceRate {κ : ℕ} (m : SpatialMesh κ) (d : DiscreteSoilData κ)
    (i : Fin κ) : PhaseZone → ℝ
  | .frozen => d.k_f i / m.elemSize i
  | .mushy => d.k_m i / m.elemSize i
  | .unfrozen => d.k_u i / m.elemSize i

/-- Definitional evaluation of `elemConductanceRate` by phase zone. -/
theorem elemConductanceRate_def {κ : ℕ} (m : SpatialMesh κ) (d : DiscreteSoilData κ)
    (i : Fin κ) (pz : PhaseZone) :
    elemConductanceRate m d i pz =
      match pz with
      | .frozen => d.k_f i / m.elemSize i
      | .mushy => d.k_m i / m.elemSize i
      | .unfrozen => d.k_u i / m.elemSize i := by
  cases pz <;> rfl

/-- Strict positivity of `elemConductanceRate m d i pz` for every element `i` and phase zone
`pz`. -/
theorem elemConductanceRate_pos {κ : ℕ} (m : SpatialMesh κ) (d : DiscreteSoilData κ)
    (i : Fin κ) (pz : PhaseZone) :
    0 < elemConductanceRate m d i pz := by
  cases pz
  · exact div_pos (d.hk_f i) (m.elemSize_pos i)
  · exact div_pos (d.hk_m i) (m.elemSize_pos i)
  · exact div_pos (d.hk_u i) (m.elemSize_pos i)

/-- Inverse nodal volumetric heat capacity `g_i^z := \mathbf{1}_{z = -1} / c_i^f +
\mathbf{1}_{z = 1} / c_i^u` at interior/right node `i.succ` (`line 670`). -/
noncomputable def nodalInvHeatCap {κ : ℕ} (d : DiscreteSoilData κ) (i : Fin κ) : PhaseZone → ℝ
  | .frozen => 1 / d.c_f i.succ
  | .mushy => 0
  | .unfrozen => 1 / d.c_u i.succ

/-- Definitional evaluation of `nodalInvHeatCap` by phase zone. -/
theorem nodalInvHeatCap_def {κ : ℕ} (d : DiscreteSoilData κ) (i : Fin κ) (pz : PhaseZone) :
    nodalInvHeatCap d i pz =
      match pz with
      | .frozen => 1 / d.c_f i.succ
      | .mushy => 0
      | .unfrozen => 1 / d.c_u i.succ := by
  cases pz <;> rfl

/-- Nonnegativity of `nodalInvHeatCap d i pz`. -/
theorem nodalInvHeatCap_nonneg {κ : ℕ} (d : DiscreteSoilData κ) (i : Fin κ) (pz : PhaseZone) :
    0 ≤ nodalInvHeatCap d i pz := by
  cases pz
  · exact (one_div_pos.mpr (d.hc_f i.succ)).le
  · exact le_rfl
  · exact (one_div_pos.mpr (d.hc_u i.succ)).le

/-- Strict positivity of `nodalInvHeatCap d i pz` whenever `pz ≠ .mushy`. -/
theorem nodalInvHeatCap_pos_of_ne_mushy {κ : ℕ} (d : DiscreteSoilData κ) (i : Fin κ)
    {pz : PhaseZone} (hpz : pz ≠ .mushy) :
    0 < nodalInvHeatCap d i pz := by
  cases pz
  · exact one_div_pos.mpr (d.hc_f i.succ)
  · exact absurd rfl hpz
  · exact one_div_pos.mpr (d.hc_u i.succ)

/-- Latent-heat shift vector `b(z)_i := \mathbf{1}_{z_i = 1} L_{i+1}` (`line 673`). -/
noncomputable def zoneShiftVec {κ : ℕ} (d : DiscreteSoilData κ) (z : Fin κ → PhaseZone)
    (i : Fin κ) : ℝ :=
  if z i = .unfrozen then d.L i.succ else 0

/-- Definitional unfolding of `zoneShiftVec`. -/
theorem zoneShiftVec_def {κ : ℕ} (d : DiscreteSoilData κ) (z : Fin κ → PhaseZone) (i : Fin κ) :
    zoneShiftVec d z i = if z i = .unfrozen then d.L i.succ else 0 :=
  rfl

/-- Boundary flux vector `c^n := [-r_1^{\mathrm{sgn}(s^n)} s^n, 0, …, 0]^T` (`line 677`). -/
noncomputable def bdryFluxVec {κ : ℕ} (m : SpatialMesh κ) (d : DiscreteSoilData κ)
    (s : ℝ) (i : Fin κ) : ℝ :=
  if i.val = 0 then -(elemThermalCond d i s / m.elemSize i) * s else 0

/-- Definitional unfolding of `bdryFluxVec`. -/
theorem bdryFluxVec_def {κ : ℕ} (m : SpatialMesh κ) (d : DiscreteSoilData κ) (s : ℝ) (i : Fin κ) :
    bdryFluxVec m d s i = if i.val = 0 then -(elemThermalCond d i s / m.elemSize i) * s else 0 :=
  rfl

@[simp]
theorem bdryFluxVec_zero {κ : ℕ} (m : SpatialMesh κ) (d : DiscreteSoilData κ) :
    bdryFluxVec m d 0 = 0 := by
  ext i
  simp [bdryFluxVec]

/-- Main diagonal entries of the cell stiffness matrix `A(z)` (`eq:def:A(z)`, lines 660–668). -/
noncomputable def fluxZoneDiag {κ : ℕ} (m : SpatialMesh κ) (d : DiscreteSoilData κ)
    (z : Fin κ → PhaseZone) (j : Fin κ) : ℝ :=
  if hj : j.val + 1 < κ then
    (elemConductanceRate m d j (z j) + elemConductanceRate m d ⟨j.val + 1, hj⟩ (z j)) *
      nodalInvHeatCap d j (z j)
  else
    elemConductanceRate m d j (z j) * nodalInvHeatCap d j (z j)

/-- Definitional unfolding of `fluxZoneDiag`. -/
theorem fluxZoneDiag_def {κ : ℕ} (m : SpatialMesh κ) (d : DiscreteSoilData κ)
    (z : Fin κ → PhaseZone) (j : Fin κ) :
    fluxZoneDiag m d z j =
      if hj : j.val + 1 < κ then
        (elemConductanceRate m d j (z j) + elemConductanceRate m d ⟨j.val + 1, hj⟩ (z j)) *
          nodalInvHeatCap d j (z j)
      else
        elemConductanceRate m d j (z j) * nodalInvHeatCap d j (z j) :=
  rfl

/-- Subdiagonal entries `A(z)_{k+1, k} = -r_{k+2}^{z_{k+1}} g_{k+1}^{z_{k+1}}` of `A(z)`
(`eq:def:A(z)`, lines 660–668). -/
noncomputable def fluxZoneSubdiag {κ : ℕ} (m : SpatialMesh κ) (d : DiscreteSoilData κ)
    (z : Fin κ → PhaseZone) (k : Fin (κ - 1)) : ℝ :=
  -(elemConductanceRate m d ⟨k.val + 1, by omega⟩ (z ⟨k.val, by omega⟩) *
    nodalInvHeatCap d ⟨k.val, by omega⟩ (z ⟨k.val, by omega⟩))

/-- Definitional unfolding of `fluxZoneSubdiag`. -/
theorem fluxZoneSubdiag_def {κ : ℕ} (m : SpatialMesh κ) (d : DiscreteSoilData κ)
    (z : Fin κ → PhaseZone) (k : Fin (κ - 1)) :
    fluxZoneSubdiag m d z k =
      -(elemConductanceRate m d ⟨k.val + 1, by omega⟩ (z ⟨k.val, by omega⟩) *
        nodalInvHeatCap d ⟨k.val, by omega⟩ (z ⟨k.val, by omega⟩)) :=
  rfl

/-- Superdiagonal entries `A(z)_{k, k+1} = -r_{k+2}^{z_{k+2}} g_{k+2}^{z_{k+2}}` of `A(z)`
(`eq:def:A(z)`, lines 660–668). -/
noncomputable def fluxZoneSuperdiag {κ : ℕ} (m : SpatialMesh κ) (d : DiscreteSoilData κ)
    (z : Fin κ → PhaseZone) (k : Fin (κ - 1)) : ℝ :=
  -(elemConductanceRate m d ⟨k.val + 1, by omega⟩ (z ⟨k.val + 1, by omega⟩) *
    nodalInvHeatCap d ⟨k.val + 1, by omega⟩ (z ⟨k.val + 1, by omega⟩))

/-- Definitional unfolding of `fluxZoneSuperdiag`. -/
theorem fluxZoneSuperdiag_def {κ : ℕ} (m : SpatialMesh κ) (d : DiscreteSoilData κ)
    (z : Fin κ → PhaseZone) (k : Fin (κ - 1)) :
    fluxZoneSuperdiag m d z k =
      -(elemConductanceRate m d ⟨k.val + 1, by omega⟩ (z ⟨k.val + 1, by omega⟩) *
        nodalInvHeatCap d ⟨k.val + 1, by omega⟩ (z ⟨k.val + 1, by omega⟩)) :=
  rfl

/-- Cell stiffness matrix `A(z) ∈ ℝ^{κ × κ}` (`eq:def:A(z)`, lines 660–668). -/
noncomputable def fluxZoneMatrix {κ : ℕ} (m : SpatialMesh κ) (d : DiscreteSoilData κ)
    (z : Fin κ → PhaseZone) : Matrix (Fin κ) (Fin κ) ℝ :=
  Matrix.tridiag κ (fluxZoneDiag m d z) (fluxZoneSubdiag m d z) (fluxZoneSuperdiag m d z)

/-- Definitional unfolding of `fluxZoneMatrix`. -/
theorem fluxZoneMatrix_def {κ : ℕ} (m : SpatialMesh κ) (d : DiscreteSoilData κ)
    (z : Fin κ → PhaseZone) :
    fluxZoneMatrix m d z =
      Matrix.tridiag κ (fluxZoneDiag m d z) (fluxZoneSubdiag m d z) (fluxZoneSuperdiag m d z) :=
  rfl

/-- Nonnegativity of `fluxZoneDiag m d z j`. -/
theorem fluxZoneDiag_nonneg {κ : ℕ} (m : SpatialMesh κ) (d : DiscreteSoilData κ)
    (z : Fin κ → PhaseZone) (j : Fin κ) :
    0 ≤ fluxZoneDiag m d z j := by
  dsimp only [fluxZoneDiag]
  split_ifs with hj
  · exact mul_nonneg
      (add_nonneg (elemConductanceRate_pos m d j (z j)).le
        (elemConductanceRate_pos m d ⟨j.val + 1, hj⟩ (z j)).le)
      (nodalInvHeatCap_nonneg d j (z j))
  · exact mul_nonneg (elemConductanceRate_pos m d j (z j)).le
      (nodalInvHeatCap_nonneg d j (z j))

/-- Diagonal affine representation of `\mathcal{B}(\eta)` on `P_z` (`lines 687–696`):
`\mathcal{B}(\eta)_i = g_i^{z_i} (\eta_i - b(z)_i)`. -/
theorem nodalBeta_eq_on_phasePolyhedron {κ : ℕ} (d : DiscreteSoilData κ)
    (z : Fin κ → PhaseZone) {η : Fin κ → ℝ} (hη : η ∈ phasePolyhedron d z) (i : Fin κ) :
    nodalBeta d η i = nodalInvHeatCap d i (z i) * (η i - zoneShiftVec d z i) := by
  have hzi := hη i
  have hL : 0 < d.L i.succ := d.hL i.succ
  change enthalpyTemp (d.c_f i.succ) (d.c_u i.succ) (d.L i.succ) (η i) =
    nodalInvHeatCap d i (z i) * (η i - zoneShiftVec d z i)
  cases hz : z i
  · rw [hz, phaseZoneOf_eq_frozen_iff] at hzi
    rw [enthalpyTemp_of_nonpos hzi.le]
    simp [nodalInvHeatCap, zoneShiftVec, hz]
    ring
  · rw [hz, phaseZoneOf_eq_mushy_iff] at hzi
    simp only [nodalInvHeatCap, zoneShiftVec, hz, reduceCtorEq, ↓reduceIte, zero_mul]
    rcases eq_or_lt_of_le hzi.1 with h0 | h0
    · rw [← h0, enthalpyTemp_zero]
    · rcases eq_or_lt_of_le hzi.2 with hL_eq | hL_lt
      · rw [hL_eq, enthalpyTemp_latent hL]
      · exact enthalpyTemp_of_pos_of_lt h0 hL_lt
  · rw [hz, phaseZoneOf_eq_unfrozen_iff hL] at hzi
    rw [enthalpyTemp_of_ge hL hzi.le]
    simp only [nodalInvHeatCap, zoneShiftVec, hz, ↓reduceIte]
    ring

private lemma elemThermalCond_nodalBeta_div_elemSize {κ : ℕ} (m : SpatialMesh κ)
    (d : DiscreteSoilData κ) (z : Fin κ → PhaseZone) {η : Fin κ → ℝ}
    (hη : η ∈ phasePolyhedron d z) (i j : Fin κ) :
    elemThermalCond d i (nodalBeta d η j) / m.elemSize i = elemConductanceRate m d i (z j) := by
  have hzj := hη j
  have hL : 0 < d.L j.succ := d.hL j.succ
  have hcf : 0 < d.c_f j.succ := d.hc_f j.succ
  have hcu : 0 < d.c_u j.succ := d.hc_u j.succ
  rw [nodalBeta_eq_on_phasePolyhedron d z hη j]
  cases hz : z j
  · rw [hz, phaseZoneOf_eq_frozen_iff] at hzj
    have hneg : nodalInvHeatCap d j .frozen * (η j - zoneShiftVec d z j) < 0 := by
      simp only [nodalInvHeatCap, zoneShiftVec, hz, reduceCtorEq, ↓reduceIte, sub_zero]
      exact mul_neg_of_pos_of_neg (one_div_pos.mpr hcf) hzj
    rw [elemThermalCond_def, thermalCond_of_neg hneg]
    rfl
  · rw [hz, phaseZoneOf_eq_mushy_iff] at hzj
    have hzero : nodalInvHeatCap d j .mushy * (η j - zoneShiftVec d z j) = 0 := by
      simp [nodalInvHeatCap]
    rw [hzero, elemThermalCond_def, thermalCond_zero]
    rfl
  · rw [hz, phaseZoneOf_eq_unfrozen_iff hL] at hzj
    have hpos : 0 < nodalInvHeatCap d j .unfrozen * (η j - zoneShiftVec d z j) := by
      simp only [nodalInvHeatCap, zoneShiftVec, hz, ↓reduceIte]
      exact mul_pos (one_div_pos.mpr hcu) (sub_pos.mpr hzj)
    rw [elemThermalCond_def, thermalCond_of_pos hpos]
    rfl

private lemma elementFlux_cons_nodalBeta_eq {κ : ℕ} (m : SpatialMesh κ) (d : DiscreteSoilData κ)
    (z : Fin κ → PhaseZone) (s : ℝ) {η : Fin κ → ℝ} (hη : η ∈ phasePolyhedron d z)
    (j : Fin κ) :
    elementFlux m d (Fin.cons s (nodalBeta d η)) j =
      (if h : 0 < j.val then
        -(elemConductanceRate m d j (z ⟨j.val - 1, by omega⟩) *
            nodalInvHeatCap d ⟨j.val - 1, by omega⟩ (z ⟨j.val - 1, by omega⟩)) *
          (η ⟨j.val - 1, by omega⟩ - zoneShiftVec d z ⟨j.val - 1, by omega⟩)
      else 0) +
      (elemConductanceRate m d j (z j) * nodalInvHeatCap d j (z j)) *
        (η j - zoneShiftVec d z j) +
      bdryFluxVec m d s j := by
  rw [elementFlux_def]
  simp only [Fin.cons_succ]
  have hterm1 :
      elemThermalCond d j (nodalBeta d η j) * nodalBeta d η j / m.elemSize j =
        (elemConductanceRate m d j (z j) * nodalInvHeatCap d j (z j)) *
          (η j - zoneShiftVec d z j) := by
    calc
      elemThermalCond d j (nodalBeta d η j) * nodalBeta d η j / m.elemSize j =
          (elemThermalCond d j (nodalBeta d η j) / m.elemSize j) * nodalBeta d η j := by ring
      _ = elemConductanceRate m d j (z j) *
            (nodalInvHeatCap d j (z j) * (η j - zoneShiftVec d z j)) := by
          rw [elemThermalCond_nodalBeta_div_elemSize m d z hη j j,
            nodalBeta_eq_on_phasePolyhedron d z hη j]
      _ = (elemConductanceRate m d j (z j) * nodalInvHeatCap d j (z j)) *
            (η j - zoneShiftVec d z j) := by ring
  by_cases hj0 : j.val = 0
  · have hcast0 : j.castSucc = 0 := Fin.ext hj0
    rw [hcast0, Fin.cons_zero, sub_div, hterm1, dite_eq_right (by omega)]
    simp only [bdryFluxVec, hj0, ↓reduceIte]
    ring
  · have hj_pos : 0 < j.val := Nat.pos_of_ne_zero hj0
    let jm : Fin κ := ⟨j.val - 1, by omega⟩
    have hcast_succ : j.castSucc = jm.succ := Fin.ext (by dsimp [jm]; omega)
    rw [hcast_succ, Fin.cons_succ, sub_div, hterm1, dite_eq_left hj_pos]
    have hterm0 :
        elemThermalCond d j (nodalBeta d η jm) * nodalBeta d η jm / m.elemSize j =
          (elemConductanceRate m d j (z jm) * nodalInvHeatCap d jm (z jm)) *
            (η jm - zoneShiftVec d z jm) := by
      calc
        elemThermalCond d j (nodalBeta d η jm) * nodalBeta d η jm / m.elemSize j =
            (elemThermalCond d j (nodalBeta d η jm) / m.elemSize j) * nodalBeta d η jm := by ring
        _ = elemConductanceRate m d j (z jm) *
              (nodalInvHeatCap d jm (z jm) * (η jm - zoneShiftVec d z jm)) := by
            rw [elemThermalCond_nodalBeta_div_elemSize m d z hη j jm,
              nodalBeta_eq_on_phasePolyhedron d z hη jm]
        _ = (elemConductanceRate m d j (z jm) * nodalInvHeatCap d jm (z jm)) *
              (η jm - zoneShiftVec d z jm) := by ring
    rw [hterm0]
    simp only [bdryFluxVec, hj0, ↓reduceIte]
    ring

private theorem fluxOp_apply {κ : ℕ} (m : SpatialMesh κ) (d : DiscreteSoilData κ)
    (γ : Fin (κ + 1) → ℝ) (i : Fin κ) :
    fluxOp m d γ i =
      if h : i.val + 1 < κ then elementFlux m d γ i - elementFlux m d γ ⟨i.val + 1, h⟩
      else elementFlux m d γ i :=
  rfl

/-- **Piecewise affine representation of `F^n ∘ \mathcal{B}`** (`th:pieceAffFnbeta`,
lines 653–754): on every polyhedron `P_z`,
`(F^n ∘ \mathcal{B})(\eta) = A(z) [\eta - b(z)] + c^n`. -/
theorem stepFluxOp_nodalBeta_eq_on_phasePolyhedron {κ : ℕ} (m : SpatialMesh κ)
    (d : DiscreteSoilData κ) (z : Fin κ → PhaseZone) (s : ℝ) {η : Fin κ → ℝ}
    (hη : η ∈ phasePolyhedron d z) :
    stepFluxOp m d s (nodalBeta d η) =
      fluxZoneMatrix m d z *ᵥ (η - zoneShiftVec d z) + bdryFluxVec m d s := by
  ext i
  change fluxOp m d (Fin.cons s (nodalBeta d η)) i =
    (fluxZoneMatrix m d z *ᵥ (η - zoneShiftVec d z)) i + bdryFluxVec m d s i
  rw [fluxZoneMatrix, Matrix.mulVec_tridiag_apply, fluxOp_apply]
  by_cases hi : i.val + 1 < κ
  · rw [dite_eq_left hi, dite_eq_left hi]
    let i₁ : Fin κ := ⟨i.val + 1, hi⟩
    have hi₁_pos : 0 < i₁.val := by dsimp [i₁]; omega
    have hi₁_sub : (⟨i₁.val - 1, by omega⟩ : Fin κ) = i := Fin.ext rfl
    have hbdry_i₁ : bdryFluxVec m d s i₁ = 0 := by
      simp [bdryFluxVec, i₁]
    rw [elementFlux_cons_nodalBeta_eq m d z s hη i,
      elementFlux_cons_nodalBeta_eq m d z s hη i₁]
    simp only [dite_eq_left hi₁_pos, hi₁_sub, hbdry_i₁]
    dsimp only [Pi.sub_apply, fluxZoneDiag, fluxZoneSubdiag, fluxZoneSuperdiag]
    rw [dite_eq_left hi]
    have hnext_eq : (⟨i.val + 1, by omega⟩ : Fin κ) = i₁ := rfl
    rw [hnext_eq]
    by_cases hi0 : 0 < i.val
    · rw [dite_eq_left hi0, dite_eq_left hi0]
      have hprev_eq : (⟨i.val - 1 + 1, by omega⟩ : Fin κ) = i := Fin.ext (by dsimp; omega)
      rw [hprev_eq]
      ring
    · rw [dite_eq_right hi0, dite_eq_right hi0]
      ring
  · rw [dite_eq_right hi, dite_eq_right hi, elementFlux_cons_nodalBeta_eq m d z s hη i]
    dsimp only [Pi.sub_apply, fluxZoneDiag, fluxZoneSubdiag]
    rw [dite_eq_right hi]
    by_cases hi0 : 0 < i.val
    · rw [dite_eq_left hi0, dite_eq_left hi0]
      have hprev_eq : (⟨i.val - 1 + 1, by omega⟩ : Fin κ) = i := Fin.ext (by dsimp; omega)
      rw [hprev_eq]
      ring
    · rw [dite_eq_right hi0, dite_eq_right hi0]
      ring

/-! ### 4. Continuity and Piecewise Affine Structure of `\Phi` -/

private lemma continuous_elemThermalCond_mul_cons_nodalBeta {κ : ℕ} (d : DiscreteSoilData κ)
    (s : ℝ) (j : Fin κ) (u : Fin (κ + 1)) :
    Continuous fun x : Fin κ → ℝ ↦
      elemThermalCond d j ((Fin.cons (α := fun _ ↦ ℝ) s (nodalBeta d x)) u) *
        (Fin.cons (α := fun _ ↦ ℝ) s (nodalBeta d x)) u := by
  refine Fin.cases ?_ ?_ u
  · simp only [Fin.cons_zero]
    exact continuous_const
  · intro k
    simp only [Fin.cons_succ]
    have h1d : Continuous fun e : ℝ ↦
        thermalCond (d.k_f j) (d.k_m j) (d.k_u j)
            (enthalpyTemp (d.c_f k.succ) (d.c_u k.succ) (d.L k.succ) e) *
          enthalpyTemp (d.c_f k.succ) (d.c_u k.succ) (d.L k.succ) e :=
      continuous_thermalCond_mul_enthalpyTemp (d.hc_f k.succ) (d.hc_u k.succ) (d.hL k.succ)
    exact h1d.comp (continuous_apply k)

/-- Global continuity of `x ↦ stepFluxOp m d s (nodalBeta d x)` across phase transitions
(`line 620`). -/
theorem continuous_stepFluxOp_nodalBeta {κ : ℕ} (m : SpatialMesh κ) (d : DiscreteSoilData κ)
    (s : ℝ) :
    Continuous fun x : Fin κ → ℝ ↦ stepFluxOp m d s (nodalBeta d x) := by
  have helem : ∀ j : Fin κ,
      Continuous fun x : Fin κ → ℝ ↦ elementFlux m d (Fin.cons s (nodalBeta d x)) j := by
    intro j
    simp only [elementFlux_def]
    exact ((continuous_elemThermalCond_mul_cons_nodalBeta d s j j.succ).sub
      (continuous_elemThermalCond_mul_cons_nodalBeta d s j j.castSucc)).div_const _
  refine continuous_pi fun i ↦ ?_
  change Continuous fun x : Fin κ → ℝ ↦ fluxOp m d (Fin.cons s (nodalBeta d x)) i
  simp_rw [fluxOp_apply]
  split_ifs with hi
  · exact (helem i).sub (helem ⟨i.val + 1, hi⟩)
  · exact helem i

/-- Global continuity of the implicit residual map `\Phi` (`line 620`). -/
theorem continuous_implicitSystemMap {κ : ℕ} (m : SpatialMesh κ) (d : DiscreteSoilData κ)
    (θ Δt s_prev s_next : ℝ) (η_prev : Fin κ → ℝ) :
    Continuous (implicitSystemMap m d θ Δt s_prev s_next η_prev) := by
  have hlin : Continuous fun x : Fin κ → ℝ ↦ (1 / Δt) • (massMatrix m *ᵥ (x - η_prev)) := by
    refine continuous_pi fun i ↦ ?_
    simp only [Pi.smul_apply, massMatrix_mulVec_apply, Pi.sub_apply, smul_eq_mul]
    exact continuous_const.mul (continuous_const.mul ((continuous_apply i).sub continuous_const))
  have hflux : Continuous fun x : Fin κ → ℝ ↦ θ • stepFluxOp m d s_next (nodalBeta d x) :=
    (continuous_stepFluxOp_nodalBeta m d s_next).const_smul θ
  exact (hlin.add hflux).add continuous_const

/-! ### 5. Jacobian Matrix `J_z` and Fujisawa–Kuh Global Homeomorphism -/

/-- Main diagonal entries of the cell Jacobian `J_z = (1 / Δt) M_h + θ A(z)` (`line 767`). -/
noncomputable def implicitJacDiag {κ : ℕ} (m : SpatialMesh κ) (d : DiscreteSoilData κ)
    (θ Δt : ℝ) (z : Fin κ → PhaseZone) (j : Fin κ) : ℝ :=
  (1 / Δt) * massMatrix m j j + θ * fluxZoneDiag m d z j

/-- Definitional unfolding of `implicitJacDiag`. -/
theorem implicitJacDiag_def {κ : ℕ} (m : SpatialMesh κ) (d : DiscreteSoilData κ)
    (θ Δt : ℝ) (z : Fin κ → PhaseZone) (j : Fin κ) :
    implicitJacDiag m d θ Δt z j = (1 / Δt) * massMatrix m j j + θ * fluxZoneDiag m d z j :=
  rfl

/-- Subdiagonal entries of the cell Jacobian `J_z` (`line 763`). -/
noncomputable def implicitJacSubdiag {κ : ℕ} (m : SpatialMesh κ) (d : DiscreteSoilData κ)
    (θ : ℝ) (z : Fin κ → PhaseZone) (k : Fin (κ - 1)) : ℝ :=
  θ * fluxZoneSubdiag m d z k

/-- Definitional unfolding of `implicitJacSubdiag`. -/
theorem implicitJacSubdiag_def {κ : ℕ} (m : SpatialMesh κ) (d : DiscreteSoilData κ)
    (θ : ℝ) (z : Fin κ → PhaseZone) (k : Fin (κ - 1)) :
    implicitJacSubdiag m d θ z k = θ * fluxZoneSubdiag m d z k :=
  rfl

/-- Superdiagonal entries of the cell Jacobian `J_z` (`line 763`). -/
noncomputable def implicitJacSuperdiag {κ : ℕ} (m : SpatialMesh κ) (d : DiscreteSoilData κ)
    (θ : ℝ) (z : Fin κ → PhaseZone) (k : Fin (κ - 1)) : ℝ :=
  θ * fluxZoneSuperdiag m d z k

/-- Definitional unfolding of `implicitJacSuperdiag`. -/
theorem implicitJacSuperdiag_def {κ : ℕ} (m : SpatialMesh κ) (d : DiscreteSoilData κ)
    (θ : ℝ) (z : Fin κ → PhaseZone) (k : Fin (κ - 1)) :
    implicitJacSuperdiag m d θ z k = θ * fluxZoneSuperdiag m d z k :=
  rfl

/-- Tridiagonal cell Jacobian `J_z ∈ ℝ^{κ × κ}` associated with phase zone `z` (`line 759`). -/
noncomputable def implicitJacobian {κ : ℕ} (m : SpatialMesh κ) (d : DiscreteSoilData κ)
    (θ Δt : ℝ) (z : Fin κ → PhaseZone) : Matrix (Fin κ) (Fin κ) ℝ :=
  Matrix.tridiag κ (implicitJacDiag m d θ Δt z) (implicitJacSubdiag m d θ z)
    (implicitJacSuperdiag m d θ z)

/-- Definitional unfolding of `implicitJacobian`. -/
theorem implicitJacobian_def {κ : ℕ} (m : SpatialMesh κ) (d : DiscreteSoilData κ)
    (θ Δt : ℝ) (z : Fin κ → PhaseZone) :
    implicitJacobian m d θ Δt z =
      Matrix.tridiag κ (implicitJacDiag m d θ Δt z) (implicitJacSubdiag m d θ z)
        (implicitJacSuperdiag m d θ z) :=
  rfl

private theorem massMatrix_apply_of_ne {κ : ℕ} (m : SpatialMesh κ) {i j : Fin κ} (hij : i ≠ j) :
    massMatrix m i j = 0 := by
  rw [massMatrix_apply_eq_tildeMassMatrix, tildeMassMatrix_apply_succ_col, ite_eq_right hij]

/-- Matrix identity `J_z = (1 / Δt) M_h + θ A(z)` (`line 759`). -/
theorem implicitJacobian_eq {κ : ℕ} (m : SpatialMesh κ) (d : DiscreteSoilData κ)
    (θ Δt : ℝ) (z : Fin κ → PhaseZone) :
    implicitJacobian m d θ Δt z =
      (1 / Δt) • massMatrix m + θ • fluxZoneMatrix m d z := by
  ext i j
  simp only [implicitJacobian, fluxZoneMatrix, Matrix.add_apply, Matrix.smul_apply,
    smul_eq_mul, Matrix.tridiag_def, Matrix.of_apply]
  by_cases hij : i = j
  · subst hij
    simp [implicitJacDiag]
  · have hmass : massMatrix m i j = 0 := massMatrix_apply_of_ne m hij
    by_cases h1 : i.val + 1 = j.val
    · simp [hij, h1, hmass, implicitJacSuperdiag]
    · by_cases h2 : j.val + 1 = i.val
      · simp [hij, h1, h2, hmass, implicitJacSubdiag]
      · simp [hij, h1, h2, hmass]

/-- Cell-wise affine offset vector of `\Phi` on `P_z`. -/
noncomputable def implicitZoneOffset {κ : ℕ} (m : SpatialMesh κ) (d : DiscreteSoilData κ)
    (θ Δt s_prev s_next : ℝ) (η_prev : Fin κ → ℝ) (z : Fin κ → PhaseZone) : Fin κ → ℝ :=
  θ • (bdryFluxVec m d s_next - fluxZoneMatrix m d z *ᵥ zoneShiftVec d z) +
    (1 - θ) • stepFluxOp m d s_prev (nodalBeta d η_prev) -
    (1 / Δt) • (massMatrix m *ᵥ η_prev)

/-- Definitional unfolding of `implicitZoneOffset`. -/
theorem implicitZoneOffset_def {κ : ℕ} (m : SpatialMesh κ) (d : DiscreteSoilData κ)
    (θ Δt s_prev s_next : ℝ) (η_prev : Fin κ → ℝ) (z : Fin κ → PhaseZone) :
    implicitZoneOffset m d θ Δt s_prev s_next η_prev z =
      θ • (bdryFluxVec m d s_next - fluxZoneMatrix m d z *ᵥ zoneShiftVec d z) +
        (1 - θ) • stepFluxOp m d s_prev (nodalBeta d η_prev) -
        (1 / Δt) • (massMatrix m *ᵥ η_prev) :=
  rfl

/-- Finite collection of `3^κ` affine pieces `(J_z, b_z)` representing `\Phi` globally on `ℝ^κ`. -/
noncomputable def implicitSystemPieces {κ : ℕ} (m : SpatialMesh κ) (d : DiscreteSoilData κ)
    (θ Δt s_prev s_next : ℝ) (η_prev : Fin κ → ℝ) :
    Finset (Matrix (Fin κ) (Fin κ) ℝ × (Fin κ → ℝ)) := by
  classical
  exact Finset.univ.image fun z : Fin κ → PhaseZone ↦
    (implicitJacobian m d θ Δt z, implicitZoneOffset m d θ Δt s_prev s_next η_prev z)

/-- Exact affine formula for `\Phi` on each polyhedron `P_z` (`lines 757–760`). -/
theorem implicitSystemMap_eq_on_phasePolyhedron {κ : ℕ} (m : SpatialMesh κ)
    (d : DiscreteSoilData κ) (θ Δt s_prev s_next : ℝ) (η_prev : Fin κ → ℝ)
    (z : Fin κ → PhaseZone) {x : Fin κ → ℝ} (hx : x ∈ phasePolyhedron d z) :
    implicitSystemMap m d θ Δt s_prev s_next η_prev x =
      implicitJacobian m d θ Δt z *ᵥ x + implicitZoneOffset m d θ Δt s_prev s_next η_prev z := by
  rw [implicitSystemMap_def, stepFluxOp_nodalBeta_eq_on_phasePolyhedron m d z s_next hx,
    implicitJacobian_eq, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec,
    Matrix.mulVec_sub, Matrix.mulVec_sub, smul_sub, smul_add, smul_sub]
  ext i
  simp only [implicitZoneOffset, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- `\Phi` is globally continuous piecewise affine subordinate to `implicitSystemPieces`
(`line 615`, `line 761`). -/
theorem isPiecewiseAffine_implicitSystemMap {κ : ℕ} (m : SpatialMesh κ)
    (d : DiscreteSoilData κ) (θ Δt s_prev s_next : ℝ) (η_prev : Fin κ → ℝ) :
    NumericalAnalysis.NonlinearEquations.IsPiecewiseAffine
      (implicitSystemMap m d θ Δt s_prev s_next η_prev)
      (implicitSystemPieces m d θ Δt s_prev s_next η_prev) := by
  classical
  refine ⟨continuous_implicitSystemMap m d θ Δt s_prev s_next η_prev, fun x ↦ ?_⟩
  let z : Fin κ → PhaseZone := fun i ↦ phaseZoneOf (d.L i.succ) (x i)
  have hx : x ∈ phasePolyhedron d z := fun _ ↦ rfl
  refine ⟨(implicitJacobian m d θ Δt z, implicitZoneOffset m d θ Δt s_prev s_next η_prev z),
    Finset.mem_image.mpr ⟨z, Finset.mem_univ z, rfl⟩,
    implicitSystemMap_eq_on_phasePolyhedron m d θ Δt s_prev s_next η_prev z hx⟩

/-- Strict positivity of every diagonal entry of `J_z` when `0 ≤ θ` and `0 < Δt` (`line 769`). -/
theorem implicitJacDiag_pos {κ : ℕ} (m : SpatialMesh κ) (d : DiscreteSoilData κ)
    {θ Δt : ℝ} (hθ : 0 ≤ θ) (hΔt : 0 < Δt) (z : Fin κ → PhaseZone) (j : Fin κ) :
    0 < implicitJacDiag m d θ Δt z j := by
  dsimp only [implicitJacDiag]
  have h1 : 0 < (1 / Δt) * massMatrix m j j :=
    mul_pos (one_div_pos.mpr hΔt) (massMatrix_diag_pos m j)
  have h2 : 0 ≤ θ * fluxZoneDiag m d z j :=
    mul_nonneg hθ (fluxZoneDiag_nonneg m d z j)
  linarith

/-- Strict column diagonal dominance of `J_z` when `0 ≤ θ` and `0 < Δt` (`line 769`). -/
theorem isStrictlyColDiagDominant_implicitJacobian {κ : ℕ} (m : SpatialMesh κ)
    (d : DiscreteSoilData κ) {θ Δt : ℝ} (hθ : 0 ≤ θ) (hΔt : 0 < Δt)
    (z : Fin κ → PhaseZone) :
    (implicitJacobian m d θ Δt z).IsStrictlyColDiagDominant := by
  rw [implicitJacobian, Matrix.isStrictlyColDiagDominant_iff_transpose, Matrix.tridiag_transpose,
    Matrix.isStrictlyRowDiagDominant_tridiag_iff]
  intro j
  have hdiag_pos : 0 < implicitJacDiag m d θ Δt z j := implicitJacDiag_pos m d hθ hΔt z j
  rw [Real.norm_eq_abs, abs_of_pos hdiag_pos]
  have hsup_bound :
      (if h : 0 < j.val then ‖implicitJacSuperdiag m d θ z ⟨j.val - 1, by omega⟩‖ else 0) ≤
        θ * elemConductanceRate m d j (z j) * nodalInvHeatCap d j (z j) := by
    by_cases hj0 : 0 < j.val
    · rw [dite_eq_left hj0]
      have hidx : (⟨j.val - 1 + 1, by omega⟩ : Fin κ) = j := Fin.ext (by dsimp; omega)
      have hnonpos : implicitJacSuperdiag m d θ z ⟨j.val - 1, by omega⟩ ≤ 0 := by
        simp only [implicitJacSuperdiag, fluxZoneSuperdiag, hidx]
        have hnonneg :
            0 ≤ θ * (elemConductanceRate m d j (z j) * nodalInvHeatCap d j (z j)) :=
          mul_nonneg hθ (mul_nonneg (elemConductanceRate_pos m d j (z j)).le
            (nodalInvHeatCap_nonneg d j (z j)))
        linarith
      rw [Real.norm_eq_abs, abs_of_nonpos hnonpos]
      simp only [implicitJacSuperdiag, fluxZoneSuperdiag, hidx]
      linarith
    · rw [dite_eq_right hj0]
      exact mul_nonneg (mul_nonneg hθ (elemConductanceRate_pos m d j (z j)).le)
        (nodalInvHeatCap_nonneg d j (z j))
  have hmass_pos : 0 < (1 / Δt) * massMatrix m j j :=
    mul_pos (one_div_pos.mpr hΔt) (massMatrix_diag_pos m j)
  dsimp only [implicitJacDiag, fluxZoneDiag]
  by_cases hjn : j.val + 1 < κ
  · rw [dite_eq_left hjn, dite_eq_left hjn]
    have hnonpos : implicitJacSubdiag m d θ z ⟨j.val, by omega⟩ ≤ 0 := by
      simp only [implicitJacSubdiag, fluxZoneSubdiag]
      have hnonneg :
          0 ≤ θ * (elemConductanceRate m d ⟨j.val + 1, by omega⟩ (z j) *
            nodalInvHeatCap d j (z j)) :=
        mul_nonneg hθ (mul_nonneg (elemConductanceRate_pos m d ⟨j.val + 1, by omega⟩ (z j)).le
          (nodalInvHeatCap_nonneg d j (z j)))
      linarith
    have hsub_eq :
        ‖implicitJacSubdiag m d θ z ⟨j.val, by omega⟩‖ =
          θ * (elemConductanceRate m d ⟨j.val + 1, hjn⟩ (z j) * nodalInvHeatCap d j (z j)) := by
      rw [Real.norm_eq_abs, abs_of_nonpos hnonpos]
      simp only [implicitJacSubdiag, fluxZoneSubdiag]
      ring
    rw [hsub_eq]
    linarith
  · rw [dite_eq_right hjn, dite_eq_right hjn]
    linarith

/-- Column off-diagonal sign-coupling of `J_z` when `0 ≤ θ` (`line 763`): in every column `j`,
the off-diagonal entries jointly vanish (if `θ = 0` or `z j = .mushy`) or are jointly strictly
negative (if `0 < θ` and `z j ≠ .mushy`). -/
theorem isColumnSignCoupledTridiag_implicitJacobian {κ : ℕ} (m : SpatialMesh κ)
    (d : DiscreteSoilData κ) {θ : ℝ} (hθ : 0 ≤ θ) (z : Fin κ → PhaseZone) :
    IsColumnSignCoupledTridiag (implicitJacSubdiag m d θ z) (implicitJacSuperdiag m d θ z) := by
  intro j
  by_cases hzero : θ = 0 ∨ z j = .mushy
  · left
    refine ⟨fun hj0 ↦ ?_, fun hjn ↦ ?_⟩
    · have hidx : (⟨j.val - 1 + 1, by omega⟩ : Fin κ) = j := Fin.ext (by dsimp; omega)
      simp only [implicitJacSuperdiag, fluxZoneSuperdiag, hidx]
      rcases hzero with rfl | hzj
      · simp
      · simp [hzj, nodalInvHeatCap]
    · simp only [implicitJacSubdiag, fluxZoneSubdiag]
      rcases hzero with rfl | hzj
      · simp
      · simp [hzj, nodalInvHeatCap]
  · right
    push Not at hzero
    have hθ_pos : 0 < θ := lt_of_le_of_ne hθ (Ne.symm hzero.1)
    have hg_pos : 0 < nodalInvHeatCap d j (z j) := nodalInvHeatCap_pos_of_ne_mushy d j hzero.2
    refine ⟨fun hj0 ↦ ?_, fun hjn ↦ ?_⟩
    · have hidx : (⟨j.val - 1 + 1, by omega⟩ : Fin κ) = j := Fin.ext (by dsimp; omega)
      simp only [implicitJacSuperdiag, fluxZoneSuperdiag, hidx]
      have hpos : 0 < θ * (elemConductanceRate m d j (z j) * nodalInvHeatCap d j (z j)) :=
        mul_pos hθ_pos (mul_pos (elemConductanceRate_pos m d j (z j)) hg_pos)
      linarith
    · simp only [implicitJacSubdiag, fluxZoneSubdiag]
      have hpos :
          0 < θ * (elemConductanceRate m d ⟨j.val + 1, by omega⟩ (z j) *
            nodalInvHeatCap d j (z j)) :=
        mul_pos hθ_pos (mul_pos (elemConductanceRate_pos m d ⟨j.val + 1, by omega⟩ (z j)) hg_pos)
      linarith

/-- Strict positivity of all leading principal minors of `J_z` (`prop:specialTriag`,
`lines 763–770`). -/
theorem leadingPrincipalMinor_implicitJacobian_pos {κ : ℕ} (m : SpatialMesh κ)
    (d : DiscreteSoilData κ) {θ Δt : ℝ} (hθ : 0 ≤ θ) (hΔt : 0 < Δt)
    (z : Fin κ → PhaseZone) (l : ℕ) (hl : l ≤ κ) :
    0 < (implicitJacobian m d θ Δt z).leadingPrincipalMinor hl :=
  leadingPrincipalMinor_pos_of_specialTridiag
    (implicitJacDiag m d θ Δt z) (implicitJacSubdiag m d θ z) (implicitJacSuperdiag m d θ z)
    (implicitJacDiag_pos m d hθ hΔt z)
    (isStrictlyColDiagDominant_implicitJacobian m d hθ hΔt z)
    (isColumnSignCoupledTridiag_implicitJacobian m d hθ z) l hl

/-- **Global homeomorphism property of `\Phi`** (`th:implUniqueSol`, lines 772–774): for `0 ≤ θ`
and `0 < Δt`, the implicit residual map `\Phi : ℝ^κ → ℝ^κ` is a global homeomorphism via the
Fujisawa–Kuh theorem. -/
noncomputable def implicitSystemHomeomorph {κ : ℕ} (m : SpatialMesh κ) (d : DiscreteSoilData κ)
    {θ Δt : ℝ} (hθ : 0 ≤ θ) (hΔt : 0 < Δt) (s_prev s_next : ℝ) (η_prev : Fin κ → ℝ) :
    (Fin κ → ℝ) ≃ₜ (Fin κ → ℝ) :=
  NumericalAnalysis.NonlinearEquations.homeomorphOfIsPiecewiseAffine
    (isPiecewiseAffine_implicitSystemMap m d θ Δt s_prev s_next η_prev)
    fun l _ hl₂ p hp q hq ↦ by
      rcases Finset.mem_image.mp hp with ⟨z₁, _, rfl⟩
      rcases Finset.mem_image.mp hq with ⟨z₂, _, rfl⟩
      exact mul_pos
        (leadingPrincipalMinor_implicitJacobian_pos m d hθ hΔt z₁ l hl₂)
        (leadingPrincipalMinor_implicitJacobian_pos m d hθ hΔt z₂ l hl₂)

/-- Evaluation of `implicitSystemHomeomorph` recovers `implicitSystemMap`. -/
@[simp]
theorem implicitSystemHomeomorph_apply {κ : ℕ} (m : SpatialMesh κ) (d : DiscreteSoilData κ)
    {θ Δt : ℝ} (hθ : 0 ≤ θ) (hΔt : 0 < Δt) (s_prev s_next : ℝ) (η_prev x : Fin κ → ℝ) :
    implicitSystemHomeomorph m d hθ hΔt s_prev s_next η_prev x =
      implicitSystemMap m d θ Δt s_prev s_next η_prev x :=
  rfl

/-- Global bijectivity of `\Phi` (`th:implUniqueSol`, lines 772–774). -/
theorem bijective_implicitSystemMap {κ : ℕ} (m : SpatialMesh κ) (d : DiscreteSoilData κ)
    {θ Δt : ℝ} (hθ : 0 ≤ θ) (hΔt : 0 < Δt) (s_prev s_next : ℝ) (η_prev : Fin κ → ℝ) :
    Function.Bijective (implicitSystemMap m d θ Δt s_prev s_next η_prev) :=
  (implicitSystemHomeomorph m d hθ hΔt s_prev s_next η_prev).bijective

/-- Unique root existence for `\Phi(x) = 0` (`th:implUniqueSol`, lines 772–774). -/
theorem existsUnique_implicitSystemMap_eq_zero {κ : ℕ} (m : SpatialMesh κ)
    (d : DiscreteSoilData κ) {θ Δt : ℝ} (hθ : 0 ≤ θ) (hΔt : 0 < Δt)
    (s_prev s_next : ℝ) (η_prev : Fin κ → ℝ) :
    ∃! x : Fin κ → ℝ, implicitSystemMap m d θ Δt s_prev s_next η_prev x = 0 :=
  (bijective_implicitSystemMap m d hθ hΔt s_prev s_next η_prev).existsUnique 0

/-- Uniqueness of the interior/right nodal enthalpies `Fin.tail η_next` and all nodal temperatures
`γ_next` for any solution of `IsFullyDiscreteStep`. -/
theorem isFullyDiscreteStep_interior_unique {κ : ℕ} (m : SpatialMesh κ)
    (d : DiscreteSoilData κ) {θ Δt s_prev s_next : ℝ}
    {η_prev γ_prev η_next₁ γ_next₁ η_next₂ γ_next₂ : Fin (κ + 1) → ℝ}
    (h1 : IsFullyDiscreteStep m d θ Δt s_prev s_next η_prev γ_prev η_next₁ γ_next₁)
    (h2 : IsFullyDiscreteStep m d θ Δt s_prev s_next η_prev γ_prev η_next₂ γ_next₂) :
    Fin.tail η_next₁ = Fin.tail η_next₂ ∧ γ_next₁ = γ_next₂ := by
  obtain ⟨hθ, _, hΔt, _, _, hγ₁, _, hroot₁⟩ :=
    (isFullyDiscreteStep_iff_implicitSystemMap m d θ Δt s_prev s_next
      η_prev γ_prev η_next₁ γ_next₁).mp h1
  obtain ⟨_, _, _, _, _, hγ₂, _, hroot₂⟩ :=
    (isFullyDiscreteStep_iff_implicitSystemMap m d θ Δt s_prev s_next
      η_prev γ_prev η_next₂ γ_next₂).mp h2
  have htail : Fin.tail η_next₁ = Fin.tail η_next₂ :=
    (bijective_implicitSystemMap m d hθ hΔt s_prev s_next (Fin.tail η_prev)).1
      (hroot₁.trans hroot₂.symm)
  exact ⟨htail, by rw [hγ₁, hγ₂, htail]⟩

private theorem boundaryEnthalpy_eq (cf cu L s : ℝ) :
    boundaryEnthalpy cf cu L s =
      if s < 0 then s * cf else if s = 0 then 0 else L + s * cu :=
  rfl

private lemma eq_boundaryEnthalpy_of_enthalpyTemp_eq {cf cu L e s : ℝ}
    (hcf : 0 < cf) (hcu : 0 < cu) (hL : 0 < L) (hs : s ≠ 0)
    (he : enthalpyTemp cf cu L e = s) :
    e = boundaryEnthalpy cf cu L s := by
  rcases le_total e 0 with he₀ | he₀
  · rw [enthalpyTemp_of_nonpos he₀] at he
    have hs_neg : s < 0 := by
      rw [← he]
      exact lt_of_le_of_ne (div_nonpos_of_nonpos_of_nonneg he₀ hcf.le) (by rwa [he])
    have he_eq : e = s * cf := by
      rw [← he, div_mul_cancel₀ e hcf.ne']
    rw [he_eq, boundaryEnthalpy_eq, ite_eq_left hs_neg]
  · rcases lt_or_ge e L with heL | heL
    · rcases eq_or_lt_of_le he₀ with rfl | he₀'
      · rw [enthalpyTemp_zero] at he
        exact absurd he.symm hs
      · rw [enthalpyTemp_of_pos_of_lt he₀' heL] at he
        exact absurd he.symm hs
    · rw [enthalpyTemp_of_ge hL heL] at he
      have hs_pos : 0 < s := by
        rw [← he]
        exact lt_of_le_of_ne (div_nonneg (sub_nonneg.mpr heL) hcu.le)
          (fun h ↦ hs (he.symm.trans h.symm))
      have he_eq : e = L + s * cu := by
        rw [← he, div_mul_cancel₀ (e - L) hcu.ne', add_sub_cancel]
      rw [he_eq, boundaryEnthalpy_eq, ite_eq_right (not_lt.mpr hs_pos.le),
        ite_eq_right hs_pos.ne']

/-- **Unique solvability of the fully discrete implicit step** (`th:implUniqueSol`,
lines 772–774): for `θ ∈ [0, 1]`, `Δt > 0`, and non-zero boundary temperature forcing `s_next ≠ 0`,
there exists a unique pair `(η_next, γ_next)` solving `IsFullyDiscreteStep`. -/
theorem existsUnique_isFullyDiscreteStep {κ : ℕ} (m : SpatialMesh κ)
    (d : DiscreteSoilData κ) {θ Δt s_prev s_next : ℝ}
    (hθ₀ : 0 ≤ θ) (hθ₁ : θ ≤ 1) (hΔt : 0 < Δt) (hs_next : s_next ≠ 0)
    (η_prev γ_prev : Fin (κ + 1) → ℝ)
    (hprev0 : p1Expand m γ_prev 0 = s_prev)
    (hprev_eq : p1Expand m γ_prev =
      interpVh m (fun x ↦ discreteEnthalpyTemp m d (p1Expand m η_prev x) x)) :
    ∃! p : (Fin (κ + 1) → ℝ) × (Fin (κ + 1) → ℝ),
      IsFullyDiscreteStep m d θ Δt s_prev s_next η_prev γ_prev p.1 p.2 := by
  obtain ⟨hγ_prev, hb_prev⟩ :=
    (p1Expand_eq_interpVh_discreteEnthalpyTemp_iff m d s_prev γ_prev η_prev
      (Fin.tail η_prev) rfl).mp ⟨hprev0, hprev_eq⟩
  let hPhi := implicitSystemHomeomorph m d hθ₀ hΔt s_prev s_next (Fin.tail η_prev)
  let x_next : Fin κ → ℝ := hPhi.symm 0
  let η_next : Fin (κ + 1) → ℝ :=
    Fin.cons (boundaryEnthalpy (d.c_f 0) (d.c_u 0) (d.L 0) s_next) x_next
  let γ_next : Fin (κ + 1) → ℝ := Fin.cons s_next (nodalBeta d x_next)
  have hroot : implicitSystemMap m d θ Δt s_prev s_next (Fin.tail η_prev) x_next = 0 :=
    hPhi.apply_symm_apply 0
  refine ⟨(η_next, γ_next), ?_, ?_⟩
  · dsimp only
    rw [isFullyDiscreteStep_iff_implicitSystemMap]
    refine ⟨hθ₀, hθ₁, hΔt, hγ_prev, hb_prev, ?_, ?_, ?_⟩
    · simp [γ_next, η_next]
    · simp [η_next, enthalpyTemp_boundaryEnthalpy (d.hc_f 0) (d.hc_u 0) (d.hL 0)]
    · simpa [η_next] using hroot
  · rintro ⟨η', γ'⟩ hstep'
    dsimp only at hstep'
    obtain ⟨_, _, _, _, _, hγ', hb', hroot'⟩ :=
      (isFullyDiscreteStep_iff_implicitSystemMap m d θ Δt s_prev s_next
        η_prev γ_prev η' γ').mp hstep'
    have htail : Fin.tail η' = x_next :=
      hPhi.injective (hroot'.trans hroot.symm)
    have hhead : η' 0 = boundaryEnthalpy (d.c_f 0) (d.c_u 0) (d.L 0) s_next :=
      eq_boundaryEnthalpy_of_enthalpyTemp_eq (d.hc_f 0) (d.hc_u 0) (d.hL 0) hs_next hb'
    ext1
    · ext j
      refine Fin.cases ?_ ?_ j
      · simp [η_next, hhead]
      · intro i
        have hi : η' i.succ = x_next i := congr_fun htail i
        simp [η_next, hi]
    · rw [hγ', htail]

/-! ### 6. Non-Vacuity Witness -/

/-- Crank–Nicolson (`θ = 1 / 2`, `Δt = 1`) non-vacuity witness on `sampleSpatialMesh` and
`sampleDiscreteSoilData` under phase-change boundary forcing (`s_prev = 2`, `s_next = -3`) from an
initial three-phase profile (`u_prev = [2, 0, -1]`). -/
theorem samplePermafrost_implicitStep_existsUnique :
    ∃! p : (Fin 3 → ℝ) × (Fin 3 → ℝ),
      IsFullyDiscreteStep sampleSpatialMesh sampleDiscreteSoilData (1 / 2) 1 2 (-3)
        ![155800000, 60000000, -1600000] ![2, 0, -1] p.1 p.2 := by
  let η_prev : Fin 3 → ℝ := ![155800000, 60000000, -1600000]
  let γ_prev : Fin 3 → ℝ := ![2, 0, -1]
  have hcf : ∀ j : Fin 3, sampleDiscreteSoilData.c_f j = ![1900000, 1750000, 1600000] j :=
    fun _ ↦ rfl
  have hcu : ∀ j : Fin 3, sampleDiscreteSoilData.c_u j = ![2900000, 2650000, 2400000] j :=
    fun _ ↦ rfl
  have hL : ∀ j : Fin 3, sampleDiscreteSoilData.L j = ![150000000, 120000000, 90000000] j :=
    fun _ ↦ rfl
  have hconst : p1Expand sampleSpatialMesh γ_prev =
      interpVh sampleSpatialMesh
        (fun x ↦ discreteEnthalpyTemp sampleSpatialMesh sampleDiscreteSoilData
          (p1Expand sampleSpatialMesh η_prev x) x) := by
    refine p1Expand_eq_of_node_eq sampleSpatialMesh fun j ↦ ?_
    simp only [discreteEnthalpyTemp_node, p1Expand_node, hcf, hcu, hL]
    fin_cases j
    · dsimp only [η_prev, γ_prev]
      rw [enthalpyTemp_of_ge (by norm_num) (by norm_num)]
      norm_num
    · dsimp only [η_prev, γ_prev]
      rw [enthalpyTemp_of_pos_of_lt (by norm_num) (by norm_num)]
      norm_num
    · dsimp only [η_prev, γ_prev]
      rw [enthalpyTemp_of_nonpos (by norm_num)]
      norm_num
  exact existsUnique_isFullyDiscreteStep sampleSpatialMesh sampleDiscreteSoilData
    (by norm_num) (by norm_num) zero_lt_one (by norm_num) η_prev γ_prev
    (by rw [← sampleSpatialMesh.hx0, p1Expand_node]; rfl) hconst

end Papers.arxiv_2504_02475
