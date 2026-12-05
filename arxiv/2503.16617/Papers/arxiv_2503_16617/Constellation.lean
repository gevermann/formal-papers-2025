module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Malav Patel, Kento Tomita, and Koki Ho,
"Concurrent Optimization of Satellite Phasing and Tasking for Cislunar Space Situational
Awareness", arXiv:2503.16617 (v1), https://arxiv.org/abs/2503.16617. Original paper copyright (c)
2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import PaperLib.Dynamics.Hamiltonian.RestrictedThreeBody.Basic
public import PaperLib.Optimization.IntegerProgramming.BlockFixing
public import Mathlib.Topology.Instances.Matrix
public import Papers.arxiv_2503_16617.InformationTasking

import Mathlib.Algebra.Order.Star.Real

/-!
# CR3BP Satellite Constellation Observation Geometry and Inverse-Cube Jacobians

Formalization of the unit phase hypercube, inverse-cube range-dependent observation Jacobians and
their close-approach Fisher-trace blow-up, the canonical Circular Restricted Three-Body Problem
(CR3BP) multi-observer multi-target constellation carrier, and two concrete collision-free CR3BP
constellations from Sections 2.1, 3.1–3.3, and 4.3–4.4 of Malav Patel, Kento Tomita, and Koki Ho,
*Concurrent Optimization of Satellite Phasing and Tasking for Cislunar Space Situational Awareness*
(`arXiv:2503.16617v1`).

## Main declarations

- **Unit phase hypercube**:
  `Optimization.unitPhaseCube`, `Optimization.mem_unitPhaseCube_iff`,
  `Optimization.unitPhaseCube_eq_pi`, `Optimization.zero_mem_unitPhaseCube`,
  `Optimization.nonempty_unitPhaseCube`, and `Optimization.isCompact_unitPhaseCube`.
- **Inverse-cube observation Jacobian and close-approach blow-up**:
  `Optimization.invCubeObsJacobian`, `Optimization.invCubeObsJacobian_entry`,
  `Optimization.invCubeObsJacobian_ne_zero`, `Optimization.continuousOn_invCubeObsJacobian`,
  `Optimization.propagatedInfoMatrix_invCubeObsJacobian`,
  `Optimization.trace_propagatedInfoMatrix_invCubeObsJacobian`,
  `Optimization.trace_propagatedInfoMatrix_invCubeObsJacobian_one_eq`, and
  `Optimization.tendsto_trace_invCubeObsJacobian_atTop`.
- **Canonical CR3BP constellation**:
  `Optimization.CR3BPConstellation`, `Optimization.CR3BPConstellation.singleObsPos`,
  `Optimization.CR3BPConstellation.obsPos`, `Optimization.CR3BPConstellation.obsGridPos`,
  `Optimization.CR3BPConstellation.targetGridPos`, `Optimization.CR3BPConstellation.infoMatrix`,
  `Optimization.CR3BPConstellation.singleInfoCoeff`, `Optimization.CR3BPConstellation.infoTensor`,
  `Optimization.CR3BPConstellation.infoTensor_eq_singleInfoCoeff`,
  `Optimization.CR3BPConstellation.IsCR3BPConstellation`,
  `Optimization.CR3BPConstellation.IsOrbitDisjoint`,
  `Optimization.CR3BPConstellation.IsCR3BPConstellation.obsPos_isCR3BPSolutionOn`,
  `Optimization.CR3BPConstellation.IsCR3BPConstellation.obsPos_periodic`,
  `Optimization.CR3BPConstellation.IsCR3BPConstellation.singleInfoCoeff_periodic`,
  `Optimization.CR3BPConstellation.IsCR3BPConstellation.singleInfoCoeff_nonneg`,
  `Optimization.CR3BPConstellation.IsCR3BPConstellation.infoTensor_nonneg`, and
  `Optimization.CR3BPConstellation.IsCR3BPConstellation.continuousOn_singleInfoCoeff`.
- **Concrete multi-observer / multi-target CR3BP constellations**:
  `Optimization.earthMoonLagrangeConstellation`,
  `Optimization.isCR3BPConstellation_earthMoonLagrangeConstellation`,
  `Optimization.isOrbitDisjoint_earthMoonLagrangeConstellation`,
  `Optimization.earthMoonLagrangeConstellation_infoTensor_pos`,
  `Optimization.earthMoonLagrangeConstellation_obsOrbit_zero_ne_one`,
  `Optimization.earthMoonLagrangeConstellation_targetOrbit_zero_ne_one`,
  `Optimization.circularLagrangeConstellation`,
  `Optimization.isCR3BPConstellation_circularLagrangeConstellation`,
  `Optimization.isOrbitDisjoint_circularLagrangeConstellation`, and
  `Optimization.circularLagrangeConstellation_infoTensor_pos`.

## Source correspondence

Corresponds to `AAStemplatev2_0_6.tex` (`arXiv:2503.16617v1`):
- **Section 2.1, Circular Restricted 3 Body Problem (lines 67–92)**:
  observer and target trajectories governed by `Dynamics.IsCR3BPSolutionOn` on
  `EuclideanSpace ℝ (Fin 3)` (`CR3BPConstellation`, `CR3BPConstellation.IsCR3BPConstellation`,
  `CR3BPConstellation.IsCR3BPConstellation.obsPos_isCR3BPSolutionOn`).
- **Sections 3.1–3.3, Concurrent Tasking and Phasing (`\label{eq:1}`–`\label{eq:4}`,
  lines 99–153)**:
  unit phase box `[0, 1]^M` (`unitPhaseCube`, `isCompact_unitPhaseCube`), phase-dependent
  propagated Fisher information matrices and trace tensor (`CR3BPConstellation.infoMatrix`,
  `CR3BPConstellation.singleInfoCoeff`, `CR3BPConstellation.infoTensor`,
  `CR3BPConstellation.infoTensor_eq_singleInfoCoeff`), trace nonnegativity
  (`CR3BPConstellation.IsCR3BPConstellation.infoTensor_nonneg`), and phase continuity on
  disjoint orbits (`CR3BPConstellation.IsCR3BPConstellation.continuousOn_singleInfoCoeff`).
- **Sections 4.3–4.4, Non-Intersecting Orbits and Close-Approach Coefficient Explosion
  (lines 250 & 327)**:
  inverse-cube observation Jacobian $H \propto \|r_T - r_O\|^{-3}$ (`invCubeObsJacobian`),
  inverse-sixth-power scaling of the propagated Fisher matrix and trace
  (`propagatedInfoMatrix_invCubeObsJacobian`, `trace_propagatedInfoMatrix_invCubeObsJacobian`),
  and divergence of the LP information coefficient to $+\infty$ as $r_O \to r_T$
  (`tendsto_trace_invCubeObsJacobian_atTop`), together with collision-free CR3BP constellations
  (`CR3BPConstellation.IsOrbitDisjoint`, `earthMoonLagrangeConstellation`,
  `circularLagrangeConstellation`).

## Formalization Notes

One minor formalization note on Section 3.2 (`AAStemplatev2_0_6.tex`, lines 128, 137, and 145,
`arXiv:2503.16617v1`):
- Display programs `\label{eq:3}` (line 128) and `\label{eq:4}` (line 145) impose the closed box
  constraint $0 \le \boldsymbol{x} \le 1$ (matching `[0, 1]` on line 222), whereas the prose on
  line 137 writes $\boldsymbol{x}[i] \in [0, 1)$ because phase $1$ repeats phase $0$ along a
  periodic observer orbit. Here `unitPhaseCube M` formalizes the compact box $[0, 1]^M$ from
  `\label{eq:3}`–`\label{eq:4}` (`isCompact_unitPhaseCube`), while
  `CR3BPConstellation.IsCR3BPConstellation.singleInfoCoeff_periodic` records $1$-periodicity in
  each phase coordinate.
-/

@[expose] public section

open scoped Matrix Topology

namespace Papers.arxiv_2503_16617

open Optimization PaperLib

/-! ### Unit phase hypercube -/

section UnitPhaseCube

/-- The compact unit phase hypercube `[0, 1]^M` of normalized initial observer phases
`x : Fin M → ℝ` satisfying `0 ≤ x i ≤ 1` for every `i : Fin M`. -/
def unitPhaseCube (M : ℕ) : Set (Fin M → ℝ) :=
  {x | IsUnitIntervalVec x}

lemma unitPhaseCube_def (M : ℕ) :
    unitPhaseCube M = {x | IsUnitIntervalVec x} := rfl

@[simp, grind =]
lemma mem_unitPhaseCube_iff {M : ℕ} {x : Fin M → ℝ} :
    x ∈ unitPhaseCube M ↔ IsUnitIntervalVec x := Iff.rfl

/-- Representation of `unitPhaseCube M` as the Cartesian product `Set.univ.pi (fun _ ↦ [0, 1])`. -/
theorem unitPhaseCube_eq_pi (M : ℕ) :
    unitPhaseCube M = Set.pi Set.univ (fun _ ↦ Set.Icc (0 : ℝ) 1) := by
  ext x
  simp only [mem_unitPhaseCube_iff, isUnitIntervalVec_iff, Set.mem_pi, Set.mem_univ,
    Set.mem_Icc, forall_true_left]

/-- The zero phase vector belongs to `unitPhaseCube M`. -/
theorem zero_mem_unitPhaseCube (M : ℕ) :
    (0 : Fin M → ℝ) ∈ unitPhaseCube M :=
  isBinaryVec_zero.isUnitIntervalVec

/-- The unit phase hypercube `unitPhaseCube M` is nonempty for every `M : ℕ`. -/
theorem nonempty_unitPhaseCube (M : ℕ) :
    (unitPhaseCube M).Nonempty :=
  ⟨0, zero_mem_unitPhaseCube M⟩

/-- The unit phase hypercube `unitPhaseCube M` is compact in `Fin M → ℝ`. -/
theorem isCompact_unitPhaseCube (M : ℕ) :
    IsCompact (unitPhaseCube M) := by
  rw [unitPhaseCube_eq_pi]
  exact isCompact_univ_pi fun _ ↦ isCompact_Icc

end UnitPhaseCube

/-! ### Inverse-cube observation Jacobian and close-approach explosion -/

section InvCubeObsJacobian

/-- Range-scaled inverse-cube observation Jacobian `(‖rT - rO‖ ^ 3)⁻¹ • S` for sensitivity matrix
`S : Matrix m d ℝ`, observer position `rO`, and target position `rT` in Euclidean `3`-space. -/
noncomputable def invCubeObsJacobian {m d : Type*} (S : Matrix m d ℝ)
    (rO rT : EuclideanSpace ℝ (Fin 3)) : Matrix m d ℝ :=
  (‖rT - rO‖ ^ 3)⁻¹ • S

lemma invCubeObsJacobian_def {m d : Type*} (S : Matrix m d ℝ)
    (rO rT : EuclideanSpace ℝ (Fin 3)) :
    invCubeObsJacobian S rO rT = (‖rT - rO‖ ^ 3)⁻¹ • S := rfl

@[simp, grind =]
lemma invCubeObsJacobian_apply {m d : Type*} (S : Matrix m d ℝ)
    (rO rT : EuclideanSpace ℝ (Fin 3)) :
    invCubeObsJacobian S rO rT = (‖rT - rO‖ ^ 3)⁻¹ • S := rfl

/-- Entrywise formula `invCubeObsJacobian S rO rT a b = S a b / ‖rT - rO‖ ^ 3`. -/
theorem invCubeObsJacobian_entry {m d : Type*} (S : Matrix m d ℝ)
    (rO rT : EuclideanSpace ℝ (Fin 3)) (a : m) (b : d) :
    invCubeObsJacobian S rO rT a b = S a b / ‖rT - rO‖ ^ 3 := by
  rw [invCubeObsJacobian_apply, Matrix.smul_apply, smul_eq_mul, inv_mul_eq_div]

/-- For distinct observer and target positions `rO ≠ rT` and nonzero `S`, the inverse-cube
observation Jacobian `invCubeObsJacobian S rO rT` is nonzero. -/
theorem invCubeObsJacobian_ne_zero {m d : Type*} {S : Matrix m d ℝ}
    {rO rT : EuclideanSpace ℝ (Fin 3)} (hne : rO ≠ rT) (hS : S ≠ 0) :
    invCubeObsJacobian S rO rT ≠ 0 := by
  rw [invCubeObsJacobian_apply]
  have hnorm : ‖rT - rO‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hne.symm)
  exact smul_ne_zero (inv_ne_zero (pow_ne_zero 3 hnorm)) hS

/-- Joint continuity of `(rO, rT) ↦ invCubeObsJacobian S rO rT` away from the collision diagonal
`{p | p.1 ≠ p.2}`. -/
theorem continuousOn_invCubeObsJacobian {m d : Type*} (S : Matrix m d ℝ) :
    ContinuousOn
      (fun p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦
        invCubeObsJacobian S p.1 p.2)
      {p | p.1 ≠ p.2} := by
  have hpow : Continuous (fun p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦
      ‖p.2 - p.1‖ ^ 3) :=
    ((continuous_snd.sub continuous_fst).norm).pow 3
  have hinv : ContinuousOn (fun p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦
      (‖p.2 - p.1‖ ^ 3)⁻¹) {p | p.1 ≠ p.2} :=
    hpow.continuousOn.inv₀ fun p hp ↦
      pow_ne_zero 3 (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hp.symm))
  exact hinv.smul continuousOn_const

section PropagatedScaling

variable {d m : Type*} [Fintype d] [Fintype m] [DecidableEq m]

/-- Inverse-sixth-power scaling of `propagatedInfoMatrix` under `invCubeObsJacobian`. -/
theorem propagatedInfoMatrix_invCubeObsJacobian
    (Φ : Matrix d d ℝ) (S : Matrix m d ℝ) (R : Matrix m m ℝ)
    (rO rT : EuclideanSpace ℝ (Fin 3)) :
    propagatedInfoMatrix Φ (invCubeObsJacobian S rO rT) R =
      (‖rT - rO‖ ^ 6)⁻¹ • propagatedInfoMatrix Φ S R := by
  rw [invCubeObsJacobian_apply, propagatedInfoMatrix_eq, propagatedInfoMatrix_eq,
    Matrix.transpose_smul]
  simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  rw [← mul_inv, ← pow_add]

/-- Inverse-sixth-power scaling of the propagated Fisher information trace under
`invCubeObsJacobian`. -/
theorem trace_propagatedInfoMatrix_invCubeObsJacobian
    (Φ : Matrix d d ℝ) (S : Matrix m d ℝ) (R : Matrix m m ℝ)
    (rO rT : EuclideanSpace ℝ (Fin 3)) :
    (propagatedInfoMatrix Φ (invCubeObsJacobian S rO rT) R).trace =
      (propagatedInfoMatrix Φ S R).trace / ‖rT - rO‖ ^ 6 := by
  rw [propagatedInfoMatrix_invCubeObsJacobian, Matrix.trace_smul, smul_eq_mul, inv_mul_eq_div]

/-- Close-approach divergence: whenever `R` is positive definite and `S * Φ ≠ 0`, the propagated
Fisher information trace for `invCubeObsJacobian S rO rT` diverges to `+∞` as `rO` approaches `rT`
through `{rT}ᶜ`. -/
theorem tendsto_trace_invCubeObsJacobian_atTop
    {Φ : Matrix d d ℝ} {S : Matrix m d ℝ} {R : Matrix m m ℝ}
    (hR : R.PosDef) (hSΦ : S * Φ ≠ 0) (rT : EuclideanSpace ℝ (Fin 3)) :
    Filter.Tendsto
      (fun rO ↦ (propagatedInfoMatrix Φ (invCubeObsJacobian S rO rT) R).trace)
      (nhdsWithin rT {rT}ᶜ) Filter.atTop := by
  have hc : 0 < (propagatedInfoMatrix Φ S R).trace :=
    trace_propagatedInfoMatrix_pos hR hSΦ
  have hpow_cont : Continuous (fun rO : EuclideanSpace ℝ (Fin 3) ↦ ‖rT - rO‖ ^ 6) :=
    ((continuous_const.sub continuous_id).norm).pow 6
  have hpow_zero : Filter.Tendsto (fun rO : EuclideanSpace ℝ (Fin 3) ↦ ‖rT - rO‖ ^ 6)
      (𝓝 rT) (𝓝 0) := by
    simpa using hpow_cont.tendsto rT
  have hpow_gt : Filter.Tendsto (fun rO : EuclideanSpace ℝ (Fin 3) ↦ ‖rT - rO‖ ^ 6)
      (nhdsWithin rT {rT}ᶜ) (𝓝[>] (0 : ℝ)) :=
    tendsto_nhdsWithin_iff.mpr
      ⟨hpow_zero.mono_left nhdsWithin_le_nhds,
        eventually_nhdsWithin_of_forall fun rO hrO ↦
          pow_pos (norm_pos_iff.mpr (sub_ne_zero.mpr (Set.mem_compl_singleton_iff.mp hrO).symm)) 6⟩
  have hdiv : Filter.Tendsto
      (fun rO : EuclideanSpace ℝ (Fin 3) ↦
        (propagatedInfoMatrix Φ S R).trace * (‖rT - rO‖ ^ 6)⁻¹)
      (nhdsWithin rT {rT}ᶜ) Filter.atTop :=
    Filter.Tendsto.const_mul_atTop hc hpow_gt.inv_tendsto_nhdsGT_zero
  refine hdiv.congr fun rO ↦ ?_
  rw [trace_propagatedInfoMatrix_invCubeObsJacobian, div_eq_mul_inv]

end PropagatedScaling

/-- Closed-form Fisher trace `3 / ‖rT - rO‖ ^ 6` for `3 × 3` identity state transition, unit
sensitivity matrix, and unit measurement noise covariance. -/
theorem trace_propagatedInfoMatrix_invCubeObsJacobian_one_eq
    (rO rT : EuclideanSpace ℝ (Fin 3)) :
    (propagatedInfoMatrix (1 : Matrix (Fin 3) (Fin 3) ℝ)
      (invCubeObsJacobian (1 : Matrix (Fin 3) (Fin 3) ℝ) rO rT) 1).trace =
      3 / ‖rT - rO‖ ^ 6 := by
  rw [trace_propagatedInfoMatrix_invCubeObsJacobian]
  have htr : (propagatedInfoMatrix (1 : Matrix (Fin 3) (Fin 3) ℝ)
      (1 : Matrix (Fin 3) (Fin 3) ℝ) 1).trace = 3 := by
    rw [propagatedInfoMatrix_eq]
    simp [Matrix.trace_one]
  rw [htr]

end InvCubeObsJacobian

/-! ### Canonical CR3BP satellite constellation -/

/-- A satellite constellation of `M` observers monitoring `N` targets across `L` discrete
observation epochs in the spatial Circular Restricted Three-Body Problem, with target state
dimension `d` and measurement dimension `m`. -/
@[ext]
structure CR3BPConstellation (M N L : ℕ) (d m : Type*) where
  /-- Dimensionless CR3BP mass ratio parameter `μ`. -/
  mu : ℝ
  /-- Synodic orbital period `T_i` of each observer `i : Fin M`. -/
  obsPeriod : Fin M → ℝ
  /-- Reference synodic trajectory `t ↦ r_i(t)` of each observer `i : Fin M` at zero initial
  phase. -/
  obsOrbit : Fin M → ℝ → EuclideanSpace ℝ (Fin 3)
  /-- Synodic trajectory `t ↦ r_j(t)` of each target `j : Fin N`. -/
  targetOrbit : Fin N → ℝ → EuclideanSpace ℝ (Fin 3)
  /-- Discrete observation epochs `t_0, …, t_{L - 1}`. -/
  timeGrid : Fin L → ℝ
  /-- Target state transition matrix `Φ_j(t_k, t_L)` propagating state perturbations of target `j`
  from epoch `k` to the terminal horizon. -/
  stateTrans : Fin N → Fin L → Matrix d d ℝ
  /-- Observation Jacobian `H_{ijk}(r_O, r_T)` mapping state perturbations of target `j` at epoch
  `k` to measurements collected by observer `i` at positions `(r_O, r_T)`. -/
  obsJacobian :
    Fin M → Fin N → Fin L → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → Matrix m d ℝ
  /-- Measurement noise covariance matrix `R_{ij}` for observer `i` observing target `j`. -/
  noiseCov : Fin M → Fin N → Matrix m m ℝ

namespace CR3BPConstellation

section Kinematics

variable {M N L : ℕ} {d m : Type*}

/-- Synodic position `γ_i(t + α T_i)` of observer `i` at normalized initial phase `α : ℝ` and time
`t : ℝ`. -/
noncomputable def singleObsPos (C : CR3BPConstellation M N L d m) (i : Fin M) (α t : ℝ) :
    EuclideanSpace ℝ (Fin 3) :=
  Dynamics.cr3bpPhaseShift (C.obsPeriod i) (C.obsOrbit i) α t

lemma singleObsPos_def (C : CR3BPConstellation M N L d m) (i : Fin M) (α t : ℝ) :
    C.singleObsPos i α t = Dynamics.cr3bpPhaseShift (C.obsPeriod i) (C.obsOrbit i) α t := rfl

@[simp, grind =]
lemma singleObsPos_apply (C : CR3BPConstellation M N L d m) (i : Fin M) (α t : ℝ) :
    C.singleObsPos i α t = Dynamics.cr3bpPhaseShift (C.obsPeriod i) (C.obsOrbit i) α t := rfl

/-- Synodic position of observer `i` at time `t` under constellation phase vector
`x : Fin M → ℝ`. -/
noncomputable def obsPos (C : CR3BPConstellation M N L d m) (x : Fin M → ℝ) (i : Fin M) (t : ℝ) :
    EuclideanSpace ℝ (Fin 3) :=
  C.singleObsPos i (x i) t

lemma obsPos_def (C : CR3BPConstellation M N L d m) (x : Fin M → ℝ) (i : Fin M) (t : ℝ) :
    C.obsPos x i t = C.singleObsPos i (x i) t := rfl

@[simp, grind =]
lemma obsPos_apply (C : CR3BPConstellation M N L d m) (x : Fin M → ℝ) (i : Fin M) (t : ℝ) :
    C.obsPos x i t = C.singleObsPos i (x i) t := rfl

/-- Synodic position of observer `i` at discrete epoch `k` under constellation phase vector `x`. -/
noncomputable def obsGridPos (C : CR3BPConstellation M N L d m) (x : Fin M → ℝ)
    (i : Fin M) (k : Fin L) : EuclideanSpace ℝ (Fin 3) :=
  C.obsPos x i (C.timeGrid k)

lemma obsGridPos_def (C : CR3BPConstellation M N L d m) (x : Fin M → ℝ)
    (i : Fin M) (k : Fin L) :
    C.obsGridPos x i k = C.obsPos x i (C.timeGrid k) := rfl

@[simp, grind =]
lemma obsGridPos_apply (C : CR3BPConstellation M N L d m) (x : Fin M → ℝ)
    (i : Fin M) (k : Fin L) :
    C.obsGridPos x i k = C.obsPos x i (C.timeGrid k) := rfl

/-- Synodic position of target `j` at discrete epoch `k`. -/
def targetGridPos (C : CR3BPConstellation M N L d m) (j : Fin N) (k : Fin L) :
    EuclideanSpace ℝ (Fin 3) :=
  C.targetOrbit j (C.timeGrid k)

lemma targetGridPos_def (C : CR3BPConstellation M N L d m) (j : Fin N) (k : Fin L) :
    C.targetGridPos j k = C.targetOrbit j (C.timeGrid k) := rfl

@[simp, grind =]
lemma targetGridPos_apply (C : CR3BPConstellation M N L d m) (j : Fin N) (k : Fin L) :
    C.targetGridPos j k = C.targetOrbit j (C.timeGrid k) := rfl

end Kinematics

section Information

variable {M N L : ℕ} {d m : Type*} [Fintype d] [Fintype m] [DecidableEq m]

/-- Propagated Fisher information matrix `I_{ij}(t_L, t_k, x)` for observer `i`, target `j`, and
epoch `k` at constellation phase vector `x`. -/
noncomputable def infoMatrix (C : CR3BPConstellation M N L d m) (x : Fin M → ℝ)
    (i : Fin M) (j : Fin N) (k : Fin L) : Matrix d d ℝ :=
  propagatedInfoMatrix (C.stateTrans j k)
    (C.obsJacobian i j k (C.obsGridPos x i k) (C.targetGridPos j k))
    (C.noiseCov i j)

lemma infoMatrix_def (C : CR3BPConstellation M N L d m) (x : Fin M → ℝ)
    (i : Fin M) (j : Fin N) (k : Fin L) :
    C.infoMatrix x i j k =
      propagatedInfoMatrix (C.stateTrans j k)
        (C.obsJacobian i j k (C.obsGridPos x i k) (C.targetGridPos j k))
        (C.noiseCov i j) := rfl

@[simp, grind =]
lemma infoMatrix_apply (C : CR3BPConstellation M N L d m) (x : Fin M → ℝ)
    (i : Fin M) (j : Fin N) (k : Fin L) :
    C.infoMatrix x i j k =
      propagatedInfoMatrix (C.stateTrans j k)
        (C.obsJacobian i j k (C.obsGridPos x i k) (C.targetGridPos j k))
        (C.noiseCov i j) := rfl

/-- Scalar propagated Fisher information trace coefficient for a single observer `i` at scalar
initial phase `α : ℝ`, target `j`, and epoch `k`. -/
noncomputable def singleInfoCoeff (C : CR3BPConstellation M N L d m)
    (i : Fin M) (α : ℝ) (j : Fin N) (k : Fin L) : ℝ :=
  (propagatedInfoMatrix (C.stateTrans j k)
    (C.obsJacobian i j k (C.singleObsPos i α (C.timeGrid k)) (C.targetGridPos j k))
    (C.noiseCov i j)).trace

lemma singleInfoCoeff_def (C : CR3BPConstellation M N L d m)
    (i : Fin M) (α : ℝ) (j : Fin N) (k : Fin L) :
    C.singleInfoCoeff i α j k =
      (propagatedInfoMatrix (C.stateTrans j k)
        (C.obsJacobian i j k (C.singleObsPos i α (C.timeGrid k)) (C.targetGridPos j k))
        (C.noiseCov i j)).trace := rfl

@[simp, grind =]
lemma singleInfoCoeff_apply (C : CR3BPConstellation M N L d m)
    (i : Fin M) (α : ℝ) (j : Fin N) (k : Fin L) :
    C.singleInfoCoeff i α j k =
      (propagatedInfoMatrix (C.stateTrans j k)
        (C.obsJacobian i j k (C.singleObsPos i α (C.timeGrid k)) (C.targetGridPos j k))
        (C.noiseCov i j)).trace := rfl

/-- Three-dimensional propagated Fisher information trace tensor
`A(x)[i, j, k] = tr(I_{ij}(t_L, t_k, x))` associated with constellation phase vector `x`. -/
noncomputable def infoTensor (C : CR3BPConstellation M N L d m) (x : Fin M → ℝ)
    (i : Fin M) (j : Fin N) (k : Fin L) : ℝ :=
  (C.infoMatrix x i j k).trace

lemma infoTensor_def (C : CR3BPConstellation M N L d m) (x : Fin M → ℝ)
    (i : Fin M) (j : Fin N) (k : Fin L) :
    C.infoTensor x i j k = (C.infoMatrix x i j k).trace := rfl

lemma infoTensor_apply (C : CR3BPConstellation M N L d m) (x : Fin M → ℝ)
    (i : Fin M) (j : Fin N) (k : Fin L) :
    C.infoTensor x i j k = (C.infoMatrix x i j k).trace := rfl

/-- Observer-wise phase decoupling: entry `(i, j, k)` of `C.infoTensor x` depends on the phase
vector `x` solely through the `i`-th coordinate `x i`. -/
@[simp, grind =]
theorem infoTensor_eq_singleInfoCoeff (C : CR3BPConstellation M N L d m) (x : Fin M → ℝ)
    (i : Fin M) (j : Fin N) (k : Fin L) :
    C.infoTensor x i j k = C.singleInfoCoeff i (x i) j k := rfl

end Information

section DynamicsAndDisjointness

variable {M N L : ℕ} {d m : Type*}

/-- Dynamical well-posedness of a `CR3BPConstellation`: `μ ∈ [0, 1]`, each observer reference
trajectory is a continuous periodic global CR3BP solution of strictly positive period, each target
trajectory is a continuous global CR3BP solution, the observation epochs are strictly increasing,
and every measurement noise covariance matrix is positive definite. -/
def IsCR3BPConstellation (C : CR3BPConstellation M N L d m) : Prop :=
  (0 ≤ C.mu ∧ C.mu ≤ 1) ∧
    (∀ i, 0 < C.obsPeriod i ∧ Dynamics.IsCR3BPSolutionOn C.mu (C.obsOrbit i) Set.univ ∧
      Function.Periodic (C.obsOrbit i) (C.obsPeriod i) ∧ Continuous (C.obsOrbit i)) ∧
    (∀ j, Dynamics.IsCR3BPSolutionOn C.mu (C.targetOrbit j) Set.univ ∧
      Continuous (C.targetOrbit j)) ∧
    StrictMono C.timeGrid ∧
    ∀ i j, (C.noiseCov i j).PosDef

lemma isCR3BPConstellation_def (C : CR3BPConstellation M N L d m) :
    C.IsCR3BPConstellation =
      ((0 ≤ C.mu ∧ C.mu ≤ 1) ∧
        (∀ i, 0 < C.obsPeriod i ∧ Dynamics.IsCR3BPSolutionOn C.mu (C.obsOrbit i) Set.univ ∧
          Function.Periodic (C.obsOrbit i) (C.obsPeriod i) ∧ Continuous (C.obsOrbit i)) ∧
        (∀ j, Dynamics.IsCR3BPSolutionOn C.mu (C.targetOrbit j) Set.univ ∧
          Continuous (C.targetOrbit j)) ∧
        StrictMono C.timeGrid ∧
        ∀ i j, (C.noiseCov i j).PosDef) := rfl

@[simp, grind =]
lemma isCR3BPConstellation_iff {C : CR3BPConstellation M N L d m} :
    C.IsCR3BPConstellation ↔
      (0 ≤ C.mu ∧ C.mu ≤ 1) ∧
        (∀ i, 0 < C.obsPeriod i ∧ Dynamics.IsCR3BPSolutionOn C.mu (C.obsOrbit i) Set.univ ∧
          Function.Periodic (C.obsOrbit i) (C.obsPeriod i) ∧ Continuous (C.obsOrbit i)) ∧
        (∀ j, Dynamics.IsCR3BPSolutionOn C.mu (C.targetOrbit j) Set.univ ∧
          Continuous (C.targetOrbit j)) ∧
        StrictMono C.timeGrid ∧
        ∀ i j, (C.noiseCov i j).PosDef := Iff.rfl

/-- Phase-uniform observer-target collision-avoidance across all observation epochs: for every
observer `i`, target `j`, epoch `k`, and normalized phase `α ∈ [0, 1]`, the observer position does
not coincide with the target position. -/
def IsOrbitDisjoint (C : CR3BPConstellation M N L d m) : Prop :=
  ∀ i j k, ∀ α ∈ Set.Icc (0 : ℝ) 1, C.singleObsPos i α (C.timeGrid k) ≠ C.targetGridPos j k

lemma isOrbitDisjoint_def (C : CR3BPConstellation M N L d m) :
    C.IsOrbitDisjoint =
      (∀ i j k, ∀ α ∈ Set.Icc (0 : ℝ) 1,
        C.singleObsPos i α (C.timeGrid k) ≠ C.targetGridPos j k) := rfl

@[simp, grind =]
lemma isOrbitDisjoint_iff {C : CR3BPConstellation M N L d m} :
    C.IsOrbitDisjoint ↔
      ∀ i j k, ∀ α ∈ Set.Icc (0 : ℝ) 1,
        C.singleObsPos i α (C.timeGrid k) ≠ C.targetGridPos j k := Iff.rfl

/-- For every phase vector `x` in a dynamically valid CR3BP constellation, the phased observer
trajectory `t ↦ C.obsPos x i t` remains a global CR3BP solution on `ℝ`. -/
theorem IsCR3BPConstellation.obsPos_isCR3BPSolutionOn {C : CR3BPConstellation M N L d m}
    (hC : C.IsCR3BPConstellation) (x : Fin M → ℝ) (i : Fin M) :
    Dynamics.IsCR3BPSolutionOn C.mu (C.obsPos x i) Set.univ := by
  have hfun : C.obsPos x i =
      Dynamics.cr3bpPhaseShift (C.obsPeriod i) (C.obsOrbit i) (x i) :=
    funext fun t ↦ by rw [obsPos_apply, singleObsPos_apply]
  rw [hfun]
  exact (hC.2.1 i).2.1.cr3bpPhaseShift (C.obsPeriod i) (x i)

/-- For every phase vector `x` in a dynamically valid CR3BP constellation, the phased observer
trajectory `t ↦ C.obsPos x i t` is periodic with synodic period `C.obsPeriod i`. -/
theorem IsCR3BPConstellation.obsPos_periodic {C : CR3BPConstellation M N L d m}
    (hC : C.IsCR3BPConstellation) (x : Fin M → ℝ) (i : Fin M) :
    Function.Periodic (C.obsPos x i) (C.obsPeriod i) := fun t ↦ by
  simp only [obsPos_apply, singleObsPos_apply, Dynamics.cr3bpPhaseShift_apply]
  rw [add_right_comm]
  exact (hC.2.1 i).2.2.1 _

section ConstellationInfoProps

variable [Fintype d] [Fintype m] [DecidableEq m]

/-- In a dynamically valid CR3BP constellation, `α ↦ C.singleInfoCoeff i α j k` is `1`-periodic in
the normalized observer phase `α`. -/
theorem IsCR3BPConstellation.singleInfoCoeff_periodic {C : CR3BPConstellation M N L d m}
    (hC : C.IsCR3BPConstellation) (i : Fin M) (j : Fin N) (k : Fin L) :
    Function.Periodic (fun α ↦ C.singleInfoCoeff i α j k) 1 := fun α ↦ by
  have hpos : C.singleObsPos i (α + 1) (C.timeGrid k) =
      C.singleObsPos i α (C.timeGrid k) := by
    rw [singleObsPos_apply, singleObsPos_apply, Dynamics.cr3bpPhaseShift_apply,
      Dynamics.cr3bpPhaseShift_apply, add_mul, one_mul]
    rw [← add_assoc]
    exact (hC.2.1 i).2.2.1 _
  simp only [singleInfoCoeff_apply, hpos]

/-- In a dynamically valid CR3BP constellation, every single-observer Fisher trace coefficient
`C.singleInfoCoeff i α j k` is nonnegative. -/
theorem IsCR3BPConstellation.singleInfoCoeff_nonneg {C : CR3BPConstellation M N L d m}
    (hC : C.IsCR3BPConstellation) (i : Fin M) (α : ℝ) (j : Fin N) (k : Fin L) :
    0 ≤ C.singleInfoCoeff i α j k := by
  rw [singleInfoCoeff_apply]
  exact trace_propagatedInfoMatrix_nonneg (hC.2.2.2.2 i j)

/-- In a dynamically valid CR3BP constellation, every entry of `C.infoTensor x` is nonnegative. -/
theorem IsCR3BPConstellation.infoTensor_nonneg {C : CR3BPConstellation M N L d m}
    (hC : C.IsCR3BPConstellation) (x : Fin M → ℝ) (i : Fin M) (j : Fin N) (k : Fin L) :
    0 ≤ C.infoTensor x i j k := by
  rw [infoTensor_eq_singleInfoCoeff]
  exact hC.singleInfoCoeff_nonneg i (x i) j k

/-- Continuity of `α ↦ C.singleInfoCoeff i α j k` on `[0, 1]` whenever `C` is a dynamically valid,
orbit-disjoint CR3BP constellation whose observation Jacobians are continuous away from observer-
target collisions. -/
theorem IsCR3BPConstellation.continuousOn_singleInfoCoeff {C : CR3BPConstellation M N L d m}
    (hC : C.IsCR3BPConstellation) (hdisj : C.IsOrbitDisjoint)
    (hH : ∀ i j k,
      ContinuousOn (fun p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦
        C.obsJacobian i j k p.1 p.2) {p | p.1 ≠ p.2})
    (i : Fin M) (j : Fin N) (k : Fin L) :
    ContinuousOn (fun α ↦ C.singleInfoCoeff i α j k) (Set.Icc (0 : ℝ) 1) := by
  have hpos_cont : Continuous (fun α : ℝ ↦
      (C.singleObsPos i α (C.timeGrid k), C.targetGridPos j k)) := by
    have hshift : Continuous (fun α : ℝ ↦ C.singleObsPos i α (C.timeGrid k)) := by
      simp only [singleObsPos_apply, Dynamics.cr3bpPhaseShift_apply]
      refine (hC.2.1 i).2.2.2.comp ?_
      exact continuous_const.add (continuous_id.mul continuous_const)
    exact hshift.prodMk continuous_const
  have hmaps : Set.MapsTo
      (fun α : ℝ ↦ (C.singleObsPos i α (C.timeGrid k), C.targetGridPos j k))
      (Set.Icc (0 : ℝ) 1) {p | p.1 ≠ p.2} :=
    fun α hα ↦ hdisj i j k α hα
  have hjac_cont : ContinuousOn
      (fun α : ℝ ↦ C.obsJacobian i j k (C.singleObsPos i α (C.timeGrid k)) (C.targetGridPos j k))
      (Set.Icc (0 : ℝ) 1) :=
    (hH i j k).comp hpos_cont.continuousOn hmaps
  have htr_cont : Continuous (fun H : Matrix m d ℝ ↦
      (propagatedInfoMatrix (C.stateTrans j k) H (C.noiseCov i j)).trace) := by
    have hmul : Continuous (fun H : Matrix m d ℝ ↦ H * C.stateTrans j k) :=
      continuous_id.matrix_mul continuous_const
    have hmat : Continuous (fun H : Matrix m d ℝ ↦
        (H * C.stateTrans j k)ᵀ * (C.noiseCov i j)⁻¹ * (H * C.stateTrans j k)) :=
      ((hmul.matrix_transpose.matrix_mul continuous_const).matrix_mul hmul)
    have hrew : (fun H : Matrix m d ℝ ↦
        (propagatedInfoMatrix (C.stateTrans j k) H (C.noiseCov i j)).trace) =
        fun H : Matrix m d ℝ ↦
          ((H * C.stateTrans j k)ᵀ * (C.noiseCov i j)⁻¹ * (H * C.stateTrans j k)).trace :=
      funext fun H ↦ congrArg Matrix.trace
        (propagatedInfoMatrix_eq_transpose_mul (C.stateTrans j k) H (C.noiseCov i j))
    rw [hrew]
    exact hmat.matrix_trace
  exact htr_cont.comp_continuousOn hjac_cont

end ConstellationInfoProps

end DynamicsAndDisjointness

end CR3BPConstellation

/-! ### Concrete non-degenerate multi-observer / multi-target CR3BP constellations -/

section ConcreteConstellations

private lemma strictMono_fin_two {a b : ℝ} (hab : a < b) :
    StrictMono (![a, b] : Fin 2 → ℝ) := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all

/-- Concrete Earth–Moon (`μ = 1 / 82`) two-observer, two-target, two-epoch CR3BP constellation
placing two observers at Euler's distinct collinear Lagrange equilibria `L_1` and `L_2` on the
synodic `x`-axis and two targets at the equilateral triangular Lagrange equilibria `L_4` and `L_5`
with inverse-cube observation Jacobians. -/
noncomputable def earthMoonLagrangeConstellation :
    CR3BPConstellation 2 2 2 (Fin 3) (Fin 3) where
  mu := Dynamics.cr3bpMassRatio 81 1
  obsPeriod := fun _ ↦ 1
  obsOrbit :=
    ![fun _ ↦ WithLp.toLp 2
        ![(Dynamics.existsUnique_collinear_L1
            (Dynamics.cr3bpMassRatio_pos (by norm_num : (0 : ℝ) < 81) (by norm_num : (0 : ℝ) < 1))
            (Dynamics.cr3bpMassRatio_lt_one (by norm_num : (0 : ℝ) < 81)
              (by norm_num : (0 : ℝ) < 1))).choose, 0, 0],
      fun _ ↦ WithLp.toLp 2
        ![(Dynamics.existsUnique_collinear_L2
            (Dynamics.cr3bpMassRatio_pos (by norm_num : (0 : ℝ) < 81) (by norm_num : (0 : ℝ) < 1))
            (Dynamics.cr3bpMassRatio_lt_one (by norm_num : (0 : ℝ) < 81)
              (by norm_num : (0 : ℝ) < 1))).choose, 0, 0]]
  targetOrbit :=
    ![fun _ ↦ Dynamics.cr3bpLagrangeL4 (Dynamics.cr3bpMassRatio 81 1),
      fun _ ↦ Dynamics.cr3bpLagrangeL5 (Dynamics.cr3bpMassRatio 81 1)]
  timeGrid := ![0, 1]
  stateTrans := fun _ _ ↦ 1
  obsJacobian := fun _ _ _ ↦ invCubeObsJacobian 1
  noiseCov := fun _ _ ↦ 1

@[simp, grind =]
lemma earthMoonLagrangeConstellation_mu :
    earthMoonLagrangeConstellation.mu = Dynamics.cr3bpMassRatio 81 1 := rfl

@[simp, grind =]
lemma earthMoonLagrangeConstellation_obsPeriod (i : Fin 2) :
    earthMoonLagrangeConstellation.obsPeriod i = 1 := rfl

@[simp, grind =]
lemma earthMoonLagrangeConstellation_timeGrid :
    earthMoonLagrangeConstellation.timeGrid = ![0, 1] := rfl

@[simp, grind =]
lemma earthMoonLagrangeConstellation_stateTrans (j k : Fin 2) :
    earthMoonLagrangeConstellation.stateTrans j k = 1 := rfl

@[simp, grind =]
lemma earthMoonLagrangeConstellation_obsJacobian (i j k : Fin 2) :
    earthMoonLagrangeConstellation.obsJacobian i j k = invCubeObsJacobian 1 := rfl

@[simp, grind =]
lemma earthMoonLagrangeConstellation_noiseCov (i j : Fin 2) :
    earthMoonLagrangeConstellation.noiseCov i j = 1 := rfl

/-- The two observers in `earthMoonLagrangeConstellation` occupy distinct synodic positions
(`L_1 ≠ L_2`). -/
theorem earthMoonLagrangeConstellation_obsOrbit_zero_ne_one (t : ℝ) :
    earthMoonLagrangeConstellation.obsOrbit 0 t ≠
      earthMoonLagrangeConstellation.obsOrbit 1 t := by
  have hμ0 : 0 < Dynamics.cr3bpMassRatio 81 1 :=
    Dynamics.cr3bpMassRatio_pos (by norm_num) (by norm_num)
  have hμ1 : Dynamics.cr3bpMassRatio 81 1 < 1 :=
    Dynamics.cr3bpMassRatio_lt_one (by norm_num) (by norm_num)
  have hL1 := (Dynamics.existsUnique_collinear_L1 hμ0 hμ1).choose_spec.1.1.2
  have hL2 : 1 - Dynamics.cr3bpMassRatio 81 1 <
      (Dynamics.existsUnique_collinear_L2 hμ0 hμ1).choose :=
    (Dynamics.existsUnique_collinear_L2 hμ0 hμ1).choose_spec.1.1
  intro heq
  have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) heq
  simp only [earthMoonLagrangeConstellation, Matrix.cons_val_zero, Matrix.cons_val_one] at h0
  linarith

/-- The two targets in `earthMoonLagrangeConstellation` occupy distinct synodic positions
(`L_4 ≠ L_5`). -/
theorem earthMoonLagrangeConstellation_targetOrbit_zero_ne_one (t : ℝ) :
    earthMoonLagrangeConstellation.targetOrbit 0 t ≠
      earthMoonLagrangeConstellation.targetOrbit 1 t :=
  Dynamics.cr3bpLagrangeL4_ne_cr3bpLagrangeL5 (Dynamics.cr3bpMassRatio 81 1)

/-- `earthMoonLagrangeConstellation` is a dynamically valid CR3BP constellation. -/
theorem isCR3BPConstellation_earthMoonLagrangeConstellation :
    earthMoonLagrangeConstellation.IsCR3BPConstellation := by
  have hμ0 : 0 < Dynamics.cr3bpMassRatio 81 1 :=
    Dynamics.cr3bpMassRatio_pos (by norm_num) (by norm_num)
  have hμ1 : Dynamics.cr3bpMassRatio 81 1 < 1 :=
    Dynamics.cr3bpMassRatio_lt_one (by norm_num) (by norm_num)
  refine ⟨⟨hμ0.le, hμ1.le⟩, ?_, ?_, strictMono_fin_two zero_lt_one, fun _ _ ↦ Matrix.PosDef.one⟩
  · intro i
    fin_cases i
    · exact ⟨zero_lt_one,
        Dynamics.isCR3BPSolutionOn_const_of_isCR3BPEquilibrium
          (Dynamics.existsUnique_collinear_L1 hμ0 hμ1).choose_spec.1.2 Set.univ,
        fun _ ↦ rfl, continuous_const⟩
    · exact ⟨zero_lt_one,
        Dynamics.isCR3BPSolutionOn_const_of_isCR3BPEquilibrium
          (Dynamics.existsUnique_collinear_L2 hμ0 hμ1).choose_spec.1.2 Set.univ,
        fun _ ↦ rfl, continuous_const⟩
  · intro j
    fin_cases j
    · exact ⟨Dynamics.isCR3BPSolutionOn_const_of_isCR3BPEquilibrium
        (Dynamics.isCR3BPEquilibrium_cr3bpLagrangeL4 _) Set.univ, continuous_const⟩
    · exact ⟨Dynamics.isCR3BPSolutionOn_const_of_isCR3BPEquilibrium
        (Dynamics.isCR3BPEquilibrium_cr3bpLagrangeL5 _) Set.univ, continuous_const⟩

private lemma earthMoonLagrangeConstellation_singleObsPos_ne_targetGridPos
    (i j k : Fin 2) (α : ℝ) :
    earthMoonLagrangeConstellation.singleObsPos i α (earthMoonLagrangeConstellation.timeGrid k) ≠
      earthMoonLagrangeConstellation.targetGridPos j k := by
  intro heq
  have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 1) heq
  have hobs :
      earthMoonLagrangeConstellation.singleObsPos i α
        (earthMoonLagrangeConstellation.timeGrid k) 1 = 0 := by
    rw [CR3BPConstellation.singleObsPos_apply, Dynamics.cr3bpPhaseShift_apply]
    fin_cases i <;> rfl
  rw [hobs, CR3BPConstellation.targetGridPos_apply] at h1
  have hsqrt : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  fin_cases j
  · simp only [Fin.zero_eta, earthMoonLagrangeConstellation, Matrix.cons_val_zero,
      Dynamics.cr3bpLagrangeL4_apply_one] at h1
    linarith
  · simp only [Fin.mk_one, earthMoonLagrangeConstellation, Matrix.cons_val_one,
      Matrix.cons_val_zero, Dynamics.cr3bpLagrangeL5_apply_one] at h1
    linarith

/-- `earthMoonLagrangeConstellation` is orbit-disjoint across all phases in `[0, 1]` because its
collinear observers have synodic `y = 0` whereas its triangular targets have `y = ±√3 / 2 ≠ 0`. -/
theorem isOrbitDisjoint_earthMoonLagrangeConstellation :
    earthMoonLagrangeConstellation.IsOrbitDisjoint :=
  fun i j k α _ ↦ earthMoonLagrangeConstellation_singleObsPos_ne_targetGridPos i j k α

/-- Every propagated Fisher information trace entry of `earthMoonLagrangeConstellation` is strictly
positive at every phase vector `x`. -/
theorem earthMoonLagrangeConstellation_infoTensor_pos
    (x : Fin 2 → ℝ) (i j k : Fin 2) :
    0 < earthMoonLagrangeConstellation.infoTensor x i j k := by
  rw [CR3BPConstellation.infoTensor_eq_singleInfoCoeff, CR3BPConstellation.singleInfoCoeff_apply,
    earthMoonLagrangeConstellation_stateTrans, earthMoonLagrangeConstellation_obsJacobian,
    earthMoonLagrangeConstellation_noiseCov, trace_propagatedInfoMatrix_invCubeObsJacobian_one_eq]
  have hne := earthMoonLagrangeConstellation_singleObsPos_ne_targetGridPos i j k (x i)
  exact div_pos (by norm_num) (pow_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne.symm)) 6)

/-- Concrete rotating-Kepler (`μ = 0`) two-observer, two-target, two-epoch CR3BP constellation
placing two observers on the non-constant periodic circular CR3BP orbit of radius `4` and synodic
frequency `-7 / 8` (period `16π / 7`) and two targets at the triangular Lagrange equilibria
`L_4(0)` and `L_5(0)` of unit norm, with inverse-cube observation Jacobians. -/
noncomputable def circularLagrangeConstellation :
    CR3BPConstellation 2 2 2 (Fin 3) (Fin 3) where
  mu := 0
  obsPeriod := fun _ ↦ 16 * Real.pi / 7
  obsOrbit := fun _ ↦ Dynamics.cr3bpCircularOrbit 4 (-7 / 8)
  targetOrbit :=
    ![fun _ ↦ Dynamics.cr3bpLagrangeL4 0,
      fun _ ↦ Dynamics.cr3bpLagrangeL5 0]
  timeGrid := ![0, 16 * Real.pi / 7]
  stateTrans := fun _ _ ↦ 1
  obsJacobian := fun _ _ _ ↦ invCubeObsJacobian 1
  noiseCov := fun _ _ ↦ 1

@[simp, grind =]
lemma circularLagrangeConstellation_mu :
    circularLagrangeConstellation.mu = 0 := rfl

@[simp, grind =]
lemma circularLagrangeConstellation_obsPeriod (i : Fin 2) :
    circularLagrangeConstellation.obsPeriod i = 16 * Real.pi / 7 := rfl

@[simp, grind =]
lemma circularLagrangeConstellation_obsOrbit (i : Fin 2) :
    circularLagrangeConstellation.obsOrbit i = Dynamics.cr3bpCircularOrbit 4 (-7 / 8) := rfl

@[simp, grind =]
lemma circularLagrangeConstellation_timeGrid :
    circularLagrangeConstellation.timeGrid = ![0, 16 * Real.pi / 7] := rfl

@[simp, grind =]
lemma circularLagrangeConstellation_stateTrans (j k : Fin 2) :
    circularLagrangeConstellation.stateTrans j k = 1 := rfl

@[simp, grind =]
lemma circularLagrangeConstellation_obsJacobian (i j k : Fin 2) :
    circularLagrangeConstellation.obsJacobian i j k = invCubeObsJacobian 1 := rfl

@[simp, grind =]
lemma circularLagrangeConstellation_noiseCov (i j : Fin 2) :
    circularLagrangeConstellation.noiseCov i j = 1 := rfl

/-- `circularLagrangeConstellation` is a dynamically valid CR3BP constellation with non-constant
periodic observer trajectories. -/
theorem isCR3BPConstellation_circularLagrangeConstellation :
    circularLagrangeConstellation.IsCR3BPConstellation := by
  have hT : 0 < 16 * Real.pi / 7 := by positivity
  refine ⟨⟨le_rfl, zero_le_one⟩, ?_, ?_, strictMono_fin_two hT, fun _ _ ↦ Matrix.PosDef.one⟩
  · intro _
    exact ⟨hT, Dynamics.isCR3BPSolutionOn_cr3bpCircularOrbit_four,
      Dynamics.periodic_cr3bpCircularOrbit_four_pos,
      Dynamics.continuous_cr3bpCircularOrbit_four⟩
  · intro j
    fin_cases j
    · exact ⟨Dynamics.isCR3BPSolutionOn_const_of_isCR3BPEquilibrium
        (Dynamics.isCR3BPEquilibrium_cr3bpLagrangeL4 0) Set.univ, continuous_const⟩
    · exact ⟨Dynamics.isCR3BPSolutionOn_const_of_isCR3BPEquilibrium
        (Dynamics.isCR3BPEquilibrium_cr3bpLagrangeL5 0) Set.univ, continuous_const⟩

private lemma three_le_norm_circularLagrangeConstellation_sub
    (i j k : Fin 2) (α : ℝ) :
    3 ≤ ‖circularLagrangeConstellation.singleObsPos i α
          (circularLagrangeConstellation.timeGrid k) -
        circularLagrangeConstellation.targetGridPos j k‖ := by
  have hobs :
      ‖circularLagrangeConstellation.singleObsPos i α
        (circularLagrangeConstellation.timeGrid k)‖ = 4 := by
    rw [CR3BPConstellation.singleObsPos_apply, circularLagrangeConstellation_obsOrbit,
      Dynamics.cr3bpPhaseShift_apply, Dynamics.norm_cr3bpCircularOrbit]
    norm_num
  have hp1 : Dynamics.cr3bpPrimary1 0 = 0 := by
    ext a; fin_cases a <;> simp
  have htar : ‖circularLagrangeConstellation.targetGridPos j k‖ = 1 := by
    rw [CR3BPConstellation.targetGridPos_apply]
    fin_cases j
    · have hd := Dynamics.cr3bpDist1_cr3bpLagrangeL4 0
      rw [Dynamics.cr3bpDist1_def, hp1, sub_zero] at hd
      exact hd
    · have hd := Dynamics.cr3bpDist1_cr3bpLagrangeL5 0
      rw [Dynamics.cr3bpDist1_def, hp1, sub_zero] at hd
      exact hd
  have htri := norm_sub_norm_le
    (circularLagrangeConstellation.singleObsPos i α (circularLagrangeConstellation.timeGrid k))
    (circularLagrangeConstellation.targetGridPos j k)
  linarith

/-- `circularLagrangeConstellation` is orbit-disjoint across all phases in `[0, 1]` because its
circular observers have radius `4` while its triangular targets have norm `1`, separating every
observer-target pair by at least `3`. -/
theorem isOrbitDisjoint_circularLagrangeConstellation :
    circularLagrangeConstellation.IsOrbitDisjoint := by
  intro i j k α _ heq
  have h3 := three_le_norm_circularLagrangeConstellation_sub i j k α
  rw [heq, sub_self, norm_zero] at h3
  linarith

/-- Every propagated Fisher information trace entry of `circularLagrangeConstellation` is strictly
positive at every phase vector `x`. -/
theorem circularLagrangeConstellation_infoTensor_pos
    (x : Fin 2 → ℝ) (i j k : Fin 2) :
    0 < circularLagrangeConstellation.infoTensor x i j k := by
  rw [CR3BPConstellation.infoTensor_eq_singleInfoCoeff, CR3BPConstellation.singleInfoCoeff_apply,
    circularLagrangeConstellation_stateTrans, circularLagrangeConstellation_obsJacobian,
    circularLagrangeConstellation_noiseCov, trace_propagatedInfoMatrix_invCubeObsJacobian_one_eq]
  have h3 := three_le_norm_circularLagrangeConstellation_sub i j k (x i)
  rw [norm_sub_rev] at h3
  have hpos : 0 < ‖circularLagrangeConstellation.targetGridPos j k -
      circularLagrangeConstellation.singleObsPos i (x i)
        (circularLagrangeConstellation.timeGrid k)‖ := by linarith
  exact div_pos (by norm_num) (pow_pos hpos 6)

end ConcreteConstellations

end Papers.arxiv_2503_16617
