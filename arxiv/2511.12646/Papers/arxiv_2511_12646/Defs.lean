module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hongjin Wu, Ulrik Brandes, "Global
   synchronization beyond dense graphs: the case of threshold graphs", arXiv:2511.12646,
   https://arxiv.org/abs/2511.12646. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.ThresholdGraph
public import PaperLib.Dynamics.Flow.Kuramoto.Network
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Angle
public import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import TauCeti.Analysis.Calculus.Morse.Linearization

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Core Definitions and Basic API for Kuramoto Synchronization on Threshold Graphs

This module introduces the paper-specific definitions and basic `@[simp]`/`_def`/`_iff` API for
the formalization of Wu–Brandes (`arXiv:2511.12646`, Sections 1–5):

- Homogeneous Kuramoto energy `kuramotoEnergy`, vector field `kuramotoRHS`, and global ODE
  solutions `IsKuramotoSolution` on `EuclideanSpace ℝ V`.
- Equilibria `IsEquilibrium`, first-order stationary points `IsFOSP`, Jacobian `kuramotoJacobian`,
  Hessian `kuramotoHessian`, second-order stationary points `IsSOSP`, local minima
  `IsLocalMinimum`, and Lyapunov stability `IsLyapunovStable`.
- Planar phasors `phasor : ℝ → EuclideanSpace ℝ (Fin 2)`, positive collinearity `PosCollinear`,
  full phase synchronization modulo `2π` (`IsFullySynchronized`), second-order global
  synchronization `IsSecondOrderGloballySynchronizing`, and almost-everywhere global
  synchronization `IsGloballySynchronizing`.
- Combinatorial and geometric primitives: `IsThresholdConstructible`, `IsClosedTwins`,
  `IsGeomClosedTwins`, `IsGeomStableClosedTwins`, and the windmill graph `windmillGraph p m`.

## Main declarations

- `Papers.arxiv_2511_12646.kuramotoEnergy`, `Papers.arxiv_2511_12646.kuramotoRHS`,
  `Papers.arxiv_2511_12646.IsKuramotoSolution`.
- `Papers.arxiv_2511_12646.IsEquilibrium`, `Papers.arxiv_2511_12646.IsFOSP`,
  `Papers.arxiv_2511_12646.kuramotoJacobian`, `Papers.arxiv_2511_12646.kuramotoHessian`,
  `Papers.arxiv_2511_12646.IsSOSP`, `Papers.arxiv_2511_12646.IsLocalMinimum`,
  `Papers.arxiv_2511_12646.IsLyapunovStable`.
- `Papers.arxiv_2511_12646.phasor`, `Papers.arxiv_2511_12646.PosCollinear`,
  `Papers.arxiv_2511_12646.IsFullySynchronized`,
  `Papers.arxiv_2511_12646.IsSecondOrderGloballySynchronizing`,
  `Papers.arxiv_2511_12646.IsGloballySynchronizing`.
- `Papers.arxiv_2511_12646.IsThresholdConstructible`, `Papers.arxiv_2511_12646.IsClosedTwins`,
  `Papers.arxiv_2511_12646.IsGeomClosedTwins`,
  `Papers.arxiv_2511_12646.IsGeomStableClosedTwins`,
  `Papers.arxiv_2511_12646.windmillGraph`.

## Source correspondence

- `01_introduction.tex`: `\label{kuramoto}` (`kuramotoRHS`), `\label{E}` (`kuramotoEnergy`),
  `\label{defi-globalsync}` (`IsGloballySynchronizing`), `\label{defi-second-order-gs}`
  (`IsSecondOrderGloballySynchronizing`), Section 1.4 notation (`PosCollinear`).
- `02_threshold_graphs.tex`: `\label{def:threshold}` (`IsThresholdConstructible`).
- `03_kuramoto.tex`: `\label{equili}` (`IsEquilibrium`), `\label{second-order1}`
  (`kuramotoJacobian`, `IsLyapunovStable`), `\label{stationaryy}` (`IsFOSP`),
  `\label{hessian}` (`kuramotoHessian`), Section 3.2 SOSP (`IsSOSP`), Section 3.3 local minimum
  (`IsLocalMinimum`).
- `04_vector_geometry.tex`: Section 4.1 (`phasor`).
- `05_local_sync_primitives.tex`: `\label{st-closed}` (`IsClosedTwins`), Section 5.2
  (`windmillGraph`), `\label{def:geometric_twins}` (`IsGeomClosedTwins`,
  `IsGeomStableClosedTwins`).

## Formalization Notes

None in this definitions module.
-/

public section

namespace Papers.arxiv_2511_12646

open MeasureTheory Filter

/-! ### Kuramoto Energy, Vector Field, and Trajectories -/

section EnergyAndFlow

open PaperLib

variable {V : Type*} [Fintype V]

/-- The homogeneous Kuramoto energy function on a finite simple graph `G`:
`E_G(θ) = (1/2) * ∑_{i,j} A_{ij} (1 - cos(θ_i - θ_j))`. -/
noncomputable def kuramotoEnergy (G : SimpleGraph V) (θ : EuclideanSpace ℝ V) : ℝ :=
  let := Classical.decRel G.Adj
  (1 / 2 : ℝ) * ∑ i : V, ∑ j : V, G.adjMatrix ℝ i j * (1 - Real.cos (θ i - θ j))

/-- Definitional unfolding of `kuramotoEnergy`. -/
theorem kuramotoEnergy_def (G : SimpleGraph V) [DecidableRel G.Adj]
    (θ : EuclideanSpace ℝ V) :
    kuramotoEnergy G θ =
      (1 / 2 : ℝ) * ∑ i : V, ∑ j : V, G.adjMatrix ℝ i j * (1 - Real.cos (θ i - θ j)) := by
  classical
  simp [kuramotoEnergy]

/-- Rewrites `kuramotoEnergy` as half the sum over neighbor finsets. -/
theorem kuramotoEnergy_eq_sum_neighborFinset (G : SimpleGraph V) [DecidableRel G.Adj]
    (θ : EuclideanSpace ℝ V) :
    kuramotoEnergy G θ =
      (1 / 2 : ℝ) * ∑ i : V, ∑ j ∈ G.neighborFinset i, (1 - Real.cos (θ i - θ j)) := by
  rw [kuramotoEnergy_def G θ]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have h := G.adjMatrix_dotProduct (α := ℝ) i (fun j ↦ 1 - Real.cos (θ i - θ j))
  simpa [dotProduct] using h

/-- `kuramotoEnergy G θ` is always nonnegative. -/
theorem kuramotoEnergy_nonneg (G : SimpleGraph V) (θ : EuclideanSpace ℝ V) :
    0 ≤ kuramotoEnergy G θ := by
  classical
  rw [kuramotoEnergy_def]
  refine mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ ?_)
  refine mul_nonneg ?_ (sub_nonneg.mpr (Real.cos_le_one _))
  simp only [SimpleGraph.adjMatrix_apply]
  split_ifs <;> norm_num

/-- `kuramotoEnergy G` is invariant under uniform phase shifts `θ + c • 1`. -/
@[simp]
theorem kuramotoEnergy_add_const (G : SimpleGraph V) (θ : EuclideanSpace ℝ V) (c : ℝ) :
    kuramotoEnergy G (θ + WithLp.toLp 2 (fun _ ↦ c)) = kuramotoEnergy G θ := by
  classical
  simp [kuramotoEnergy_def]

/-- `kuramotoEnergy G` is invariant under integer-multiple shifts of `2 * π`. -/
theorem kuramotoEnergy_add_two_pi_int (G : SimpleGraph V) (θ : EuclideanSpace ℝ V)
    (k : V → ℤ) :
    kuramotoEnergy G (θ + WithLp.toLp 2 (fun i ↦ 2 * Real.pi * (k i : ℝ))) =
      kuramotoEnergy G θ := by
  classical
  rw [kuramotoEnergy_def, kuramotoEnergy_def]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  congr 2
  have harg : (θ + WithLp.toLp 2 (fun r ↦ 2 * Real.pi * (k r : ℝ))) i -
      (θ + WithLp.toLp 2 (fun r ↦ 2 * Real.pi * (k r : ℝ))) j =
      (θ i - θ j) + ((k i - k j : ℤ) : ℝ) * (2 * Real.pi) := by
    simp only [PiLp.add_apply, Int.cast_sub]
    ring
  rw [harg, Real.cos_add_int_mul_two_pi]

/-- The homogeneous Kuramoto ODE right-hand side on `EuclideanSpace ℝ V`:
`F_i(θ) = ∑_{j ∈ V} A_{ij} sin(θ_j - θ_i)`. -/
noncomputable def kuramotoRHS (G : SimpleGraph V) (θ : EuclideanSpace ℝ V) :
    EuclideanSpace ℝ V :=
  let := Classical.decRel G.Adj
  WithLp.toLp 2 fun i ↦ ∑ j : V, G.adjMatrix ℝ i j * Real.sin (θ j - θ i)

/-- Definitional unfolding of `kuramotoRHS`. -/
theorem kuramotoRHS_def (G : SimpleGraph V) [DecidableRel G.Adj]
    (θ : EuclideanSpace ℝ V) :
    kuramotoRHS G θ =
      WithLp.toLp 2 fun i ↦ ∑ j : V, G.adjMatrix ℝ i j * Real.sin (θ j - θ i) := by
  classical
  simp [kuramotoRHS]

/-- Coordinate evaluation of `kuramotoRHS`. -/
@[simp]
theorem kuramotoRHS_apply (G : SimpleGraph V) [DecidableRel G.Adj]
    (θ : EuclideanSpace ℝ V) (i : V) :
    kuramotoRHS G θ i = ∑ j : V, G.adjMatrix ℝ i j * Real.sin (θ j - θ i) := by
  rw [kuramotoRHS_def]

/-- Neighbor-finset form of `kuramotoRHS G θ i`. -/
theorem kuramotoRHS_apply_eq_sum_neighborFinset (G : SimpleGraph V) [DecidableRel G.Adj]
    (θ : EuclideanSpace ℝ V) (i : V) :
    kuramotoRHS G θ i = ∑ j ∈ G.neighborFinset i, Real.sin (θ j - θ i) := by
  rw [kuramotoRHS_apply]
  simpa [dotProduct] using G.adjMatrix_dotProduct (α := ℝ) i (fun j ↦ Real.sin (θ j - θ i))

/-- Equivalence with `Dynamics.kuramotoNetworkRHS` at zero intrinsic frequencies and unit
coupling. -/
theorem kuramotoRHS_apply_eq_kuramotoNetworkRHS (G : SimpleGraph V) [DecidableRel G.Adj]
    (θ : EuclideanSpace ℝ V) (i : V) :
    kuramotoRHS G θ i = Dynamics.kuramotoNetworkRHS G 0 (fun _ _ ↦ 1) θ i := by
  rw [kuramotoRHS_apply_eq_sum_neighborFinset, Dynamics.kuramotoNetworkRHS_eq_sum_adj]
  simp only [Pi.zero_apply, zero_sub, one_mul, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← Real.sin_neg, neg_sub]

/-- Uniform phase translations leave `kuramotoRHS` invariant. -/
@[simp]
theorem kuramotoRHS_add_const (G : SimpleGraph V) (θ : EuclideanSpace ℝ V) (c : ℝ) :
    kuramotoRHS G (θ + WithLp.toLp 2 (fun _ ↦ c)) = kuramotoRHS G θ := by
  classical
  ext i
  simp [kuramotoRHS_apply]

/-- Integer multiples of `2 * π` leave `kuramotoRHS` invariant. -/
theorem kuramotoRHS_add_two_pi_int (G : SimpleGraph V) (θ : EuclideanSpace ℝ V)
    (k : V → ℤ) :
    kuramotoRHS G (θ + WithLp.toLp 2 (fun i ↦ 2 * Real.pi * (k i : ℝ))) =
      kuramotoRHS G θ := by
  classical
  ext i
  simp only [kuramotoRHS_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  congr 1
  have harg : (θ + WithLp.toLp 2 (fun r ↦ 2 * Real.pi * (k r : ℝ))) j -
      (θ + WithLp.toLp 2 (fun r ↦ 2 * Real.pi * (k r : ℝ))) i =
      (θ j - θ i) + ((k j - k i : ℤ) : ℝ) * (2 * Real.pi) := by
    simp only [PiLp.add_apply, Int.cast_sub]
    ring
  rw [harg, Real.sin_add_int_mul_two_pi]

/-- Sum of `kuramotoRHS` components over all vertices vanishes for every configuration. -/
theorem sum_kuramotoRHS_eq_zero (G : SimpleGraph V) (θ : EuclideanSpace ℝ V) :
    ∑ i : V, kuramotoRHS G θ i = 0 := by
  classical
  simp_rw [kuramotoRHS_apply_eq_kuramotoNetworkRHS]
  simpa using Dynamics.sum_kuramotoNetworkRHS_eq G 0 (fun _ _ ↦ 1) (fun _ _ ↦ rfl) θ

/-- `IsKuramotoSolution G θ₀ θ` holds when `θ : ℝ → EuclideanSpace ℝ V` starts at `θ₀` and solves
the homogeneous Kuramoto ODE `θ'(t) = kuramotoRHS G (θ t)` for all `t : ℝ`. -/
def IsKuramotoSolution (G : SimpleGraph V) (θ₀ : EuclideanSpace ℝ V)
    (θ : ℝ → EuclideanSpace ℝ V) : Prop :=
  θ 0 = θ₀ ∧ ∀ t : ℝ, HasDerivAt θ (kuramotoRHS G (θ t)) t

/-- Definitional unfolding of `IsKuramotoSolution`. -/
theorem isKuramotoSolution_def (G : SimpleGraph V) (θ₀ : EuclideanSpace ℝ V)
    (θ : ℝ → EuclideanSpace ℝ V) :
    IsKuramotoSolution G θ₀ θ = (θ 0 = θ₀ ∧ ∀ t : ℝ, HasDerivAt θ (kuramotoRHS G (θ t)) t) := by
  rw [IsKuramotoSolution]

/-- Logical characterization of `IsKuramotoSolution`. -/
@[simp]
theorem isKuramotoSolution_iff {G : SimpleGraph V} {θ₀ : EuclideanSpace ℝ V}
    {θ : ℝ → EuclideanSpace ℝ V} :
    IsKuramotoSolution G θ₀ θ ↔
      θ 0 = θ₀ ∧ ∀ t : ℝ, HasDerivAt θ (kuramotoRHS G (θ t)) t := by
  rw [isKuramotoSolution_def]

/-- Coordinatewise characterization of `IsKuramotoSolution`. -/
theorem isKuramotoSolution_iff_coord (G : SimpleGraph V) [DecidableRel G.Adj]
    {θ₀ : EuclideanSpace ℝ V} {θ : ℝ → EuclideanSpace ℝ V} :
    IsKuramotoSolution G θ₀ θ ↔
      θ 0 = θ₀ ∧ ∀ (t : ℝ) (i : V),
        HasDerivAt (fun s ↦ θ s i) (∑ j ∈ G.neighborFinset i, Real.sin (θ t j - θ t i)) t := by
  rw [isKuramotoSolution_iff]
  refine and_congr_right fun _ ↦ ?_
  constructor
  · intro h t i
    have hi := (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivAt t (h t)
    have hval : (EuclideanSpace.proj (𝕜 := ℝ) i) (kuramotoRHS G (θ t)) =
        ∑ j ∈ G.neighborFinset i, Real.sin (θ t j - θ t i) := by
      simpa using kuramotoRHS_apply_eq_sum_neighborFinset G (θ t) i
    rw [hval] at hi
    exact hi
  · intro h t
    let e := (EuclideanSpace.equiv V ℝ).symm.toContinuousLinearMap
    have hpi : HasDerivAt (fun s i ↦ θ s i) (fun i ↦ kuramotoRHS G (θ t) i) t :=
      hasDerivAt_pi.mpr fun i ↦ by
        rw [kuramotoRHS_apply_eq_sum_neighborFinset]
        exact h t i
    have hcomp := e.hasFDerivAt.comp_hasDerivAt t hpi
    have hfun : e ∘ (fun s i ↦ θ s i) = θ := by
      ext s i; rfl
    have heval : e (fun i ↦ kuramotoRHS G (θ t) i) = kuramotoRHS G (θ t) := by
      ext i; rfl
    rw [hfun, heval] at hcomp
    exact hcomp

end EnergyAndFlow

/-! ### Equilibria, Stationary Points, Jacobian, Hessian, and Stability -/

section StationarityAndStability

variable {V : Type*} [Fintype V]

/-- `IsEquilibrium G θ` holds when `θ` is a zero of the homogeneous Kuramoto vector field,
i.e., `∑ j, A_{ij} sin(θ_j - θ_i) = 0` for all `i`. -/
def IsEquilibrium (G : SimpleGraph V) (θ : EuclideanSpace ℝ V) : Prop :=
  let := Classical.decRel G.Adj
  ∀ i : V, ∑ j : V, G.adjMatrix ℝ i j * Real.sin (θ j - θ i) = 0

/-- Definitional unfolding of `IsEquilibrium`. -/
theorem isEquilibrium_def (G : SimpleGraph V) [DecidableRel G.Adj]
    (θ : EuclideanSpace ℝ V) :
    IsEquilibrium G θ = ∀ i : V, ∑ j : V, G.adjMatrix ℝ i j * Real.sin (θ j - θ i) = 0 := by
  classical
  simp [IsEquilibrium]

/-- Simplification equivalence for `IsEquilibrium`. -/
@[simp]
theorem isEquilibrium_iff (G : SimpleGraph V) [DecidableRel G.Adj]
    {θ : EuclideanSpace ℝ V} :
    IsEquilibrium G θ ↔ ∀ i : V, ∑ j : V, G.adjMatrix ℝ i j * Real.sin (θ j - θ i) = 0 := by
  rw [isEquilibrium_def]

/-- `θ` is an equilibrium of `G` if and only if `kuramotoRHS G θ = 0`. -/
theorem isEquilibrium_iff_kuramotoRHS_eq_zero (G : SimpleGraph V) (θ : EuclideanSpace ℝ V) :
    IsEquilibrium G θ ↔ kuramotoRHS G θ = 0 := by
  classical
  rw [isEquilibrium_iff]
  simp_rw [← kuramotoRHS_apply G θ]
  exact ⟨fun h ↦ by ext i; exact h i, fun h i ↦ by rw [h]; rfl⟩

/-- `IsFOSP G θ` holds when `θ` is a first-order stationary point of `kuramotoEnergy G`,
i.e. `∇ E_G(θ) = 0`. -/
def IsFOSP (G : SimpleGraph V) (θ : EuclideanSpace ℝ V) : Prop :=
  gradient (kuramotoEnergy G) θ = 0

/-- Definitional unfolding of `IsFOSP`. -/
theorem isFOSP_def (G : SimpleGraph V) (θ : EuclideanSpace ℝ V) :
    IsFOSP G θ = (gradient (kuramotoEnergy G) θ = 0) := by
  rw [IsFOSP]

/-- Simplification equivalence for `IsFOSP`. -/
@[simp]
theorem isFOSP_iff (G : SimpleGraph V) {θ : EuclideanSpace ℝ V} :
    IsFOSP G θ ↔ gradient (kuramotoEnergy G) θ = 0 := by
  rw [isFOSP_def]

/-- Explicit Jacobian matrix `J(θ)` of the homogeneous Kuramoto vector field:
diagonal entries `-∑ k, A_{ik} cos(θ_i - θ_k)` and off-diagonal entries `A_{ij} cos(θ_i - θ_j)`.
-/
noncomputable def kuramotoJacobian (G : SimpleGraph V) (θ : EuclideanSpace ℝ V) :
    Matrix V V ℝ :=
  let := Classical.decEq V
  let := Classical.decRel G.Adj
  Matrix.of fun i j ↦
    if i = j then -∑ k : V, G.adjMatrix ℝ i k * Real.cos (θ i - θ k)
    else G.adjMatrix ℝ i j * Real.cos (θ i - θ j)

/-- Explicit Hessian matrix `H(θ) = ∇² E_G(θ)` of the homogeneous Kuramoto energy:
diagonal entries `∑ k, A_{ik} cos(θ_i - θ_k)` and off-diagonal entries `-A_{ij} cos(θ_i - θ_j)`. -/
noncomputable def kuramotoHessian (G : SimpleGraph V) (θ : EuclideanSpace ℝ V) :
    Matrix V V ℝ :=
  let := Classical.decEq V
  let := Classical.decRel G.Adj
  Matrix.of fun i j ↦
    if i = j then ∑ k : V, G.adjMatrix ℝ i k * Real.cos (θ i - θ k)
    else -G.adjMatrix ℝ i j * Real.cos (θ i - θ j)

/-- Definitional unfolding of `kuramotoJacobian`. -/
theorem kuramotoJacobian_def (G : SimpleGraph V) [DecidableEq V] [DecidableRel G.Adj]
    (θ : EuclideanSpace ℝ V) :
    kuramotoJacobian G θ =
      Matrix.of fun i j ↦
        if i = j then -∑ k : V, G.adjMatrix ℝ i k * Real.cos (θ i - θ k)
        else G.adjMatrix ℝ i j * Real.cos (θ i - θ j) := by
  classical
  ext i j
  simp [kuramotoJacobian]

/-- Definitional unfolding of `kuramotoHessian`. -/
theorem kuramotoHessian_def (G : SimpleGraph V) [DecidableEq V] [DecidableRel G.Adj]
    (θ : EuclideanSpace ℝ V) :
    kuramotoHessian G θ =
      Matrix.of fun i j ↦
        if i = j then ∑ k : V, G.adjMatrix ℝ i k * Real.cos (θ i - θ k)
        else -G.adjMatrix ℝ i j * Real.cos (θ i - θ j) := by
  classical
  ext i j
  simp [kuramotoHessian]

/-- Entry formula for `kuramotoJacobian`. -/
theorem kuramotoJacobian_apply (G : SimpleGraph V) [DecidableEq V] [DecidableRel G.Adj]
    (θ : EuclideanSpace ℝ V) (i j : V) :
    kuramotoJacobian G θ i j =
      if i = j then -∑ k : V, G.adjMatrix ℝ i k * Real.cos (θ i - θ k)
      else G.adjMatrix ℝ i j * Real.cos (θ i - θ j) := by
  rw [kuramotoJacobian_def]; rfl

/-- Diagonal entry of `kuramotoJacobian`. -/
@[simp]
theorem kuramotoJacobian_apply_diag (G : SimpleGraph V) [DecidableRel G.Adj]
    (θ : EuclideanSpace ℝ V) (i : V) :
    kuramotoJacobian G θ i i = -∑ k : V, G.adjMatrix ℝ i k * Real.cos (θ i - θ k) := by
  classical
  simp [kuramotoJacobian_def]

/-- Off-diagonal entry of `kuramotoJacobian`. -/
@[simp]
theorem kuramotoJacobian_apply_ne (G : SimpleGraph V) [DecidableRel G.Adj]
    (θ : EuclideanSpace ℝ V) {i j : V} (hij : i ≠ j) :
    kuramotoJacobian G θ i j = G.adjMatrix ℝ i j * Real.cos (θ i - θ j) := by
  classical
  simp [kuramotoJacobian_def, hij]

/-- Entry formula for `kuramotoHessian`. -/
theorem kuramotoHessian_apply (G : SimpleGraph V) [DecidableEq V] [DecidableRel G.Adj]
    (θ : EuclideanSpace ℝ V) (i j : V) :
    kuramotoHessian G θ i j =
      if i = j then ∑ k : V, G.adjMatrix ℝ i k * Real.cos (θ i - θ k)
      else -G.adjMatrix ℝ i j * Real.cos (θ i - θ j) := by
  rw [kuramotoHessian_def]; rfl

/-- Diagonal entry of `kuramotoHessian`. -/
@[simp]
theorem kuramotoHessian_apply_diag (G : SimpleGraph V) [DecidableRel G.Adj]
    (θ : EuclideanSpace ℝ V) (i : V) :
    kuramotoHessian G θ i i = ∑ k : V, G.adjMatrix ℝ i k * Real.cos (θ i - θ k) := by
  classical
  simp [kuramotoHessian_def]

/-- Off-diagonal entry of `kuramotoHessian`. -/
@[simp]
theorem kuramotoHessian_apply_ne (G : SimpleGraph V) [DecidableRel G.Adj]
    (θ : EuclideanSpace ℝ V) {i j : V} (hij : i ≠ j) :
    kuramotoHessian G θ i j = -G.adjMatrix ℝ i j * Real.cos (θ i - θ j) := by
  classical
  simp [kuramotoHessian_def, hij]

/-- The Kuramoto Jacobian is the negation of the energy Hessian matrix. -/
theorem kuramotoJacobian_eq_neg_kuramotoHessian (G : SimpleGraph V)
    (θ : EuclideanSpace ℝ V) :
    kuramotoJacobian G θ = -kuramotoHessian G θ := by
  classical
  ext i j
  rw [Matrix.neg_apply, kuramotoJacobian_apply, kuramotoHessian_apply]
  split_ifs <;> ring

/-- `kuramotoHessian G θ` is symmetric. -/
theorem isSymm_kuramotoHessian (G : SimpleGraph V) (θ : EuclideanSpace ℝ V) :
    (kuramotoHessian G θ).IsSymm := by
  classical
  ext i j
  rw [Matrix.transpose_apply, kuramotoHessian_apply, kuramotoHessian_apply]
  by_cases hij : i = j
  · subst hij; simp
  · have hji : j ≠ i := Ne.symm hij
    have hadj : G.adjMatrix ℝ j i = G.adjMatrix ℝ i j := by
      simp [SimpleGraph.adjMatrix_apply, G.adj_comm]
    simp only [hij, hji, ↓reduceIte, hadj, neg_mul]
    rw [← Real.cos_neg, neg_sub]

/-- `IsSOSP G θ` holds when `θ` is a second-order stationary point of `kuramotoEnergy G`:
`∇ E_G(θ) = 0` and the Hessian operator `TauCeti.hessianOperator (kuramotoEnergy G) θ` is
positive semidefinite. -/
def IsSOSP (G : SimpleGraph V) (θ : EuclideanSpace ℝ V) : Prop :=
  gradient (kuramotoEnergy G) θ = 0 ∧
    ∀ x : EuclideanSpace ℝ V, 0 ≤ inner ℝ (TauCeti.hessianOperator (kuramotoEnergy G) θ x) x

/-- Definitional unfolding of `IsSOSP`. -/
theorem isSOSP_def (G : SimpleGraph V) (θ : EuclideanSpace ℝ V) :
    IsSOSP G θ =
      (gradient (kuramotoEnergy G) θ = 0 ∧
        ∀ x : EuclideanSpace ℝ V,
          0 ≤ inner ℝ (TauCeti.hessianOperator (kuramotoEnergy G) θ x) x) := by
  rw [IsSOSP]

/-- Simplification equivalence for `IsSOSP`. -/
@[simp]
theorem isSOSP_iff (G : SimpleGraph V) {θ : EuclideanSpace ℝ V} :
    IsSOSP G θ ↔
      gradient (kuramotoEnergy G) θ = 0 ∧
        ∀ x : EuclideanSpace ℝ V,
          0 ≤ inner ℝ (TauCeti.hessianOperator (kuramotoEnergy G) θ x) x := by
  rw [isSOSP_def]

/-- Every second-order stationary point is a first-order stationary point. -/
theorem IsSOSP.isFOSP {G : SimpleGraph V} {θ : EuclideanSpace ℝ V} (h : IsSOSP G θ) :
    IsFOSP G θ :=
  (isFOSP_iff G).mpr ((isSOSP_iff G).mp h).1

/-- `IsLocalMinimum f x` asserts that `x` is a local minimum of `f`. -/
def IsLocalMinimum {E : Type*} [TopologicalSpace E] (f : E → ℝ) (x : E) : Prop :=
  IsLocalMin f x

/-- Definitional unfolding of `IsLocalMinimum`. -/
theorem isLocalMinimum_def {E : Type*} [TopologicalSpace E] (f : E → ℝ) (x : E) :
    IsLocalMinimum f x = IsLocalMin f x := by
  rw [IsLocalMinimum]

/-- Metric-ball characterization of `IsLocalMinimum` matching Definition 3.8 of the paper. -/
theorem isLocalMinimum_iff_ball {E : Type*} [PseudoMetricSpace E] {f : E → ℝ} {x : E} :
    IsLocalMinimum f x ↔ ∃ ε > 0, ∀ x' : E, dist x' x < ε → f x ≤ f x' := by
  rw [isLocalMinimum_def, IsLocalMin, IsMinFilter, Filter.eventually_iff_exists_mem]
  constructor
  · rintro ⟨U, hU, hmin⟩
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hU
    exact ⟨ε, hε, fun x' hx' ↦ hmin x' (hball hx')⟩
  · rintro ⟨ε, hε, hmin⟩
    exact ⟨Metric.ball x ε, Metric.ball_mem_nhds x hε, hmin⟩

/-- Normed-space characterization of `IsLocalMinimum`. -/
theorem isLocalMinimum_iff_norm {E : Type*} [SeminormedAddCommGroup E] {f : E → ℝ} {x : E} :
    IsLocalMinimum f x ↔ ∃ ε > 0, ∀ x' : E, ‖x' - x‖ < ε → f x ≤ f x' := by
  simp only [isLocalMinimum_iff_ball, dist_eq_norm]

/-- Lyapunov stability of an equilibrium `θstar` for the homogeneous Kuramoto ODE on `G`. -/
def IsLyapunovStable (G : SimpleGraph V) (θstar : EuclideanSpace ℝ V) : Prop :=
  IsEquilibrium G θstar ∧
    ∀ ε > 0, ∃ δ > 0, ∀ θ₀ : EuclideanSpace ℝ V, ‖θ₀ - θstar‖ < δ →
      ∀ θ : ℝ → EuclideanSpace ℝ V, IsKuramotoSolution G θ₀ θ →
        ∀ t ≥ 0, ‖θ t - θstar‖ < ε

/-- Definitional unfolding of `IsLyapunovStable`. -/
theorem isLyapunovStable_def (G : SimpleGraph V) (θstar : EuclideanSpace ℝ V) :
    IsLyapunovStable G θstar =
      (IsEquilibrium G θstar ∧
        ∀ ε > 0, ∃ δ > 0, ∀ θ₀ : EuclideanSpace ℝ V, ‖θ₀ - θstar‖ < δ →
          ∀ θ : ℝ → EuclideanSpace ℝ V, IsKuramotoSolution G θ₀ θ →
            ∀ t ≥ 0, ‖θ t - θstar‖ < ε) := by
  rw [IsLyapunovStable]

/-- Logical characterization of `IsLyapunovStable`. -/
@[simp]
theorem isLyapunovStable_iff {G : SimpleGraph V} {θstar : EuclideanSpace ℝ V} :
    IsLyapunovStable G θstar ↔
      IsEquilibrium G θstar ∧
        ∀ ε > 0, ∃ δ > 0, ∀ θ₀ : EuclideanSpace ℝ V, ‖θ₀ - θstar‖ < δ →
          ∀ θ : ℝ → EuclideanSpace ℝ V, IsKuramotoSolution G θ₀ θ →
            ∀ t ≥ 0, ‖θ t - θstar‖ < ε := by
  rw [isLyapunovStable_def]

end StationarityAndStability

/-! ### Planar Phasors, Positive Collinearity, and Synchronization Properties -/

section PhasorsAndSync

/-- Unit phasor `v(θ) = (cos θ, sin θ) ∈ EuclideanSpace ℝ (Fin 2)` associated with phase `θ : ℝ`. -/
noncomputable def phasor (t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![Real.cos t, Real.sin t]

/-- Definitional unfolding of `phasor`. -/
theorem phasor_def (t : ℝ) : phasor t = WithLp.toLp 2 ![Real.cos t, Real.sin t] := by
  rw [phasor]

/-- First coordinate of `phasor t` is `Real.cos t`. -/
@[simp]
theorem phasor_apply_zero (t : ℝ) : phasor t 0 = Real.cos t := by
  rw [phasor_def]; rfl

/-- Second coordinate of `phasor t` is `Real.sin t`. -/
@[simp]
theorem phasor_apply_one (t : ℝ) : phasor t 1 = Real.sin t := by
  rw [phasor_def]; rfl

/-- Every `phasor t` has Euclidean norm `1`. -/
@[simp]
theorem norm_phasor (t : ℝ) : ‖phasor t‖ = 1 := by
  have hsq : ‖phasor t‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [Fin.sum_univ_two, Real.cos_sq_add_sin_sq]
  have hnn : 0 ≤ ‖phasor t‖ := norm_nonneg _
  nlinarith

/-- Every `phasor t` is nonzero. -/
theorem phasor_ne_zero (t : ℝ) : phasor t ≠ 0 := by
  intro h
  have h1 := norm_phasor t
  rw [h, norm_zero] at h1
  norm_num at h1

/-- Inner product of two phasors equals the cosine of their phase difference. -/
@[simp]
theorem inner_phasor_eq_cos (a b : ℝ) : inner ℝ (phasor a) (phasor b) = Real.cos (a - b) := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp only [RCLike.inner_apply, conj_trivial, phasor_apply_zero, phasor_apply_one]
  rw [Real.cos_sub]
  ring

/-- Two phasors coincide if and only if their phases agree modulo `2 * π` as elements of
`Real.Angle`. -/
theorem phasor_eq_iff_angle_eq {a b : ℝ} :
    phasor a = phasor b ↔ (a : Real.Angle) = (b : Real.Angle) := by
  constructor
  · intro h
    rw [Real.Angle.angle_eq_iff_two_pi_dvd_sub]
    have hcos : Real.cos a = Real.cos b := by simpa using congrArg (fun v ↦ v 0) h
    have hsin : Real.sin a = Real.sin b := by simpa using congrArg (fun v ↦ v 1) h
    have h1 : Real.cos (a - b) = 1 := by
      rw [Real.cos_sub, hcos, hsin]
      ring_nf
      exact Real.cos_sq_add_sin_sq b
    obtain ⟨k, hk⟩ := (Real.cos_eq_one_iff (a - b)).mp h1
    refine ⟨k, ?_⟩
    linarith
  · intro h
    have hcos := congrArg Real.Angle.cos h
    have hsin := congrArg Real.Angle.sin h
    simp only [Real.Angle.cos_coe, Real.Angle.sin_coe] at hcos hsin
    ext i
    fin_cases i <;> simp [hcos, hsin]

/-- Positive collinearity `x ⇑ y` in `ℝ²`: `x` and `y` are nonzero and `x = λ • y` for some
`λ > 0`. -/
def PosCollinear (x y : EuclideanSpace ℝ (Fin 2)) : Prop :=
  x ≠ 0 ∧ y ≠ 0 ∧ ∃ lam : ℝ, 0 < lam ∧ x = lam • y

/-- Definitional unfolding of `PosCollinear`. -/
theorem posCollinear_def (x y : EuclideanSpace ℝ (Fin 2)) :
    PosCollinear x y = (x ≠ 0 ∧ y ≠ 0 ∧ ∃ lam : ℝ, 0 < lam ∧ x = lam • y) := by
  rw [PosCollinear]

/-- Logical characterization of `PosCollinear`. -/
@[simp]
theorem posCollinear_iff {x y : EuclideanSpace ℝ (Fin 2)} :
    PosCollinear x y ↔ x ≠ 0 ∧ y ≠ 0 ∧ ∃ lam : ℝ, 0 < lam ∧ x = lam • y := by
  rw [posCollinear_def]

/-- `PosCollinear` is symmetric. -/
theorem posCollinear_symm {x y : EuclideanSpace ℝ (Fin 2)} (h : PosCollinear x y) :
    PosCollinear y x := by
  rw [posCollinear_iff] at h ⊢
  rcases h with ⟨hx, hy, lam, hpos, rfl⟩
  refine ⟨hy, hx, lam⁻¹, inv_pos.mpr hpos, ?_⟩
  rw [inv_smul_smul₀ hpos.ne']

/-- Constructing `PosCollinear` from `x = lam • y` with `0 < lam` and `y ≠ 0`. -/
theorem posCollinear_of_eq_smul_pos {x y : EuclideanSpace ℝ (Fin 2)} {lam : ℝ}
    (hy : y ≠ 0) (hpos : 0 < lam) (hxy : x = lam • y) : PosCollinear x y :=
  (posCollinear_iff).mpr ⟨hxy ▸ smul_ne_zero hpos.ne' hy, hy, lam, hpos, hxy⟩

/-- Two unit vectors that are positively collinear are equal. -/
theorem eq_of_posCollinear_of_norm_one {x y : EuclideanSpace ℝ (Fin 2)}
    (hxy : PosCollinear x y) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) : x = y := by
  rw [posCollinear_iff] at hxy
  rcases hxy with ⟨_, _, lam, hpos, rfl⟩
  have hnorm : lam = 1 := by
    rw [norm_smul, Real.norm_of_nonneg hpos.le, hy, mul_one] at hx
    exact hx
  rw [hnorm, one_smul]

/-- A configuration `θ : EuclideanSpace ℝ V` is *fully synchronized* when all phases agree modulo
`2 * π`, i.e., `(θ i : Real.Angle) = (θ j : Real.Angle)` for all `i, j : V`. -/
def IsFullySynchronized {V : Type*} (θ : EuclideanSpace ℝ V) : Prop :=
  ∀ i j : V, (θ i : Real.Angle) = (θ j : Real.Angle)

/-- Definitional unfolding of `IsFullySynchronized`. -/
theorem isFullySynchronized_def {V : Type*} (θ : EuclideanSpace ℝ V) :
    IsFullySynchronized θ = ∀ i j : V, (θ i : Real.Angle) = (θ j : Real.Angle) := by
  rw [IsFullySynchronized]

/-- Simplification equivalence for `IsFullySynchronized`. -/
@[simp]
theorem isFullySynchronized_iff {V : Type*} {θ : EuclideanSpace ℝ V} :
    IsFullySynchronized θ ↔ ∀ i j : V, (θ i : Real.Angle) = (θ j : Real.Angle) := by
  rw [isFullySynchronized_def]

/-- Phasor characterization of `IsFullySynchronized`. -/
theorem isFullySynchronized_iff_phasor_eq {V : Type*} (θ : EuclideanSpace ℝ V) :
    IsFullySynchronized θ ↔ ∀ i j : V, phasor (θ i) = phasor (θ j) := by
  simp only [isFullySynchronized_iff, phasor_eq_iff_angle_eq]

/-- Integer-multiple characterization of `IsFullySynchronized`. -/
theorem isFullySynchronized_iff_exists_int_mul {V : Type*} (θ : EuclideanSpace ℝ V) :
    IsFullySynchronized θ ↔ ∀ i j : V, ∃ k : ℤ, θ i - θ j = (k : ℝ) * (2 * Real.pi) := by
  simp only [isFullySynchronized_iff, Real.Angle.angle_eq_iff_two_pi_dvd_sub]
  constructor <;> intro h i j <;> obtain ⟨k, hk⟩ := h i j <;> exact ⟨k, by linarith⟩

/-- A finite simple graph `G` is *second-order globally synchronizing* if every second-order
stationary point of `kuramotoEnergy G` is fully synchronized modulo `2 * π`. -/
def IsSecondOrderGloballySynchronizing {V : Type*} [Fintype V] (G : SimpleGraph V) : Prop :=
  ∀ θ : EuclideanSpace ℝ V, IsSOSP G θ → IsFullySynchronized θ

/-- Definitional unfolding of `IsSecondOrderGloballySynchronizing`. -/
theorem isSecondOrderGloballySynchronizing_def {V : Type*} [Fintype V]
    (G : SimpleGraph V) :
    IsSecondOrderGloballySynchronizing G =
      ∀ θ : EuclideanSpace ℝ V, IsSOSP G θ → IsFullySynchronized θ := by
  rw [IsSecondOrderGloballySynchronizing]

/-- Simplification equivalence for `IsSecondOrderGloballySynchronizing`. -/
@[simp]
theorem isSecondOrderGloballySynchronizing_iff {V : Type*} [Fintype V]
    {G : SimpleGraph V} :
    IsSecondOrderGloballySynchronizing G ↔
      ∀ θ : EuclideanSpace ℝ V, IsSOSP G θ → IsFullySynchronized θ := by
  rw [isSecondOrderGloballySynchronizing_def]

/-- A finite simple graph `G` is *globally synchronizing* if for almost every initial condition
`θ₀ ∈ EuclideanSpace ℝ V` (with respect to Lebesgue volume), every Kuramoto trajectory starting at
`θ₀` satisfies `lim_{t → ∞} (θ_i(t) - θ_j(t)) = 0 (mod 2π)` for all `i, j ∈ V`. -/
def IsGloballySynchronizing {V : Type*} [Fintype V] (G : SimpleGraph V) : Prop :=
  volume {θ₀ : EuclideanSpace ℝ V | ¬ ∀ θ : ℝ → EuclideanSpace ℝ V,
    IsKuramotoSolution G θ₀ θ →
      ∀ i j : V, Tendsto (fun t ↦ ((θ t i - θ t j : ℝ) : Real.Angle)) atTop (nhds 0)} = 0

/-- Definitional unfolding of `IsGloballySynchronizing`. -/
theorem isGloballySynchronizing_def {V : Type*} [Fintype V] (G : SimpleGraph V) :
    IsGloballySynchronizing G =
      (volume {θ₀ : EuclideanSpace ℝ V | ¬ ∀ θ : ℝ → EuclideanSpace ℝ V,
        IsKuramotoSolution G θ₀ θ →
          ∀ i j : V,
            Tendsto (fun t ↦ ((θ t i - θ t j : ℝ) : Real.Angle)) atTop (nhds 0)} = 0) := by
  rw [IsGloballySynchronizing]

/-- Almost-everywhere characterization of `IsGloballySynchronizing`. -/
theorem isGloballySynchronizing_iff_ae {V : Type*} [Fintype V] {G : SimpleGraph V} :
    IsGloballySynchronizing G ↔
      ∀ᵐ θ₀ ∂(volume : Measure (EuclideanSpace ℝ V)), ∀ θ : ℝ → EuclideanSpace ℝ V,
        IsKuramotoSolution G θ₀ θ →
          ∀ i j : V, Tendsto (fun t ↦ ((θ t i - θ t j : ℝ) : Real.Angle)) atTop (nhds 0) := by
  rw [isGloballySynchronizing_def, ae_iff]

end PhasorsAndSync

/-! ### Constructive Threshold Graphs, Twins, and Windmill Graphs -/

section CombinatorialPrimitives

universe u

/-- Inductive characterization of threshold graphs (Definition 2.1): a graph `G` on `V` is
constructible if either `V` is a singleton (`Unique V`), or `V` has an isolated or universal vertex
whose deletion yields an induced constructible threshold graph. -/
inductive IsThresholdConstructible : ∀ {V : Type u}, SimpleGraph V → Prop
  | singleton {V : Type u} [Unique V] (G : SimpleGraph V) : IsThresholdConstructible G
  | addIsolated {V : Type u} {G : SimpleGraph V} (v : V) (hv : G.IsIsolated v)
      (h : IsThresholdConstructible (G.induce ({v}ᶜ : Set V))) : IsThresholdConstructible G
  | addUniversal {V : Type u} {G : SimpleGraph V} (v : V) (hv : G.IsUniversal v)
      (h : IsThresholdConstructible (G.induce ({v}ᶜ : Set V))) : IsThresholdConstructible G

private lemma finite_of_compl_singleton_finite {V : Type u} (v : V)
    (h : Finite ({v}ᶜ : Set V)) : Finite V := by
  classical
  let f : V → Option ({v}ᶜ : Set V) := fun x ↦
    if hx : x = v then none else some ⟨x, hx⟩
  refine Finite.of_injective f fun a b hab ↦ ?_
  dsimp [f] at hab
  by_cases ha : a = v <;> by_cases hb : b = v
  · exact ha.trans hb.symm
  · simp [ha, hb] at hab
  · simp [ha, hb] at hab
  · simp only [ha, hb, ↓reduceDIte, Option.some.injEq] at hab
    exact congrArg Subtype.val hab

/-- Every `IsThresholdConstructible` graph has a nonempty finite vertex set. -/
theorem IsThresholdConstructible.nonempty_and_finite {V : Type u} {G : SimpleGraph V}
    (h : IsThresholdConstructible G) : Nonempty V ∧ Finite V := by
  induction h with
  | singleton => exact ⟨inferInstance, inferInstance⟩
  | @addIsolated V' _ v _ _ ih =>
    exact ⟨⟨v⟩, finite_of_compl_singleton_finite v ih.2⟩
  | @addUniversal V' _ v _ _ ih =>
    exact ⟨⟨v⟩, finite_of_compl_singleton_finite v ih.2⟩

/-- Two vertices `i, j : V` are *closed twins* in `G` if `N[i] = N[j]`. -/
def IsClosedTwins {V : Type*} (G : SimpleGraph V) (i j : V) : Prop :=
  insert i (G.neighborSet i) = insert j (G.neighborSet j)

/-- Definitional unfolding of `IsClosedTwins`. -/
theorem isClosedTwins_def {V : Type*} (G : SimpleGraph V) (i j : V) :
    IsClosedTwins G i j = (insert i (G.neighborSet i) = insert j (G.neighborSet j)) := by
  rw [IsClosedTwins]

/-- Simplification equivalence for `IsClosedTwins`. -/
@[simp]
theorem isClosedTwins_iff {V : Type*} {G : SimpleGraph V} {i j : V} :
    IsClosedTwins G i j ↔ insert i (G.neighborSet i) = insert j (G.neighborSet j) := by
  rw [isClosedTwins_def]

/-- Every vertex is a closed twin of itself. -/
theorem isClosedTwins_refl {V : Type*} (G : SimpleGraph V) (i : V) : IsClosedTwins G i i :=
  (isClosedTwins_iff).mpr rfl

/-- `IsClosedTwins` is symmetric. -/
theorem isClosedTwins_symm {V : Type*} {G : SimpleGraph V} {i j : V}
    (h : IsClosedTwins G i j) : IsClosedTwins G j i := by
  rw [isClosedTwins_iff] at h ⊢
  exact h.symm

/-- `IsClosedTwins` is transitive. -/
theorem isClosedTwins_trans {V : Type*} {G : SimpleGraph V} {i j k : V}
    (hij : IsClosedTwins G i j) (hjk : IsClosedTwins G j k) : IsClosedTwins G i k := by
  rw [isClosedTwins_iff] at hij hjk ⊢
  exact hij.trans hjk

/-- Distinct vertices `i ≠ j` are closed twins iff they are adjacent and satisfy
`N(i) \ {j} = N(j) \ {i}`. -/
theorem isClosedTwins_iff_adj_and_sdiff {V : Type*} {G : SimpleGraph V} {i j : V}
    (hij : i ≠ j) :
    IsClosedTwins G i j ↔ G.Adj i j ∧ G.neighborSet i \ {j} = G.neighborSet j \ {i} := by
  rw [isClosedTwins_iff]
  constructor
  · intro h
    have hj_mem : j ∈ insert i (G.neighborSet i) := h ▸ Set.mem_insert j _
    have hadj : G.Adj i j := by
      rcases Set.mem_insert_iff.mp hj_mem with rfl | hj
      · exact absurd rfl hij
      · exact hj
    refine ⟨hadj, ?_⟩
    ext k
    simp only [Set.mem_sdiff, Set.mem_singleton_iff, G.mem_neighborSet]
    have hmem := Set.ext_iff.mp h k
    simp only [Set.mem_insert_iff, G.mem_neighborSet] at hmem
    constructor
    · rintro ⟨hik, hkj⟩
      rcases hmem.mp (Or.inr hik) with rfl | hjk
      · exact absurd rfl hkj
      · exact ⟨hjk, fun hki ↦ by subst hki; exact G.ne_of_adj hik rfl⟩
    · rintro ⟨hjk, hki⟩
      rcases hmem.mpr (Or.inr hjk) with rfl | hik
      · exact absurd rfl hki
      · exact ⟨hik, fun hkj ↦ by subst hkj; exact G.ne_of_adj hjk rfl⟩
  · rintro ⟨hadj, hsdiff⟩
    ext k
    simp only [Set.mem_insert_iff, G.mem_neighborSet]
    have hmem := Set.ext_iff.mp hsdiff k
    simp only [Set.mem_sdiff, Set.mem_singleton_iff, G.mem_neighborSet] at hmem
    constructor
    · rintro (rfl | hik)
      · exact Or.inr hadj.symm
      · by_cases hkj : k = j
        · exact Or.inl hkj
        · exact Or.inr (hmem.mp ⟨hik, hkj⟩).1
    · rintro (rfl | hjk)
      · exact Or.inr hadj
      · by_cases hki : k = i
        · exact Or.inl hki
        · exact Or.inr (hmem.mpr ⟨hjk, hki⟩).1

/-- Two vertices `i, j` are *geometrically closed twins* at `θ` if there exist `q : ℝ²` and
`μi, μj : ℝ` with `v_j + q = μi • v_i` and `v_i + q = μj • v_j`. -/
def IsGeomClosedTwins {V : Type*} (θ : EuclideanSpace ℝ V) (i j : V) : Prop :=
  ∃ (q : EuclideanSpace ℝ (Fin 2)) (μi μj : ℝ),
    phasor (θ j) + q = μi • phasor (θ i) ∧ phasor (θ i) + q = μj • phasor (θ j)

/-- Definitional unfolding of `IsGeomClosedTwins`. -/
theorem isGeomClosedTwins_def {V : Type*} (θ : EuclideanSpace ℝ V) (i j : V) :
    IsGeomClosedTwins θ i j =
      (∃ (q : EuclideanSpace ℝ (Fin 2)) (μi μj : ℝ),
        phasor (θ j) + q = μi • phasor (θ i) ∧ phasor (θ i) + q = μj • phasor (θ j)) := by
  rw [IsGeomClosedTwins]

/-- Two vertices `i, j` are *geometrically stable closed twins* at `θ` if they are geometrically
closed twins with nonnegative multipliers `μi ≥ 0` and `μj ≥ 0`. -/
def IsGeomStableClosedTwins {V : Type*} (θ : EuclideanSpace ℝ V) (i j : V) : Prop :=
  ∃ (q : EuclideanSpace ℝ (Fin 2)) (μi μj : ℝ),
    0 ≤ μi ∧ 0 ≤ μj ∧
      phasor (θ j) + q = μi • phasor (θ i) ∧ phasor (θ i) + q = μj • phasor (θ j)

/-- Definitional unfolding of `IsGeomStableClosedTwins`. -/
theorem isGeomStableClosedTwins_def {V : Type*} (θ : EuclideanSpace ℝ V) (i j : V) :
    IsGeomStableClosedTwins θ i j =
      (∃ (q : EuclideanSpace ℝ (Fin 2)) (μi μj : ℝ),
        0 ≤ μi ∧ 0 ≤ μj ∧
          phasor (θ j) + q = μi • phasor (θ i) ∧ phasor (θ i) + q = μj • phasor (θ j)) := by
  rw [IsGeomStableClosedTwins]

/-- Simplification equivalence for `IsGeomStableClosedTwins`. -/
@[simp]
theorem isGeomStableClosedTwins_iff {V : Type*} {θ : EuclideanSpace ℝ V} {i j : V} :
    IsGeomStableClosedTwins θ i j ↔
      ∃ (q : EuclideanSpace ℝ (Fin 2)) (μi μj : ℝ),
        0 ≤ μi ∧ 0 ≤ μj ∧
          phasor (θ j) + q = μi • phasor (θ i) ∧ phasor (θ i) + q = μj • phasor (θ j) := by
  rw [isGeomStableClosedTwins_def]

/-- Geometrically stable closed twins are in particular geometrically closed twins. -/
theorem IsGeomStableClosedTwins.isGeomClosedTwins {V : Type*} {θ : EuclideanSpace ℝ V}
    {i j : V} (h : IsGeomStableClosedTwins θ i j) : IsGeomClosedTwins θ i j := by
  rw [isGeomStableClosedTwins_iff] at h
  rw [isGeomClosedTwins_def]
  rcases h with ⟨q, μi, μj, _, _, h1, h2⟩
  exact ⟨q, μi, μj, h1, h2⟩

/-- The windmill graph `W_{p, m}` obtained by gluing `m` copies of `K_p` at a single central
vertex `none : Option (Fin m × Fin (p - 1))`. When `p = 1`, `Fin 0` is empty so `W_{1, m} ≃ K₁`.
-/
def windmillGraph (p m : ℕ) : SimpleGraph (Option (Fin m × Fin (p - 1))) where
  Adj u v :=
    match u, v with
    | none, some _ => True
    | some _, none => True
    | some (l₁, j₁), some (l₂, j₂) => l₁ = l₂ ∧ j₁ ≠ j₂
    | none, none => False
  symm := ⟨fun {u v} huv ↦ by
    rcases u with _ | ⟨l₁, j₁⟩ <;> rcases v with _ | ⟨l₂, j₂⟩
    · exact huv
    · exact trivial
    · exact trivial
    · exact ⟨huv.1.symm, huv.2.symm⟩⟩
  loopless := ⟨fun u hu ↦ by cases u <;> simp_all⟩

/-- Decidable adjacency instance for `windmillGraph`. -/
instance instDecidableRelWindmillGraph (p m : ℕ) :
    DecidableRel (windmillGraph p m).Adj := fun u v ↦
  match u, v with
  | none, none => inferInstanceAs (Decidable False)
  | none, some _ => inferInstanceAs (Decidable True)
  | some _, none => inferInstanceAs (Decidable True)
  | some (l₁, j₁), some (l₂, j₂) => inferInstanceAs (Decidable (l₁ = l₂ ∧ j₁ ≠ j₂))

/-- Adjacency of the center `none` and any blade vertex `some x` in `windmillGraph p m`. -/
@[simp]
theorem windmillGraph_adj_none_some (p m : ℕ) (x : Fin m × Fin (p - 1)) :
    (windmillGraph p m).Adj none (some x) :=
  trivial

/-- Adjacency of any blade vertex `some x` and the center `none` in `windmillGraph p m`. -/
@[simp]
theorem windmillGraph_adj_some_none (p m : ℕ) (x : Fin m × Fin (p - 1)) :
    (windmillGraph p m).Adj (some x) none :=
  trivial

/-- Adjacency between two blade vertices in `windmillGraph p m`. -/
@[simp]
theorem windmillGraph_adj_some_some (p m : ℕ) (l₁ l₂ : Fin m) (j₁ j₂ : Fin (p - 1)) :
    (windmillGraph p m).Adj (some (l₁, j₁)) (some (l₂, j₂)) ↔ l₁ = l₂ ∧ j₁ ≠ j₂ :=
  Iff.rfl

/-- Every windmill graph `W_{p, m}` is connected. -/
theorem windmillGraph_connected (p m : ℕ) : (windmillGraph p m).Connected := by
  refine ⟨fun u v ↦ ?_⟩
  cases u with
  | none =>
    cases v with
    | none => exact SimpleGraph.Walk.nil.reachable
    | some y => exact (SimpleGraph.Adj.toWalk (windmillGraph_adj_none_some p m y)).reachable
  | some x =>
    cases v with
    | none => exact (SimpleGraph.Adj.toWalk (windmillGraph_adj_some_none p m x)).reachable
    | some y =>
      exact (SimpleGraph.Adj.toWalk (windmillGraph_adj_some_none p m x)).reachable.trans
        (SimpleGraph.Adj.toWalk (windmillGraph_adj_none_some p m y)).reachable

end CombinatorialPrimitives

end Papers.arxiv_2511_12646
