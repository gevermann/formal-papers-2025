module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Melvyn Tyloo, "Predicting the response of
   structurally altered and asymmetrical networks", arXiv:2506.14609 (v1),
   https://arxiv.org/abs/2506.14609, DOI: https://doi.org/10.1103/3s3d-qr4l. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.LinearAlgebra.Matrix.Trace

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Core Definitions and Exact Matrix Identities for Structurally Altered Networks

This module defines the impulse response trajectories (`impulseTrajectory`), ensemble-averaged
nodal and global squared responses (`localSquaredResponse`, `globalSquaredResponse`,
`localResponseDiff`, `globalResponseDiff`), and the three Baker–Campbell–Hausdorff (BCH)
response matrices `M₁`, `M₂`, `M₃` (`bchMat₁`, `bchMat₂`, `bchMat₃`) introduced in
Melvyn Tyloo, *Predicting the response of structurally altered and asymmetrical networks*
(`arXiv:2506.14609v1`, Eqs. (1)–(8)), and establishes their exact ODE, symmetry,
vanishing-trace (`trace_bchMat₂`, `trace_bchMat₃`), same-symmetric-part invariance
(`bchMat₁_eq_of_add_transpose_eq`), and skew-symmetric specialization (`bchMat₁_skewSymm`)
identities.
-/

open scoped Matrix

public section

noncomputable section

namespace Papers.arxiv_2506_14609

section Commutator

/-- Associative ring commutator `[X, Y] = X * Y - Y * X`. -/
def commutator {R : Type*} [Ring R] (X Y : R) : R :=
  X * Y - Y * X

@[simp]
theorem commutator_apply {R : Type*} [Ring R] (X Y : R) :
    commutator X Y = X * Y - Y * X := by
  unfold commutator; rfl

theorem commutator_def {R : Type*} [Ring R] (X Y : R) :
    commutator X Y = X * Y - Y * X := by
  unfold commutator; rfl

theorem commutator_self {R : Type*} [Ring R] (X : R) :
    commutator X X = 0 := by
  rw [commutator_apply, sub_self]

theorem commutator_antisymm {R : Type*} [Ring R] (X Y : R) :
    commutator Y X = -commutator X Y := by
  simp [commutator_apply, neg_sub]

theorem trace_commutator {V : Type*} [Fintype V] [DecidableEq V]
    {R : Type*} [CommRing R] (X Y : Matrix V V R) :
    Matrix.trace (commutator X Y) = 0 := by
  rw [commutator_apply, Matrix.trace_sub, Matrix.trace_mul_comm, sub_self]

theorem commutator_transpose {V : Type*} [Fintype V] [DecidableEq V]
    {R : Type*} [CommRing R] (X Y : Matrix V V R) :
    (commutator X Y)ᵀ = commutator Yᵀ Xᵀ := by
  simp [commutator_apply, Matrix.transpose_sub, Matrix.transpose_mul]

end Commutator

section ImpulseResponse

/-- State trajectory `x(i, t) = [exp(C * t)]_{·, i}` solving `ẋ = C x` with `x(0) = eᵢ`,
representing the response to the impulse input `η(i, t) = eᵢ δ(t)` with `x(0⁻) = 0`
(Eqs. (1)–(2) of `arXiv:2506.14609v1`). -/
def impulseTrajectory {V : Type*} [Fintype V] [DecidableEq V]
    (C : Matrix V V ℝ) (i : V) (t : ℝ) : V → ℝ :=
  fun j => NormedSpace.exp (t • C) j i

@[simp]
theorem impulseTrajectory_apply {V : Type*} [Fintype V] [DecidableEq V]
    (C : Matrix V V ℝ) (i : V) (t : ℝ) (j : V) :
    impulseTrajectory C i t j = NormedSpace.exp (t • C) j i := by
  unfold impulseTrajectory; rfl

theorem impulseTrajectory_def {V : Type*} [Fintype V] [DecidableEq V]
    (C : Matrix V V ℝ) (i : V) (t : ℝ) :
    impulseTrajectory C i t = fun j => NormedSpace.exp (t • C) j i := by
  unfold impulseTrajectory; rfl

/-- At `t = 0`, the impulse response equals the `i`-th canonical basis vector `eᵢ`. -/
@[simp]
theorem impulseTrajectory_zero {V : Type*} [Fintype V] [DecidableEq V]
    (C : Matrix V V ℝ) (i : V) :
    impulseTrajectory C i 0 = Pi.single i 1 := by
  ext j
  simp [impulseTrajectory_apply, Matrix.one_apply, Pi.single_apply, eq_comm]

/-- For every `t : ℝ`, `t ↦ impulseTrajectory C i t` satisfies `ẋ(t) = C *ᵥ x(t)`. -/
theorem impulseTrajectory_hasDerivAt {V : Type*} [Fintype V] [DecidableEq V]
    (C : Matrix V V ℝ) (i : V) (t : ℝ) :
    HasDerivAt (fun s => impulseTrajectory C i s) (C *ᵥ impulseTrajectory C i t) t := by
  open scoped Matrix.Norms.Operator in
  let colMap : Matrix V V ℝ →ₗ[ℝ] (V → ℝ) :=
    { toFun := fun M j => M j i
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hexp : HasDerivAt (fun s : ℝ => NormedSpace.exp (s • C)) (C * NormedSpace.exp (t • C)) t :=
    hasDerivAt_exp_smul_const' C t
  have hcomp := (LinearMap.toContinuousLinearMap colMap).hasFDerivAt.comp_hasDerivAt t hexp
  refine hcomp.congr_deriv ?_
  ext j
  change (C * NormedSpace.exp (t • C)) j i = (C *ᵥ impulseTrajectory C i t) j
  simp only [Matrix.mulVec, dotProduct, impulseTrajectory_apply]
  rw [Matrix.mul_apply]

/-- Uniqueness of solutions to the homogeneous linear ODE `ẋ = C *ᵥ x` with `x(0) = eᵢ`. -/
theorem eq_impulseTrajectory_of_hasDerivAt {V : Type*} [Fintype V] [DecidableEq V]
    (C : Matrix V V ℝ) (i : V)
    {x : ℝ → V → ℝ} (hx0 : x 0 = Pi.single i 1)
    (hderiv : ∀ t : ℝ, HasDerivAt x (C *ᵥ x t) t) (t : ℝ) :
    x t = impulseTrajectory C i t := by
  open scoped Matrix.Norms.Operator in
  let entryMap (j k : V) : Matrix V V ℝ →ₗ[ℝ] ℝ :=
    { toFun := fun M => M j k
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let coordMap (k : V) : (V → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun v => v k
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let y : ℝ → V → ℝ := fun s => NormedSpace.exp ((-s) • C) *ᵥ x s
  have hy_coord_deriv : ∀ (j : V) (s : ℝ), HasDerivAt (fun u : ℝ => y u j) 0 s := by
    intro j s
    have h1 : HasDerivAt (fun u : ℝ => NormedSpace.exp ((-u) • C))
        ((-1 : ℝ) • (NormedSpace.exp ((-s) • C) * C)) s := by
      have hcomp :=
        (hasDerivAt_exp_smul_const C (-s)).hasFDerivAt.comp_hasDerivAt s (hasDerivAt_neg s)
      refine hcomp.congr_deriv ?_
      simp only [ContinuousLinearMap.toSpanSingleton_apply, neg_one_smul]
      rfl
    have hsum : HasDerivAt (fun u : ℝ => ∑ k : V, NormedSpace.exp ((-u) • C) j k * x u k)
        (∑ k : V, ((((-1 : ℝ) • (NormedSpace.exp ((-s) • C) * C) : Matrix V V ℝ) j k) * x s k +
          NormedSpace.exp ((-s) • C) j k * (C *ᵥ x s) k)) s := by
      refine HasDerivAt.fun_sum fun k _ => ?_
      have hjk : HasDerivAt (fun u : ℝ => NormedSpace.exp ((-u) • C) j k)
          (((-1 : ℝ) • (NormedSpace.exp ((-s) • C) * C) : Matrix V V ℝ) j k) s :=
        (LinearMap.toContinuousLinearMap (entryMap j k)).hasFDerivAt.comp_hasDerivAt s h1
      have hxk : HasDerivAt (fun u : ℝ => x u k) ((C *ᵥ x s) k) s :=
        (LinearMap.toContinuousLinearMap (coordMap k)).hasFDerivAt.comp_hasDerivAt s (hderiv s)
      exact hjk.mul hxk
    refine hsum.congr_deriv ?_
    have hassoc :
        ∑ k : V, NormedSpace.exp ((-s) • C) j k * (C *ᵥ x s) k =
          ∑ k : V, (NormedSpace.exp ((-s) • C) * C) j k * x s k := by
      simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
      ring
    rw [Finset.sum_add_distrib, hassoc, ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun k _ => ?_
    simp
  have hy_const : y t = y 0 := by
    ext j
    have hmono : Monotone (fun s : ℝ => y s j) :=
      monotone_of_hasDerivAt_nonneg (hy_coord_deriv j) le_rfl
    have hanti : Antitone (fun s : ℝ => y s j) :=
      antitone_of_hasDerivAt_nonpos (hy_coord_deriv j) le_rfl
    rcases le_total t 0 with ht | ht
    · exact le_antisymm (hmono ht) (hanti ht)
    · exact le_antisymm (hanti ht) (hmono ht)
  have hy0 : y 0 = Pi.single i 1 := by
    ext j
    simp [y, hx0, Matrix.mulVec, dotProduct, Matrix.one_apply, Pi.single_apply, eq_comm]
  have hmul : NormedSpace.exp (t • C) *ᵥ y t = x t := by
    simp only [y, Matrix.mulVec_mulVec]
    have hexp : NormedSpace.exp (t • C) * NormedSpace.exp ((-t) • C) = 1 := by
      rw [neg_smul, Matrix.exp_neg]
      rcases Matrix.isUnit_exp (t • C) with ⟨u, hu⟩
      rw [← hu]
      exact Matrix.mul_nonsing_inv _ (Matrix.isUnit_det_of_left_inverse u.inv_mul)
    rw [hexp, Matrix.one_mulVec]
  rw [← hmul, hy_const, hy0]
  ext j
  simp [impulseTrajectory_apply, Matrix.mulVec, dotProduct, Pi.single_apply]

/-- Averaged squared response at node `j` summed over the ensemble of unit impulses `i ∈ V`
(Eq. (3) of `arXiv:2506.14609v1`). -/
def localSquaredResponse {V : Type*} [Fintype V] [DecidableEq V]
    (C : Matrix V V ℝ) (j : V) (t : ℝ) : ℝ :=
  ∑ i : V, (impulseTrajectory C i t j) ^ 2

theorem localSquaredResponse_def {V : Type*} [Fintype V] [DecidableEq V]
    (C : Matrix V V ℝ) (j : V) (t : ℝ) :
    localSquaredResponse C j t = ∑ i : V, (impulseTrajectory C i t j) ^ 2 := by
  unfold localSquaredResponse; rfl

/-- Exact matrix-exponential product identity `x_j²(t) = [exp(C t) exp(Cᵀ t)]_{jj}`
(Eq. (3) of `arXiv:2506.14609v1`). -/
theorem localSquaredResponse_eq_exp_mul_transpose {V : Type*} [Fintype V] [DecidableEq V]
    (C : Matrix V V ℝ) (j : V) (t : ℝ) :
    localSquaredResponse C j t =
      (NormedSpace.exp (t • C) * NormedSpace.exp (t • Cᵀ)) j j := by
  rw [localSquaredResponse_def, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  have htr : NormedSpace.exp (t • Cᵀ) i j = NormedSpace.exp (t • C) j i := by
    rw [← Matrix.transpose_smul, Matrix.exp_transpose, Matrix.transpose_apply]
  rw [sq, impulseTrajectory_apply, htr]

/-- Global averaged squared response summed over all network nodes `j ∈ V`
(Eq. (9) LHS of `arXiv:2506.14609v1`). -/
def globalSquaredResponse {V : Type*} [Fintype V] [DecidableEq V]
    (C : Matrix V V ℝ) (t : ℝ) : ℝ :=
  ∑ j : V, localSquaredResponse C j t

theorem globalSquaredResponse_def {V : Type*} [Fintype V] [DecidableEq V]
    (C : Matrix V V ℝ) (t : ℝ) :
    globalSquaredResponse C t = ∑ j : V, localSquaredResponse C j t := by
  unfold globalSquaredResponse; rfl

/-- Exact trace formula `∑_j x_j²(t) = Tr[exp(C t) exp(Cᵀ t)]`. -/
theorem globalSquaredResponse_eq_trace {V : Type*} [Fintype V] [DecidableEq V]
    (C : Matrix V V ℝ) (t : ℝ) :
    globalSquaredResponse C t =
      Matrix.trace (NormedSpace.exp (t • C) * NormedSpace.exp (t • Cᵀ)) := by
  rw [globalSquaredResponse_def, Matrix.trace]
  refine Finset.sum_congr rfl fun j _ => ?_
  exact localSquaredResponse_eq_exp_mul_transpose C j t

/-- For a symmetric unperturbed dynamical matrix `A`, `localSquaredResponse A j t` simplifies
to `[exp(2 t A)]_{jj}`. -/
theorem localSquaredResponse_symm_eq {V : Type*} [Fintype V] [DecidableEq V]
    {A : Matrix V V ℝ} (hA : A.IsSymm) (j : V) (t : ℝ) :
    localSquaredResponse A j t = (NormedSpace.exp ((2 * t) • A)) j j := by
  rw [localSquaredResponse_eq_exp_mul_transpose, hA.eq]
  have hexp :
      NormedSpace.exp (t • A) * NormedSpace.exp (t • A) = NormedSpace.exp ((2 * t) • A) := by
    rw [← sq, ← Matrix.exp_nsmul 2 (t • A), two_nsmul, ← two_smul ℝ, smul_smul]
  rw [hexp]

/-- For a symmetric unperturbed dynamical matrix `A`, `globalSquaredResponse A t` simplifies
to `Tr[exp(2 t A)]`. -/
theorem globalSquaredResponse_symm_eq {V : Type*} [Fintype V] [DecidableEq V]
    {A : Matrix V V ℝ} (hA : A.IsSymm) (t : ℝ) :
    globalSquaredResponse A t = Matrix.trace (NormedSpace.exp ((2 * t) • A)) := by
  rw [globalSquaredResponse_def, Matrix.trace]
  exact Finset.sum_congr rfl fun j _ => localSquaredResponse_symm_eq hA j t

/-- Difference `d_j(t) = x_j²(A + Δ, t) - x_j²(A, t)` between perturbed and unperturbed nodal
responses (caption of Fig. 2 and Fig. 3 of `arXiv:2506.14609v1`). -/
def localResponseDiff {V : Type*} [Fintype V] [DecidableEq V]
    (A Δ : Matrix V V ℝ) (j : V) (t : ℝ) : ℝ :=
  localSquaredResponse (A + Δ) j t - localSquaredResponse A j t

theorem localResponseDiff_def {V : Type*} [Fintype V] [DecidableEq V]
    (A Δ : Matrix V V ℝ) (j : V) (t : ℝ) :
    localResponseDiff A Δ j t = localSquaredResponse (A + Δ) j t - localSquaredResponse A j t := by
  unfold localResponseDiff; rfl

/-- Difference `∑_j d_j(t)` between perturbed and unperturbed global responses
(caption of Fig. 3(b) of `arXiv:2506.14609v1`). -/
def globalResponseDiff {V : Type*} [Fintype V] [DecidableEq V]
    (A Δ : Matrix V V ℝ) (t : ℝ) : ℝ :=
  globalSquaredResponse (A + Δ) t - globalSquaredResponse A t

theorem globalResponseDiff_def {V : Type*} [Fintype V] [DecidableEq V]
    (A Δ : Matrix V V ℝ) (t : ℝ) :
    globalResponseDiff A Δ t = globalSquaredResponse (A + Δ) t - globalSquaredResponse A t := by
  unfold globalResponseDiff; rfl

theorem globalResponseDiff_eq_sum_localResponseDiff {V : Type*} [Fintype V] [DecidableEq V]
    (A Δ : Matrix V V ℝ) (t : ℝ) :
    globalResponseDiff A Δ t = ∑ j : V, localResponseDiff A Δ j t := by
  simp [globalResponseDiff_def, globalSquaredResponse_def, localResponseDiff_def,
    Finset.sum_sub_distrib]

end ImpulseResponse

section BCHMatrices

/-- First BCH response matrix `M₁ = 2 A + Δ + Δᵀ` (Eq. (5) of `arXiv:2506.14609v1`). -/
def bchMat₁ {V : Type*} (A Δ : Matrix V V ℝ) : Matrix V V ℝ :=
  (2 : ℝ) • A + Δ + Δᵀ

theorem bchMat₁_def {V : Type*} (A Δ : Matrix V V ℝ) :
    bchMat₁ A Δ = (2 : ℝ) • A + Δ + Δᵀ := by
  unfold bchMat₁; rfl

/-- Second BCH response matrix `M₂ = [A, Δᵀ - Δ] + [Δ, Δᵀ]` (Eq. (6) of `arXiv:2506.14609v1`). -/
def bchMat₂ {V : Type*} [Fintype V] [DecidableEq V] (A Δ : Matrix V V ℝ) : Matrix V V ℝ :=
  commutator A (Δᵀ - Δ) + commutator Δ Δᵀ

theorem bchMat₂_def {V : Type*} [Fintype V] [DecidableEq V] (A Δ : Matrix V V ℝ) :
    bchMat₂ A Δ = commutator A (Δᵀ - Δ) + commutator Δ Δᵀ := by
  unfold bchMat₂; rfl

/-- Third BCH response matrix `M₃ = [Δ - Δᵀ, [A, Δᵀ - Δ] + [Δ, Δᵀ]]`
(Eq. (7) of `arXiv:2506.14609v1`). -/
def bchMat₃ {V : Type*} [Fintype V] [DecidableEq V] (A Δ : Matrix V V ℝ) : Matrix V V ℝ :=
  commutator (Δ - Δᵀ) (bchMat₂ A Δ)

theorem bchMat₃_def {V : Type*} [Fintype V] [DecidableEq V] (A Δ : Matrix V V ℝ) :
    bchMat₃ A Δ = commutator (Δ - Δᵀ) (bchMat₂ A Δ) := by
  unfold bchMat₃; rfl

/-- Third-order truncated BCH exponent `M₁ t + M₂ (t² / 2) + M₃ (t³ / 12)`
(Eqs. (4), (8), (9) of `arXiv:2506.14609v1`). -/
def bchExponent {V : Type*} [Fintype V] [DecidableEq V]
    (A Δ : Matrix V V ℝ) (t : ℝ) : Matrix V V ℝ :=
  t • bchMat₁ A Δ + (t ^ 2 / 2) • bchMat₂ A Δ + (t ^ 3 / 12) • bchMat₃ A Δ

theorem bchExponent_def {V : Type*} [Fintype V] [DecidableEq V]
    (A Δ : Matrix V V ℝ) (t : ℝ) :
    bchExponent A Δ t =
      t • bchMat₁ A Δ + (t ^ 2 / 2) • bchMat₂ A Δ + (t ^ 3 / 12) • bchMat₃ A Δ := by
  unfold bchExponent; rfl

/-- Exponential of the third-order truncated BCH exponent (Eq. (8) of `arXiv:2506.14609v1`). -/
def bchApproxMatrix {V : Type*} [Fintype V] [DecidableEq V]
    (A Δ : Matrix V V ℝ) (t : ℝ) : Matrix V V ℝ :=
  NormedSpace.exp (bchExponent A Δ t)

theorem bchApproxMatrix_def {V : Type*} [Fintype V] [DecidableEq V]
    (A Δ : Matrix V V ℝ) (t : ℝ) :
    bchApproxMatrix A Δ t = NormedSpace.exp (bchExponent A Δ t) := by
  unfold bchApproxMatrix; rfl

/-- Third-order BCH approximation to the nodal squared response `[exp(B(t))]_{jj}`
(Eq. (8) of `arXiv:2506.14609v1`). -/
def bchLocalApprox {V : Type*} [Fintype V] [DecidableEq V]
    (A Δ : Matrix V V ℝ) (j : V) (t : ℝ) : ℝ :=
  bchApproxMatrix A Δ t j j

theorem bchLocalApprox_def {V : Type*} [Fintype V] [DecidableEq V]
    (A Δ : Matrix V V ℝ) (j : V) (t : ℝ) :
    bchLocalApprox A Δ j t = bchApproxMatrix A Δ t j j := by
  unfold bchLocalApprox; rfl

/-- Third-order BCH approximation to the global squared response `Tr[exp(B(t))]`
(Eq. (9) of `arXiv:2506.14609v1`). -/
def bchGlobalApprox {V : Type*} [Fintype V] [DecidableEq V]
    (A Δ : Matrix V V ℝ) (t : ℝ) : ℝ :=
  Matrix.trace (bchApproxMatrix A Δ t)

theorem bchGlobalApprox_def {V : Type*} [Fintype V] [DecidableEq V]
    (A Δ : Matrix V V ℝ) (t : ℝ) :
    bchGlobalApprox A Δ t = Matrix.trace (bchApproxMatrix A Δ t) := by
  unfold bchGlobalApprox; rfl

/-- When `A` is symmetric, `M₁ = (A + Δ) + (Aᵀ + Δᵀ)`. -/
theorem bchMat₁_eq_add_transpose {V : Type*} {A : Matrix V V ℝ} (hA : A.IsSymm)
    (Δ : Matrix V V ℝ) :
    bchMat₁ A Δ = (A + Δ) + (Aᵀ + Δᵀ) := by
  rw [bchMat₁_def, hA.eq, two_smul]
  abel

/-- Commutator identity `[A + Δ, Aᵀ + Δᵀ] = [A, Δᵀ - Δ] + [Δ, Δᵀ]` for symmetric `A`
(unnumbered display after Eq. (7) of `arXiv:2506.14609v1`). -/
theorem commutator_add_transpose_eq {V : Type*} [Fintype V] [DecidableEq V]
    {A : Matrix V V ℝ} (hA : A.IsSymm) (Δ : Matrix V V ℝ) :
    commutator (A + Δ) (Aᵀ + Δᵀ) = bchMat₂ A Δ := by
  rw [bchMat₂_def, hA.eq]
  simp only [commutator_apply]
  noncomm_ring

/-- When `A` is symmetric, `M₃ = [(A + Δ) - (Aᵀ + Δᵀ), [A + Δ, Aᵀ + Δᵀ]]`. -/
theorem bchMat₃_eq_nested_commutator {V : Type*} [Fintype V] [DecidableEq V]
    {A : Matrix V V ℝ} (hA : A.IsSymm) (Δ : Matrix V V ℝ) :
    bchMat₃ A Δ = commutator ((A + Δ) - (Aᵀ + Δᵀ)) (commutator (A + Δ) (Aᵀ + Δᵀ)) := by
  rw [bchMat₃_def, commutator_add_transpose_eq hA, hA.eq]
  congr 1
  abel

/-- `M₁` is symmetric whenever `A` is symmetric. -/
theorem bchMat₁_isSymm {V : Type*} {A : Matrix V V ℝ} (hA : A.IsSymm)
    (Δ : Matrix V V ℝ) :
    (bchMat₁ A Δ).IsSymm := by
  rw [bchMat₁_def, add_assoc]
  exact (hA.smul (2 : ℝ)).add (Matrix.isSymm_add_transpose_self Δ)

/-- `M₂` is symmetric whenever `A` is symmetric. -/
theorem bchMat₂_isSymm {V : Type*} [Fintype V] [DecidableEq V]
    {A : Matrix V V ℝ} (hA : A.IsSymm) (Δ : Matrix V V ℝ) :
    (bchMat₂ A Δ).IsSymm := by
  rw [Matrix.IsSymm, bchMat₂_def, Matrix.transpose_add, commutator_transpose,
    commutator_transpose, Matrix.transpose_sub, Matrix.transpose_transpose, hA.eq]
  simp only [commutator_apply]
  noncomm_ring

/-- `M₃` is symmetric whenever `A` is symmetric (correcting the sign erratum in line 140 of
`arXiv:2506.14609v1`, which states that `M₃` is skew-symmetric). -/
theorem bchMat₃_isSymm {V : Type*} [Fintype V] [DecidableEq V]
    {A : Matrix V V ℝ} (hA : A.IsSymm) (Δ : Matrix V V ℝ) :
    (bchMat₃ A Δ).IsSymm := by
  rw [Matrix.IsSymm, bchMat₃_def, commutator_transpose, (bchMat₂_isSymm hA Δ).eq,
    Matrix.transpose_sub, Matrix.transpose_transpose]
  simp only [commutator_apply]
  noncomm_ring

/-- `M₂` has trace zero. -/
theorem trace_bchMat₂ {V : Type*} [Fintype V] [DecidableEq V] (A Δ : Matrix V V ℝ) :
    Matrix.trace (bchMat₂ A Δ) = 0 := by
  rw [bchMat₂_def, Matrix.trace_add, trace_commutator, trace_commutator, add_zero]

/-- `M₃` has trace zero. -/
theorem trace_bchMat₃ {V : Type*} [Fintype V] [DecidableEq V] (A Δ : Matrix V V ℝ) :
    Matrix.trace (bchMat₃ A Δ) = 0 := by
  rw [bchMat₃_def, trace_commutator]

/-- `M₁ * M₂` has trace zero whenever `A` is symmetric. -/
theorem trace_bchMat₁_mul_bchMat₂ {V : Type*} [Fintype V] [DecidableEq V]
    {A : Matrix V V ℝ} (hA : A.IsSymm) (Δ : Matrix V V ℝ) :
    Matrix.trace (bchMat₁ A Δ * bchMat₂ A Δ) = 0 := by
  rw [bchMat₁_eq_add_transpose hA, ← commutator_add_transpose_eq hA]
  set X : Matrix V V ℝ := A + Δ
  set Y : Matrix V V ℝ := Aᵀ + Δᵀ
  have hexp : (X + Y) * commutator X Y = X * X * Y - X * Y * X + Y * X * Y - Y * Y * X := by
    simp only [commutator_apply]
    noncomm_ring
  rw [hexp, Matrix.trace_sub, Matrix.trace_add, Matrix.trace_sub,
    Matrix.trace_mul_cycle X Y X, Matrix.trace_mul_cycle Y X Y]
  linarith

/-- `M₁ ^ 2 * M₂` has trace zero whenever `A` is symmetric. -/
theorem trace_bchMat₁_sq_mul_bchMat₂ {V : Type*} [Fintype V] [DecidableEq V]
    {A : Matrix V V ℝ} (hA : A.IsSymm) (Δ : Matrix V V ℝ) :
    Matrix.trace (bchMat₁ A Δ ^ 2 * bchMat₂ A Δ) = 0 := by
  rw [bchMat₁_eq_add_transpose hA, ← commutator_add_transpose_eq hA]
  set X : Matrix V V ℝ := A + Δ
  set Y : Matrix V V ℝ := Aᵀ + Δᵀ
  have hexp : (X + Y) ^ 2 * commutator X Y =
      X * (X * (X * Y)) - X * (X * (Y * X)) + X * (Y * (X * Y)) - X * (Y * (Y * X)) +
      Y * (X * (X * Y)) - Y * (X * (Y * X)) + Y * (Y * (X * Y)) - Y * (Y * (Y * X)) := by
    simp only [commutator_apply, sq]
    noncomm_ring
  rw [hexp]
  simp only [Matrix.trace_sub, Matrix.trace_add]
  have c1 : Matrix.trace (X * (X * (Y * X))) = Matrix.trace (X * (X * (X * Y))) := by
    calc Matrix.trace (X * (X * (Y * X)))
        = Matrix.trace ((X * X) * Y * X) := by noncomm_ring
      _ = Matrix.trace (X * (X * X) * Y) := Matrix.trace_mul_cycle (X * X) Y X
      _ = Matrix.trace (X * (X * (X * Y))) := by noncomm_ring
  have c2 : Matrix.trace (X * (Y * (Y * X))) = Matrix.trace (Y * (Y * (X * X))) := by
    calc Matrix.trace (X * (Y * (Y * X)))
        = Matrix.trace (X * (Y * Y) * X) := by noncomm_ring
      _ = Matrix.trace (X * X * (Y * Y)) := Matrix.trace_mul_cycle X (Y * Y) X
      _ = Matrix.trace ((Y * Y) * (X * X)) := Matrix.trace_mul_comm (X * X) (Y * Y)
      _ = Matrix.trace (Y * (Y * (X * X))) := by simp only [mul_assoc]
  have c3 : Matrix.trace (Y * (X * (X * Y))) = Matrix.trace (Y * (Y * (X * X))) := by
    calc Matrix.trace (Y * (X * (X * Y)))
        = Matrix.trace (Y * (X * X) * Y) := by simp only [mul_assoc]
      _ = Matrix.trace (Y * Y * (X * X)) := Matrix.trace_mul_cycle Y (X * X) Y
      _ = Matrix.trace (Y * (Y * (X * X))) := by simp only [mul_assoc]
  have c4 : Matrix.trace (Y * (X * (Y * X))) = Matrix.trace (X * (Y * (X * Y))) := by
    calc Matrix.trace (Y * (X * (Y * X)))
        = Matrix.trace (((Y * X) * Y) * X) := by simp only [mul_assoc]
      _ = Matrix.trace ((X * (Y * X)) * Y) := Matrix.trace_mul_cycle (Y * X) Y X
      _ = Matrix.trace (X * (Y * (X * Y))) := by simp only [mul_assoc]
  have c5 : Matrix.trace (Y * (Y * (X * Y))) = Matrix.trace (Y * (Y * (Y * X))) := by
    calc Matrix.trace (Y * (Y * (X * Y)))
        = Matrix.trace ((Y * Y) * X * Y) := by noncomm_ring
      _ = Matrix.trace (Y * (Y * Y) * X) := Matrix.trace_mul_cycle (Y * Y) X Y
      _ = Matrix.trace (Y * (Y * (Y * X))) := by noncomm_ring
  linarith

/-- Perturbations with the same symmetric part `Δ₁ + Δ₁ᵀ = Δ₂ + Δ₂ᵀ` share the same `M₁`. -/
theorem bchMat₁_eq_of_add_transpose_eq {V : Type*} (A : Matrix V V ℝ) {Δ₁ Δ₂ : Matrix V V ℝ}
    (h : Δ₁ + Δ₁ᵀ = Δ₂ + Δ₂ᵀ) :
    bchMat₁ A Δ₁ = bchMat₁ A Δ₂ := by
  simp only [bchMat₁_def, add_assoc, h]

/-- For a skew-symmetric structural perturbation `Δᵀ = -Δ`, `M₁(A, Δ) = 2 A = M₁(A, 0)`. -/
theorem bchMat₁_skewSymm {V : Type*} (A : Matrix V V ℝ) {Δ : Matrix V V ℝ} (hΔ : Δᵀ = -Δ) :
    bchMat₁ A Δ = (2 : ℝ) • A := by
  simp [bchMat₁_def, hΔ]

/-- For a skew-symmetric structural perturbation `Δᵀ = -Δ`, `M₂(A, Δ) = -2 • [A, Δ]`. -/
theorem bchMat₂_skewSymm {V : Type*} [Fintype V] [DecidableEq V]
    (A : Matrix V V ℝ) {Δ : Matrix V V ℝ} (hΔ : Δᵀ = -Δ) :
    bchMat₂ A Δ = (-2 : ℝ) • commutator A Δ := by
  rw [bchMat₂_def, hΔ]
  simp only [commutator_apply]
  have h1 : A * (-Δ - Δ) - (-Δ - Δ) * A + (Δ * -Δ - -Δ * Δ) =
      -(A * Δ - Δ * A) - (A * Δ - Δ * A) := by
    noncomm_ring
  rw [h1, ← neg_add', ← two_smul ℝ, neg_smul]

/-- For a skew-symmetric structural perturbation `Δᵀ = -Δ`, `M₃(A, Δ) = -4 • [Δ, [A, Δ]]`. -/
theorem bchMat₃_skewSymm {V : Type*} [Fintype V] [DecidableEq V]
    (A : Matrix V V ℝ) {Δ : Matrix V V ℝ} (hΔ : Δᵀ = -Δ) :
    bchMat₃ A Δ = (-4 : ℝ) • commutator Δ (commutator A Δ) := by
  rw [bchMat₃_def, bchMat₂_skewSymm A hΔ, hΔ]
  simp only [commutator_apply, sub_neg_eq_add, add_mul, mul_add, sub_mul, mul_sub,
    Matrix.mul_smul, Matrix.smul_mul, smul_sub]
  norm_num
  module

end BCHMatrices

end Papers.arxiv_2506_14609

end
