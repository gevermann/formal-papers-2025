module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alan Chen, Tejas Kotwal, Govind Menon,
   "Entropic Regularization in the Deep Linear Network", arXiv:2512.06137 (v1),
   https://arxiv.org/abs/2512.06137. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_06137.LocalRates
public import Papers.arxiv_2512_06137.MatrixEquilibria

import PaperLib.LinearAlgebra.Matrix.Metzler
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# Linearization and Local Convergence Rates on `𝕄_d`

Frobenius-orthogonal direct-sum splitting
`𝕄_d = T_{X_⋆} 𝒪_⋆ ⊕ span {X_⋆} ⊕ {Q S : Sᵀ = S, tr S = 0}` at any isotropic equilibrium
`X_⋆ = σ_⋆ Q` (`Q ∈ O_d`), geometric tangent-space identification
`T_{X_⋆} 𝒪_⋆ = {X_⋆ A : Aᵀ = -A}`, subspace dimension formulas, and Corollary 1.6
(`\label{cor:matrix-local-rates}`) diagonalizing the linearization of `matrixFlowRHS E N d β`
at `X_⋆` with eigenvalues `0`, `ρ_1`, and `ρ_⊥` (`arXiv:2512.06137v1`).

## Main declarations

* `Papers.«arxiv-2512.06137».skewSymmSubmodule`,
  `Papers.«arxiv-2512.06137».tracelessSymmSubmodule`,
  `Papers.«arxiv-2512.06137».orbitTangentSubspace`,
  `Papers.«arxiv-2512.06137».scalingSubspace`,
  `Papers.«arxiv-2512.06137».tracelessSymmTwistSubspace`: invariant eigenspaces of the
  linearized DLN matrix gradient flow at `X_⋆ = s • Q`.
* `Papers.«arxiv-2512.06137».mem_orbitTangentSubspace_iff_curve`: geometric identification of
  `T_{X_⋆} 𝒪_⋆` with velocity vectors of smooth curves inside `matrixEquilibriumOrbit d s`.
* `Papers.«arxiv-2512.06137».orbitTangent_inner_scaling_eq_zero`,
  `Papers.«arxiv-2512.06137».orbitTangent_inner_tracelessSymmTwist_eq_zero`,
  `Papers.«arxiv-2512.06137».scaling_inner_tracelessSymmTwist_eq_zero`,
  `Papers.«arxiv-2512.06137».sup_matrix_splitting_eq_top`: pairwise Frobenius orthogonality and
  direct-sum decomposition of `Matrix (Fin d) (Fin d) ℝ` (`\label{eq:matrix-linear-splitting}`).
* `Papers.«arxiv-2512.06137».finrank_orbitTangentSubspace`,
  `Papers.«arxiv-2512.06137».finrank_scalingSubspace`,
  `Papers.«arxiv-2512.06137».finrank_tracelessSymmTwistSubspace`: subspace dimensions
  `d * (d - 1) / 2`, `1`, and `d * (d + 1) / 2 - 1`.
* `Papers.«arxiv-2512.06137».fderiv_matrixFlowRHS_orbitTangent`,
  `Papers.«arxiv-2512.06137».fderiv_matrixFlowRHS_scaling`,
  `Papers.«arxiv-2512.06137».fderiv_matrixFlowRHS_tracelessSymmTwist`,
  `Papers.«arxiv-2512.06137».matrix_local_rates_splitting`: Corollary 1.6
  (`\label{cor:matrix-local-rates}`).

## Source correspondence

* Section 1 (`chen_kotwal_menon-v2.tex`, lines 336–366):
  - Eq. `\label{eq:tangent-orbit}`: `orbitTangentSubspace`, `mem_orbitTangentSubspace_iff_curve`.
  - Eq. `\label{eq:matrix-linear-splitting}` & Corollary 1.6 (`\label{cor:matrix-local-rates}`):
    `scalingSubspace`, `tracelessSymmTwistSubspace`, `sup_matrix_splitting_eq_top`,
    `fderiv_matrixFlowRHS_orbitTangent`, `fderiv_matrixFlowRHS_scaling`,
    `fderiv_matrixFlowRHS_tracelessSymmTwist`, `matrix_local_rates_splitting`.

## Formalization notes

None in this module.
-/

public section
noncomputable section

namespace Papers.arxiv_2512_06137

open Filter Function Matrix TopologicalSpace
open scoped BigOperators ContDiff InnerProductSpace Matrix.Norms.Frobenius Topology

/-! ### 1. Matrix Invariant Subspaces, Geometric Tangent Space, and Orthogonal Splitting -/

/-- Submodule of `d × d` real skew-symmetric matrices `{A | Aᵀ = -A}`. -/
def skewSymmSubmodule (d : ℕ) : Submodule ℝ (Matrix (Fin d) (Fin d) ℝ) where
  carrier := {A | Aᵀ = -A}
  add_mem' {A B} hA hB := by
    simp only [Set.mem_ofPred_eq] at hA hB ⊢
    rw [Matrix.transpose_add, hA, hB, neg_add]
  zero_mem' := by simp
  smul_mem' c {A} hA := by
    simp only [Set.mem_ofPred_eq] at hA ⊢
    rw [Matrix.transpose_smul, hA, smul_neg]

@[simp]
theorem mem_skewSymmSubmodule_iff (d : ℕ) (A : Matrix (Fin d) (Fin d) ℝ) :
    A ∈ skewSymmSubmodule d ↔ Aᵀ = -A := by rfl

/-- Submodule of `d × d` real traceless symmetric matrices `{S | Sᵀ = S ∧ S.trace = 0}`. -/
def tracelessSymmSubmodule (d : ℕ) : Submodule ℝ (Matrix (Fin d) (Fin d) ℝ) where
  carrier := {S | Sᵀ = S ∧ S.trace = 0}
  add_mem' {S₁ S₂} h₁ h₂ := by
    simp only [Set.mem_ofPred_eq] at h₁ h₂ ⊢
    exact ⟨by rw [Matrix.transpose_add, h₁.1, h₂.1],
      by rw [Matrix.trace_add, h₁.2, h₂.2, add_zero]⟩
  zero_mem' := by simp
  smul_mem' c {S} hS := by
    simp only [Set.mem_ofPred_eq] at hS ⊢
    exact ⟨by rw [Matrix.transpose_smul, hS.1],
      by rw [Matrix.trace_smul, hS.2, smul_zero]⟩

@[simp]
theorem mem_tracelessSymmSubmodule_iff (d : ℕ) (S : Matrix (Fin d) (Fin d) ℝ) :
    S ∈ tracelessSymmSubmodule d ↔ Sᵀ = S ∧ S.trace = 0 := by rfl

/-- Tangent space `T_{X_⋆} 𝒪_⋆ = {X_⋆ A : Aᵀ = -A}` (`\label{eq:tangent-orbit}`) to the
equilibrium orbit at `X_⋆`. -/
def orbitTangentSubspace (d : ℕ) (X : Matrix (Fin d) (Fin d) ℝ) :
    Submodule ℝ (Matrix (Fin d) (Fin d) ℝ) where
  carrier := {M | ∃ A : Matrix (Fin d) (Fin d) ℝ, Aᵀ = -A ∧ M = X * A}
  add_mem' := by
    rintro _ _ ⟨A₁, hA₁, rfl⟩ ⟨A₂, hA₂, rfl⟩
    exact ⟨A₁ + A₂, by rw [Matrix.transpose_add, hA₁, hA₂, neg_add],
      by rw [Matrix.mul_add]⟩
  zero_mem' := ⟨0, by simp, by simp⟩
  smul_mem' c := by
    rintro _ ⟨A, hA, rfl⟩
    exact ⟨c • A, by rw [Matrix.transpose_smul, hA, smul_neg], by rw [Matrix.mul_smul]⟩

@[simp]
theorem mem_orbitTangentSubspace_iff (d : ℕ) (X M : Matrix (Fin d) (Fin d) ℝ) :
    M ∈ orbitTangentSubspace d X ↔ ∃ A : Matrix (Fin d) (Fin d) ℝ, Aᵀ = -A ∧ M = X * A := by rfl

/-- Radial scaling line `span {X_⋆}`. -/
def scalingSubspace (d : ℕ) (X : Matrix (Fin d) (Fin d) ℝ) :
    Submodule ℝ (Matrix (Fin d) (Fin d) ℝ) :=
  Submodule.span ℝ {X}

@[simp]
theorem mem_scalingSubspace_iff (d : ℕ) (X M : Matrix (Fin d) (Fin d) ℝ) :
    M ∈ scalingSubspace d X ↔ ∃ c : ℝ, c • X = M :=
  Submodule.mem_span_singleton

/-- Twisted traceless symmetric subspace `{Q S : Sᵀ = S, tr S = 0}`. -/
def tracelessSymmTwistSubspace (d : ℕ) (Q : Matrix (Fin d) (Fin d) ℝ) :
    Submodule ℝ (Matrix (Fin d) (Fin d) ℝ) where
  carrier := {M | ∃ S : Matrix (Fin d) (Fin d) ℝ, Sᵀ = S ∧ S.trace = 0 ∧ M = Q * S}
  add_mem' := by
    rintro _ _ ⟨S₁, hS₁t, hS₁tr, rfl⟩ ⟨S₂, hS₂t, hS₂tr, rfl⟩
    exact ⟨S₁ + S₂, by rw [Matrix.transpose_add, hS₁t, hS₂t],
      by rw [Matrix.trace_add, hS₁tr, hS₂tr, add_zero], by rw [Matrix.mul_add]⟩
  zero_mem' := ⟨0, by simp, by simp, by simp⟩
  smul_mem' c := by
    rintro _ ⟨S, hSt, hStr, rfl⟩
    exact ⟨c • S, by rw [Matrix.transpose_smul, hSt],
      by rw [Matrix.trace_smul, hStr, smul_zero], by rw [Matrix.mul_smul]⟩

@[simp]
theorem mem_tracelessSymmTwistSubspace_iff (d : ℕ) (Q M : Matrix (Fin d) (Fin d) ℝ) :
    M ∈ tracelessSymmTwistSubspace d Q ↔
      ∃ S : Matrix (Fin d) (Fin d) ℝ, Sᵀ = S ∧ S.trace = 0 ∧ M = Q * S := by rfl

private lemma exp_smul_skew_mem_orthogonalGroup {d : ℕ}
    {A : Matrix (Fin d) (Fin d) ℝ} (hA : Aᵀ = -A) (t : ℝ) :
    NormedSpace.exp (t • A) ∈ Matrix.orthogonalGroup (Fin d) ℝ := by
  have h1 := Matrix.exp_transpose (t • A)
  have h2 := Matrix.exp_add_of_commute (-(t • A)) (t • A) (Commute.neg_left (Commute.refl _))
  rw [Matrix.mem_orthogonalGroup_iff']
  rw [Matrix.transpose_smul, hA, smul_neg] at h1
  rw [neg_add_cancel, NormedSpace.exp_zero, h1] at h2
  exact h2.symm

private lemma matrix_eq_sum_single_rates {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) :
    M = ∑ i : Fin d, ∑ j : Fin d, M i j • Matrix.single i j (1 : ℝ) := by
  ext a b
  rw [Matrix.sum_apply, Finset.sum_eq_single a]
  · rw [Matrix.sum_apply, Finset.sum_eq_single b]
    · simp
    · intro c _ hc; simp [hc]
    · intro hb; exact False.elim (hb (Finset.mem_univ b))
  · intro r _ hr; rw [Matrix.sum_apply]; exact Finset.sum_eq_zero fun c _ ↦ by simp [hr]
  · intro ha; exact False.elim (ha (Finset.mem_univ a))

private lemma hasDerivAt_of_entry_rates {d : ℕ} {M : ℝ → Matrix (Fin d) (Fin d) ℝ}
    {M' : Matrix (Fin d) (Fin d) ℝ} {t : ℝ}
    (hM : ∀ i j : Fin d, HasDerivAt (fun τ ↦ M τ i j) (M' i j) t) :
    HasDerivAt M M' t := by
  have hsum : HasDerivAt (fun τ ↦ ∑ i : Fin d, ∑ j : Fin d, M τ i j • Matrix.single i j (1 : ℝ))
      (∑ i : Fin d, ∑ j : Fin d, M' i j • Matrix.single i j (1 : ℝ)) t :=
    HasDerivAt.fun_sum fun i _ ↦ HasDerivAt.fun_sum fun j _ ↦ (hM i j).smul_const _
  exact (hsum.congr_of_eventuallyEq (Filter.Eventually.of_forall fun τ ↦
    matrix_eq_sum_single_rates (M τ))).congr_deriv (matrix_eq_sum_single_rates M').symm

private lemma hasDerivAt_entry_of_matrix {d : ℕ} {M : ℝ → Matrix (Fin d) (Fin d) ℝ}
    {M' : Matrix (Fin d) (Fin d) ℝ} {t : ℝ} (hM : HasDerivAt M M' t) (i j : Fin d) :
    HasDerivAt (fun τ ↦ M τ i j) (M' i j) t := by
  have h := (matrixEntryCLM d i j).hasFDerivAt.comp_hasDerivAt t hM
  rw [matrixEntryCLM_apply] at h
  exact h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun τ ↦
    (matrixEntryCLM_apply d i j (M τ)).symm)

private lemma hasDerivAt_exp_smul_zero {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) :
    HasDerivAt (fun t : ℝ ↦ NormedSpace.exp (t • A)) A 0 :=
  hasDerivAt_of_entry_rates fun i j ↦ Matrix.hasDerivAt_exp_smul_apply_zero A i j

private def leftMulCLM {d : ℕ} (X : Matrix (Fin d) (Fin d) ℝ) :
    Matrix (Fin d) (Fin d) ℝ →L[ℝ] Matrix (Fin d) (Fin d) ℝ :=
  ({ toFun := fun M ↦ X * M
     map_add' := fun A B ↦ Matrix.mul_add X A B
     map_smul' := fun c A ↦ Matrix.mul_smul X c A } :
    Matrix (Fin d) (Fin d) ℝ →ₗ[ℝ] Matrix (Fin d) (Fin d) ℝ).toContinuousLinearMap

private lemma leftMulCLM_apply {d : ℕ} (X M : Matrix (Fin d) (Fin d) ℝ) :
    leftMulCLM X M = X * M := by rfl

/-- Geometric characterization of `T_{X_⋆} 𝒪_⋆` (`\label{eq:tangent-orbit}`): for `s ≠ 0` and
`Q ∈ O_d`, a matrix `M` lies in `orbitTangentSubspace d (s • Q)` if and only if `M` is the
velocity `(d/dt)|_{t=0} γ(t)` of a differentiable curve `γ` in `matrixEquilibriumOrbit d s`
with `γ 0 = s • Q`. -/
theorem mem_orbitTangentSubspace_iff_curve {d : ℕ} {s : ℝ} (hs : s ≠ 0)
    {Q : Matrix (Fin d) (Fin d) ℝ} (hQ : Q ∈ Matrix.orthogonalGroup (Fin d) ℝ)
    (M : Matrix (Fin d) (Fin d) ℝ) :
    M ∈ orbitTangentSubspace d (s • Q) ↔
      ∃ γ : ℝ → Matrix (Fin d) (Fin d) ℝ,
        (∀ t : ℝ, γ t ∈ matrixEquilibriumOrbit d s) ∧ γ 0 = s • Q ∧ HasDerivAt γ M 0 := by
  constructor
  · intro hM
    rcases (mem_orbitTangentSubspace_iff d (s • Q) M).mp hM with ⟨A, hA, rfl⟩
    refine ⟨fun t ↦ (s • Q) * NormedSpace.exp (t • A), fun t ↦ ?_, by simp, ?_⟩
    · refine mem_matrixEquilibriumOrbit_iff.mpr ⟨Q * NormedSpace.exp (t • A),
        Submonoid.mul_mem _ hQ (exp_smul_skew_mem_orthogonalGroup hA t), ?_⟩
      dsimp only
      rw [Matrix.smul_mul]
    · have h := (leftMulCLM (s • Q)).hasFDerivAt.comp_hasDerivAt 0 (hasDerivAt_exp_smul_zero A)
      exact (h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦
        (leftMulCLM_apply _ _).symm)).congr_deriv (leftMulCLM_apply _ _)
  · rintro ⟨γ, hγ_mem, hγ0, hγ_deriv⟩
    let R : ℝ → Matrix (Fin d) (Fin d) ℝ := fun t ↦ s⁻¹ • γ t
    have hR_orth : ∀ t : ℝ, (R t)ᵀ * R t = 1 := fun t ↦ by
      rcases mem_matrixEquilibriumOrbit_iff.mp (hγ_mem t) with ⟨Qt, hQt, hγt⟩
      have hRt : R t = Qt := by simp [R, hγt, smul_smul, inv_mul_cancel₀ hs]
      rw [hRt]
      exact (Matrix.mem_orthogonalGroup_iff' (Fin d) ℝ).mp hQt
    have hR0 : R 0 = Q := by simp [R, hγ0, smul_smul, inv_mul_cancel₀ hs]
    have hR_deriv : HasDerivAt R (s⁻¹ • M) 0 := by
      have h := hγ_deriv.const_smul s⁻¹
      exact h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)
    have hskew_prod : (R 0)ᵀ * (s⁻¹ • M) + (s⁻¹ • M)ᵀ * R 0 = 0 := by
      ext i j
      have hconst : (fun _ : ℝ ↦ (1 : Matrix (Fin d) (Fin d) ℝ) i j) =
          fun τ ↦ ∑ k : Fin d, R τ k i * R τ k j := by
        funext τ
        have h := congrFun (congrFun (hR_orth τ) i) j
        simpa only [Matrix.mul_apply, Matrix.transpose_apply] using h.symm
      have hsum : HasDerivAt (fun τ ↦ ∑ k : Fin d, R τ k i * R τ k j)
          (∑ k : Fin d, ((s⁻¹ • M) k i * R 0 k j + R 0 k i * (s⁻¹ • M) k j)) 0 :=
        HasDerivAt.fun_sum fun k _ ↦
          (hasDerivAt_entry_of_matrix hR_deriv k i).mul (hasDerivAt_entry_of_matrix hR_deriv k j)
      have hzero := (hasDerivAt_const (0 : ℝ) ((1 : Matrix (Fin d) (Fin d) ℝ) i j)).unique
        (hsum.congr_of_eventuallyEq (Filter.Eventually.of_forall (congrFun hconst)))
      simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, Matrix.zero_apply]
      calc
        (∑ k : Fin d, R 0 k i * (s⁻¹ • M) k j) + ∑ k : Fin d, (s⁻¹ • M) k i * R 0 k j
            = ∑ k : Fin d, ((s⁻¹ • M) k i * R 0 k j + R 0 k i * (s⁻¹ • M) k j) := by
              rw [← Finset.sum_add_distrib]
              exact Finset.sum_congr rfl fun _ _ ↦ by ring
        _ = 0 := hzero.symm
    rw [hR0] at hskew_prod
    let A : Matrix (Fin d) (Fin d) ℝ := s⁻¹ • (Qᵀ * M)
    have hAt : Aᵀ = -A := by
      rw [eq_neg_iff_add_eq_zero]
      calc Aᵀ + A = (s⁻¹ • M)ᵀ * Q + Qᵀ * (s⁻¹ • M) := by
            simp only [A, Matrix.transpose_smul, Matrix.transpose_mul, Matrix.transpose_transpose,
              Matrix.mul_smul, Matrix.smul_mul]
        _ = Qᵀ * (s⁻¹ • M) + (s⁻¹ • M)ᵀ * Q := add_comm _ _
        _ = 0 := hskew_prod
    have hQorth : Q * Qᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (Fin d) ℝ).mp hQ
    refine (mem_orbitTangentSubspace_iff d (s • Q) M).mpr ⟨A, hAt, ?_⟩
    calc M = 1 * M := (Matrix.one_mul M).symm
      _ = (Q * Qᵀ) * M := by rw [hQorth]
      _ = (s⁻¹ * s) • (Q * (Qᵀ * M)) := by rw [inv_mul_cancel₀ hs, one_smul, Matrix.mul_assoc]
      _ = (s • Q) * A := by simp only [A, Matrix.smul_mul, Matrix.mul_smul, smul_smul]

private lemma trace_eq_zero_of_skew {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ} (hA : Aᵀ = -A) :
    A.trace = 0 := by
  have h1 : Aᵀ.trace = A.trace := Matrix.trace_transpose A
  rw [hA, Matrix.trace_neg] at h1
  linarith

private lemma trace_mul_eq_zero_of_skew_symm {d : ℕ} {A S : Matrix (Fin d) (Fin d) ℝ}
    (hA : Aᵀ = -A) (hS : Sᵀ = S) : (A * S).trace = 0 := by
  have h1 : (A * S).trace = ((A * S)ᵀ).trace := (Matrix.trace_transpose (A * S)).symm
  rw [Matrix.transpose_mul, hA, hS, Matrix.mul_neg, Matrix.trace_neg, Matrix.trace_mul_comm S A]
    at h1
  linarith

private lemma frobenius_inner_eq_trace {d : ℕ} (X Y : Matrix (Fin d) (Fin d) ℝ) :
    ⟪X, Y⟫_ℝ = (Xᵀ * Y).trace := by
  rw [Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
    Matrix.conjTranspose_eq_transpose_of_trivial]

/-- Pairwise Frobenius orthogonality of `T_{X_⋆} 𝒪_⋆` and `span {X_⋆}`. -/
theorem orbitTangent_inner_scaling_eq_zero {d : ℕ} {s : ℝ}
    {Q : Matrix (Fin d) (Fin d) ℝ} (hQ : Q ∈ Matrix.orthogonalGroup (Fin d) ℝ)
    {M₁ M₂ : Matrix (Fin d) (Fin d) ℝ}
    (h₁ : M₁ ∈ orbitTangentSubspace d (s • Q)) (h₂ : M₂ ∈ scalingSubspace d (s • Q)) :
    ⟪M₁, M₂⟫_ℝ = 0 := by
  rcases (mem_orbitTangentSubspace_iff d (s • Q) M₁).mp h₁ with ⟨A, hA, rfl⟩
  rcases (mem_scalingSubspace_iff d (s • Q) M₂).mp h₂ with ⟨c, rfl⟩
  have hQgram : Qᵀ * Q = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin d) ℝ).mp hQ
  rw [frobenius_inner_eq_trace]
  have hcalc : ((s • Q * A)ᵀ * (c • (s • Q))) = (c * s * s) • Aᵀ := by
    simp only [Matrix.smul_mul, Matrix.transpose_smul, Matrix.transpose_mul, Matrix.mul_smul,
      smul_smul, Matrix.mul_assoc]
    rw [hQgram, Matrix.mul_one]
  rw [hcalc, Matrix.trace_smul, hA, Matrix.trace_neg, trace_eq_zero_of_skew hA, neg_zero, smul_zero]

/-- Pairwise Frobenius orthogonality of `T_{X_⋆} 𝒪_⋆` and `{Q S : Sᵀ = S, tr S = 0}`. -/
theorem orbitTangent_inner_tracelessSymmTwist_eq_zero {d : ℕ} {s : ℝ}
    {Q : Matrix (Fin d) (Fin d) ℝ} (hQ : Q ∈ Matrix.orthogonalGroup (Fin d) ℝ)
    {M₁ M₃ : Matrix (Fin d) (Fin d) ℝ}
    (h₁ : M₁ ∈ orbitTangentSubspace d (s • Q))
    (h₃ : M₃ ∈ tracelessSymmTwistSubspace d Q) :
    ⟪M₁, M₃⟫_ℝ = 0 := by
  rcases (mem_orbitTangentSubspace_iff d (s • Q) M₁).mp h₁ with ⟨A, hA, rfl⟩
  rcases (mem_tracelessSymmTwistSubspace_iff d Q M₃).mp h₃ with ⟨S, hS, _, rfl⟩
  have hQgram : Qᵀ * Q = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin d) ℝ).mp hQ
  rw [frobenius_inner_eq_trace]
  have hcalc : (s • Q * A)ᵀ * (Q * S) = (-s) • (A * S) := by
    simp only [Matrix.smul_mul, Matrix.transpose_smul, Matrix.transpose_mul, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Qᵀ Q, hQgram, Matrix.one_mul, hA, Matrix.neg_mul, smul_neg, neg_smul]
  rw [hcalc, Matrix.trace_smul, trace_mul_eq_zero_of_skew_symm hA hS, smul_zero]

/-- Pairwise Frobenius orthogonality of `span {X_⋆}` and `{Q S : Sᵀ = S, tr S = 0}`. -/
theorem scaling_inner_tracelessSymmTwist_eq_zero {d : ℕ} {s : ℝ}
    {Q : Matrix (Fin d) (Fin d) ℝ} (hQ : Q ∈ Matrix.orthogonalGroup (Fin d) ℝ)
    {M₂ M₃ : Matrix (Fin d) (Fin d) ℝ}
    (h₂ : M₂ ∈ scalingSubspace d (s • Q))
    (h₃ : M₃ ∈ tracelessSymmTwistSubspace d Q) :
    ⟪M₂, M₃⟫_ℝ = 0 := by
  rcases (mem_scalingSubspace_iff d (s • Q) M₂).mp h₂ with ⟨c, rfl⟩
  rcases (mem_tracelessSymmTwistSubspace_iff d Q M₃).mp h₃ with ⟨S, _, hStr, rfl⟩
  have hQgram : Qᵀ * Q = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin d) ℝ).mp hQ
  rw [frobenius_inner_eq_trace]
  have hcalc : (c • (s • Q))ᵀ * (Q * S) = (c * s) • S := by
    simp only [Matrix.transpose_smul, Matrix.smul_mul, smul_smul, ← Matrix.mul_assoc, hQgram,
      Matrix.one_mul]
  rw [hcalc, Matrix.trace_smul, hStr, smul_zero]

/-- Disjointness `T_{X_⋆} 𝒪_⋆ ⊓ span {X_⋆} = ⊥`. -/
theorem disjoint_orbitTangent_scaling {d : ℕ} {s : ℝ}
    {Q : Matrix (Fin d) (Fin d) ℝ} (hQ : Q ∈ Matrix.orthogonalGroup (Fin d) ℝ) :
    Disjoint (orbitTangentSubspace d (s • Q)) (scalingSubspace d (s • Q)) := by
  rw [disjoint_iff, Submodule.eq_bot_iff]
  intro M hM
  rw [Submodule.mem_inf] at hM
  exact inner_self_eq_zero.mp (orbitTangent_inner_scaling_eq_zero hQ hM.1 hM.2)

/-- Disjointness `(T_{X_⋆} 𝒪_⋆ ⊔ span {X_⋆}) ⊓ {Q S : Sᵀ = S, tr S = 0} = ⊥`. -/
theorem disjoint_sup_orbitTangent_scaling_tracelessSymmTwist {d : ℕ} {s : ℝ}
    {Q : Matrix (Fin d) (Fin d) ℝ} (hQ : Q ∈ Matrix.orthogonalGroup (Fin d) ℝ) :
    Disjoint (orbitTangentSubspace d (s • Q) ⊔ scalingSubspace d (s • Q))
      (tracelessSymmTwistSubspace d Q) := by
  rw [disjoint_iff, Submodule.eq_bot_iff]
  intro M hM
  rw [Submodule.mem_inf, Submodule.mem_sup] at hM
  rcases hM with ⟨⟨M₁, h₁, M₂, h₂, rfl⟩, h₃⟩
  have horth : ⟪M₁ + M₂, M₁ + M₂⟫_ℝ = 0 := by
    have h13 : ⟪M₁, M₁ + M₂⟫_ℝ = 0 := orbitTangent_inner_tracelessSymmTwist_eq_zero hQ h₁ h₃
    have h23 : ⟪M₂, M₁ + M₂⟫_ℝ = 0 := scaling_inner_tracelessSymmTwist_eq_zero hQ h₂ h₃
    rw [inner_add_left, h13, h23, add_zero]
  exact inner_self_eq_zero.mp horth

/-- Orthogonal direct-sum spanning (`\label{eq:matrix-linear-splitting}`):
`𝕄_d = T_{X_⋆} 𝒪_⋆ ⊔ span {X_⋆} ⊔ {Q S : Sᵀ = S, tr S = 0}` for `1 ≤ d`, `s ≠ 0`, `Q ∈ O_d`. -/
theorem sup_matrix_splitting_eq_top {d : ℕ} (hd : 1 ≤ d) {s : ℝ} (hs : s ≠ 0)
    {Q : Matrix (Fin d) (Fin d) ℝ} (hQ : Q ∈ Matrix.orthogonalGroup (Fin d) ℝ) :
    orbitTangentSubspace d (s • Q) ⊔ scalingSubspace d (s • Q) ⊔
        tracelessSymmTwistSubspace d Q = ⊤ := by
  have hd_ne : (d : ℝ) ≠ 0 := (Nat.cast_pos.mpr (by omega) : 0 < (d : ℝ)).ne'
  have hQorth : Q * Qᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (Fin d) ℝ).mp hQ
  rw [Submodule.eq_top_iff']
  intro M
  let B : Matrix (Fin d) (Fin d) ℝ := Qᵀ * M
  let Bskew : Matrix (Fin d) (Fin d) ℝ := (1 / 2 : ℝ) • (B - Bᵀ)
  let Bsymm : Matrix (Fin d) (Fin d) ℝ := (1 / 2 : ℝ) • (B + Bᵀ)
  let α : ℝ := Bsymm.trace / (d : ℝ)
  let A : Matrix (Fin d) (Fin d) ℝ := s⁻¹ • Bskew
  let S : Matrix (Fin d) (Fin d) ℝ := Bsymm - α • (1 : Matrix (Fin d) (Fin d) ℝ)
  have hA : Aᵀ = -A := by
    simp only [A, Bskew, Matrix.transpose_smul, Matrix.transpose_sub, Matrix.transpose_transpose]
    rw [← neg_sub, smul_neg, smul_neg]
  have hSt : Sᵀ = S := by
    simp only [S, Bsymm, Matrix.transpose_sub, Matrix.transpose_smul, Matrix.transpose_add,
      Matrix.transpose_transpose, Matrix.transpose_one, add_comm]
  have hStr : S.trace = 0 := by
    simp only [S, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin,
      smul_eq_mul, α]
    field_simp [hd_ne]
    ring
  have hM₁ : (s • Q) * A ∈ orbitTangentSubspace d (s • Q) :=
    (mem_orbitTangentSubspace_iff d (s • Q) _).mpr ⟨A, hA, rfl⟩
  have hM₂ : (α / s) • (s • Q) ∈ scalingSubspace d (s • Q) :=
    (mem_scalingSubspace_iff d (s • Q) _).mpr ⟨α / s, rfl⟩
  have hM₃ : Q * S ∈ tracelessSymmTwistSubspace d Q :=
    (mem_tracelessSymmTwistSubspace_iff d Q _).mpr ⟨S, hSt, hStr, rfl⟩
  have hsum : (s • Q) * A + (α / s) • (s • Q) + Q * S = M := by
    have hB : Bskew + Bsymm = B := by
      simp only [Bskew, Bsymm, ← smul_add]
      ext i j
      simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.transpose_apply,
        smul_eq_mul]
      ring
    have h1 : (s • Q) * A = Q * Bskew := by
      simp only [A, Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ hs, one_smul]
    have h2 : (α / s) • (s • Q) = α • Q := by
      rw [smul_smul, div_mul_cancel₀ α hs]
    have h3 : Q * S = Q * Bsymm - α • Q := by
      simp only [S, Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one]
    rw [h1, h2, h3]
    calc
      Q * Bskew + α • Q + (Q * Bsymm - α • Q) = Q * (Bskew + Bsymm) := by
        rw [Matrix.mul_add]; abel
      _ = (Q * Qᵀ) * M := by rw [hB, Matrix.mul_assoc]
      _ = M := by rw [hQorth, Matrix.one_mul]
  rw [← hsum]
  exact Submodule.add_mem _ (Submodule.add_mem _ (Submodule.mem_sup_left
    (Submodule.mem_sup_left hM₁)) (Submodule.mem_sup_left (Submodule.mem_sup_right hM₂)))
    (Submodule.mem_sup_right hM₃)

/-! ### 2. Dimension Formulas for the Three Subspaces -/

private lemma card_upperTri_lt (d : ℕ) :
    Fintype.card {p : Fin d × Fin d // p.1 < p.2} = d * (d - 1) / 2 := by
  let sLt : Finset (Fin d × Fin d) := Finset.univ.filter fun p ↦ p.1 < p.2
  let sGt : Finset (Fin d × Fin d) := Finset.univ.filter fun p ↦ p.2 < p.1
  let sEq : Finset (Fin d × Fin d) := Finset.univ.filter fun p ↦ p.1 = p.2
  have hcard_lt : Fintype.card {p : Fin d × Fin d // p.1 < p.2} = sLt.card := by
    rw [Fintype.card_subtype]
  have hswap : sGt.card = sLt.card := by
    refine Finset.card_bij (fun p _ ↦ (p.2, p.1)) (fun p hp ↦ ?_) (fun p₁ _ p₂ _ h ↦ ?_)
      (fun p hp ↦ ?_)
    · simp only [sGt, Finset.mem_filter, Finset.mem_univ, true_and] at hp
      simp [sLt, hp]
    · exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
    · simp only [sLt, Finset.mem_filter, Finset.mem_univ, true_and] at hp
      exact ⟨(p.2, p.1), by simp [sGt, hp], rfl⟩
  have hdiag : sEq.card = d := by
    refine (Finset.card_bij (fun p _ ↦ p.1) (fun _ _ ↦ Finset.mem_univ _)
      (fun p₁ hp₁ p₂ hp₂ h ↦ ?_) (fun i _ ↦ ⟨(i, i), by simp [sEq], rfl⟩)).trans
      (by simp)
    simp only [sEq, Finset.mem_filter, Finset.mem_univ, true_and] at hp₁ hp₂
    exact Prod.ext h (hp₁.symm.trans (h.trans hp₂))
  have hunion : sLt ∪ sGt ∪ sEq = Finset.univ := by
    ext p
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, sLt, sGt, sEq]
    rcases lt_trichotomy p.1 p.2 with h | h | h <;> simp [h]
  have hd12 : Disjoint sLt sGt := Finset.disjoint_left.mpr fun p h1 h2 ↦ by
    simp only [sLt, sGt, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    exact lt_asymm h1 h2
  have hd123 : Disjoint (sLt ∪ sGt) sEq := Finset.disjoint_left.mpr fun p h1 h2 ↦ by
    simp only [Finset.mem_union, sLt, sGt, sEq, Finset.mem_filter, Finset.mem_univ,
      true_and] at h1 h2
    rcases h1 with h1 | h1
    · exact h1.ne h2
    · exact h1.ne' h2
  have hsum : sLt.card + sGt.card + sEq.card = d * d := by
    rw [← Finset.card_union_of_disjoint hd12, ← Finset.card_union_of_disjoint hd123, hunion,
      Finset.card_univ, Fintype.card_prod, Fintype.card_fin]
  rw [hswap, hdiag] at hsum
  rw [hcard_lt]
  rcases d with _ | k
  · omega
  · have hmul : (k + 1) * (k + 1 - 1) = 2 * sLt.card := by
      have h1 : (k + 1) * (k + 1) = (k + 1) * k + (k + 1) := by ring
      have h2 : k + 1 - 1 = k := Nat.add_sub_cancel k 1
      rw [h2]
      omega
    omega

/-- Dimension of skew-symmetric matrices `finrank ℝ (skewSymmSubmodule d) = d * (d - 1) / 2`. -/
theorem finrank_skewSymmSubmodule (d : ℕ) :
    Module.finrank ℝ (skewSymmSubmodule d) = d * (d - 1) / 2 := by
  let ι := {p : Fin d × Fin d // p.1 < p.2}
  let toFun : skewSymmSubmodule d → (ι → ℝ) := fun A p ↦ A.1 p.1.1 p.1.2
  let invFun : (ι → ℝ) → skewSymmSubmodule d := fun c ↦
    ⟨Matrix.of fun i j ↦
      if h : i < j then c ⟨(i, j), h⟩
      else if h' : j < i then -c ⟨(j, i), h'⟩ else 0, by
      rw [mem_skewSymmSubmodule_iff]
      ext i j
      rw [Matrix.transpose_apply, Matrix.neg_apply, Matrix.of_apply, Matrix.of_apply]
      rcases lt_trichotomy i j with hij | rfl | hij
      · simp [hij, hij.not_gt]
      · simp
      · simp [hij, hij.not_gt]⟩
  let e : skewSymmSubmodule d ≃ₗ[ℝ] (ι → ℝ) :=
    { toFun := toFun
      invFun := invFun
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      left_inv := fun ⟨A, hA⟩ ↦ by
        ext i j
        simp only [invFun, toFun, Matrix.of_apply]
        have hA_ent : ∀ a b : Fin d, A b a = -A a b := fun a b ↦ by
          have h := congrFun (congrFun ((mem_skewSymmSubmodule_iff d A).mp hA) a) b
          simpa using h
        rcases lt_trichotomy i j with hij | rfl | hij
        · simp [hij]
        · simp only [lt_self_iff_false, ↓reduceDIte]
          have hdiag := hA_ent i i
          linarith
        · simp [hij, hij.not_gt, hA_ent i j]
      right_inv := fun c ↦ by
        ext ⟨⟨i, j⟩, hij⟩
        simp [invFun, toFun, hij] }
  rw [LinearEquiv.finrank_eq e, Module.finrank_pi, card_upperTri_lt]

/-- Dimension `dim (T_{X_⋆} 𝒪_⋆) = d * (d - 1) / 2` for `s ≠ 0` and `Q ∈ O_d`. -/
theorem finrank_orbitTangentSubspace {d : ℕ} {s : ℝ} (hs : s ≠ 0)
    {Q : Matrix (Fin d) (Fin d) ℝ} (hQ : Q ∈ Matrix.orthogonalGroup (Fin d) ℝ) :
    Module.finrank ℝ (orbitTangentSubspace d (s • Q)) = d * (d - 1) / 2 := by
  have hQgram : Qᵀ * Q = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin d) ℝ).mp hQ
  have hQorth : Q * Qᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (Fin d) ℝ).mp hQ
  let e : skewSymmSubmodule d ≃ₗ[ℝ] orbitTangentSubspace d (s • Q) :=
    { toFun := fun ⟨A, hA⟩ ↦
        ⟨(s • Q) * A, (mem_orbitTangentSubspace_iff d (s • Q) _).mpr ⟨A, hA, rfl⟩⟩
      invFun := fun ⟨M, hM⟩ ↦
        ⟨s⁻¹ • (Qᵀ * M), by
          rcases (mem_orbitTangentSubspace_iff d (s • Q) M).mp hM with ⟨A, hA, rfl⟩
          have hsimp : s⁻¹ • (Qᵀ * ((s • Q) * A)) = A := by
            simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ hs, one_smul,
              ← Matrix.mul_assoc, hQgram, Matrix.one_mul]
          rwa [mem_skewSymmSubmodule_iff, hsimp]⟩
      map_add' := fun _ _ ↦ by ext; simp [mul_add]
      map_smul' := fun _ _ ↦ by ext; simp
      left_inv := fun ⟨A, _⟩ ↦ by
        ext i j
        simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ hs, one_smul,
          ← Matrix.mul_assoc, hQgram, Matrix.one_mul]
      right_inv := fun ⟨M, _⟩ ↦ by
        ext i j
        simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ hs, one_smul,
          ← Matrix.mul_assoc, hQorth, Matrix.one_mul] }
  rw [← LinearEquiv.finrank_eq e, finrank_skewSymmSubmodule]

/-- Dimension `dim (span {X_⋆}) = 1` for `1 ≤ d`, `s ≠ 0`, `Q ∈ O_d`. -/
theorem finrank_scalingSubspace {d : ℕ} (hd : 1 ≤ d) {s : ℝ} (hs : s ≠ 0)
    {Q : Matrix (Fin d) (Fin d) ℝ} (hQ : Q ∈ Matrix.orthogonalGroup (Fin d) ℝ) :
    Module.finrank ℝ (scalingSubspace d (s • Q)) = 1 := by
  have hne : s • Q ≠ 0 := by
    intro h0
    have hmul := congrArg (fun M ↦ Qᵀ * M) h0
    rw [Matrix.mul_zero, Matrix.mul_smul,
      (Matrix.mem_orthogonalGroup_iff' (Fin d) ℝ).mp hQ] at hmul
    have hent := congrFun (congrFun hmul ⟨0, hd⟩) ⟨0, hd⟩
    simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one,
      Matrix.zero_apply] at hent
    exact hs hent
  exact finrank_span_singleton hne

/-- Dimension `dim {Q S : Sᵀ = S, tr S = 0} = d * (d + 1) / 2 - 1` for `1 ≤ d`, `s ≠ 0`,
`Q ∈ O_d`. -/
theorem finrank_tracelessSymmTwistSubspace {d : ℕ} (hd : 1 ≤ d) {s : ℝ} (hs : s ≠ 0)
    {Q : Matrix (Fin d) (Fin d) ℝ} (hQ : Q ∈ Matrix.orthogonalGroup (Fin d) ℝ) :
    Module.finrank ℝ (tracelessSymmTwistSubspace d Q) = d * (d + 1) / 2 - 1 := by
  let W₁ := orbitTangentSubspace d (s • Q)
  let W₂ := scalingSubspace d (s • Q)
  let W₃ := tracelessSymmTwistSubspace d Q
  have hd12 := Submodule.finrank_sup_add_finrank_inf_eq W₁ W₂
  rw [(disjoint_orbitTangent_scaling hQ).eq_bot, finrank_bot, add_zero] at hd12
  have hd123 := Submodule.finrank_sup_add_finrank_inf_eq (W₁ ⊔ W₂) W₃
  rw [(disjoint_sup_orbitTangent_scaling_tracelessSymmTwist hQ).eq_bot, finrank_bot, add_zero,
    sup_matrix_splitting_eq_top hd hs hQ, finrank_top, Module.finrank_matrix, Fintype.card_fin,
    Module.finrank_self, mul_one, hd12, finrank_orbitTangentSubspace hs hQ,
    finrank_scalingSubspace hd hs hQ] at hd123
  have h2div : 2 * (d * (d - 1) / 2) = d * (d - 1) := by
    have hev : Even (d * (d - 1)) := Nat.even_mul_pred_self d
    rcases hev with ⟨m, hm⟩
    have hmul : d * (d - 1) = 2 * m := by omega
    omega
  have h2div2 : 2 * (d * (d + 1) / 2) = d * (d + 1) := by
    have hev : Even ((d + 1) * ((d + 1) - 1)) := Nat.even_mul_pred_self (d + 1)
    rcases hev with ⟨m, hm⟩
    have hmul : d * (d + 1) = 2 * m := by
      have hsub : d + 1 - 1 = d := Nat.add_sub_cancel d 1
      rw [hsub, mul_comm] at hm
      omega
    omega
  have hpos : 2 ≤ d * (d + 1) := by nlinarith
  have hsq : d * (d - 1) + d * (d + 1) = 2 * (d * d) := by
    rcases d with _ | k
    · omega
    · simp only [Nat.add_sub_cancel]; ring
  change Module.finrank ℝ W₃ = d * (d + 1) / 2 - 1
  omega

/-! ### 3. Linearization of `matrixFlowRHS` at Isotropic Equilibria (Corollary 1.6) -/

private lemma matrixFlowRHS_eq_zero_on_orbit {E : SpectralEnergy} {N d : ℕ} (hN : 1 ≤ N)
    (hd : 1 ≤ d) {β s : ℝ} (hβ : 0 < β) (hs : 0 < s) (hsol : IsBalanceSolution E N d β s)
    (hg_diff : Differentiable ℝ E.g) (hf_c1 : ContDiffOn ℝ 1 E.f (Set.Ioi 0))
    {Q : Matrix (Fin d) (Fin d) ℝ} (hQ : Q ∈ Matrix.orthogonalGroup (Fin d) ℝ) :
    matrixFlowRHS E N d β (s • Q) = 0 := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hf_diffAt : ∀ k : Fin d, DifferentiableAt ℝ E.f (vecDiag d s k) := fun k ↦
    (hf_c1.contDiffAt (isOpen_Ioi.mem_nhds (by simpa using hs))).differentiableAt (by norm_num)
  have hcham0 : chamberFlowVec E N d β (vecDiag d s) = 0 := by
    ext i
    rw [Pi.zero_apply, chamberFlowVec_apply, chamberFlowRHS_eq_zero_iff_partial_eq_zero hN β
      (fun _ ↦ by simpa using hs) i,
      partial_freeEnergyChamber_eq hN β (fun _ ↦ by simpa using hs) (hg_diff _) hf_diffAt i]
    simp only [vecDiag_apply, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, Finset.card_erase_of_mem (Finset.mem_univ i), Nat.cast_sub hd,
      Nat.cast_one, rN_self]
    rw [(isBalanceSolution_iff E N d β s).mp hsol]
    field_simp [hβ.ne', hs.ne', hN0]
    ring
  have hsvd : s • Q = (1 : Matrix (Fin d) (Fin d) ℝ) * Matrix.diagonal (vecDiag d s) * Q := by
    rw [Matrix.one_mul]
    ext i j
    rw [Matrix.smul_apply, smul_eq_mul, Matrix.diagonal_mul, vecDiag_apply]
  have hQt : Qᵀ ∈ Matrix.orthogonalGroup (Fin d) ℝ := by
    rw [Matrix.mem_orthogonalGroup_iff]
    simpa only [Matrix.transpose_transpose] using (Matrix.mem_orthogonalGroup_iff' (Fin d) ℝ).mp hQ
  have hflow := matrixFlowRHS_svd_eq hN β hg_diff hf_c1 (Submonoid.one_mem _) hQt
    (fun _ ↦ by simpa using hs : ∀ i, 0 < vecDiag d s i)
  rw [Matrix.transpose_transpose, ← hsvd, hcham0] at hflow
  simpa using hflow

private lemma isUnit_det_smul_orthogonal {d : ℕ} {s : ℝ} (hs : s ≠ 0)
    {Q : Matrix (Fin d) (Fin d) ℝ} (hQ : Q ∈ Matrix.orthogonalGroup (Fin d) ℝ) :
    IsUnit (s • Q).det := by
  have hQdet : IsUnit Q.det := by
    have h := congrArg Matrix.det ((Matrix.mem_orthogonalGroup_iff (Fin d) ℝ).mp hQ)
    rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at h
    exact isUnit_iff_exists_inv.mpr ⟨Q.det, h⟩
  rw [Matrix.det_smul, Fintype.card_fin]
  exact (isUnit_iff_ne_zero.mpr (pow_ne_zero d hs)).mul hQdet

/-- Corollary 1.6 (`\label{cor:matrix-local-rates}`, part 1): at any isotropic equilibrium
`X_⋆ = s • Q`, `fderiv ℝ (matrixFlowRHS E N d β) X_⋆` vanishes on `T_{X_⋆} 𝒪_⋆`. -/
theorem fderiv_matrixFlowRHS_orbitTangent {E : SpectralEnergy} {N d : ℕ} (hN : 1 ≤ N)
    (hd : 1 ≤ d) {β s : ℝ} (hβ : 0 < β) (hs : 0 < s) (hsol : IsBalanceSolution E N d β s)
    (hg_c2 : ContDiff ℝ 2 E.g) (hf_c2 : ContDiffOn ℝ 2 E.f (Set.Ioi 0))
    {Q : Matrix (Fin d) (Fin d) ℝ} (hQ : Q ∈ Matrix.orthogonalGroup (Fin d) ℝ)
    {M : Matrix (Fin d) (Fin d) ℝ} (hM : M ∈ orbitTangentSubspace d (s • Q)) :
    fderiv ℝ (matrixFlowRHS E N d β) (s • Q) M = 0 := by
  rcases (mem_orbitTangentSubspace_iff d (s • Q) M).mp hM with ⟨A, hA, rfl⟩
  have hg_diff : Differentiable ℝ E.g := hg_c2.differentiable (by norm_num)
  have hf_c1 : ContDiffOn ℝ 1 E.f (Set.Ioi 0) := hf_c2.of_le (by norm_num : (1 : ℕ∞ω) ≤ 2)
  have hF_diff : DifferentiableAt ℝ (matrixFlowRHS E N d β) (s • Q) :=
    differentiableAt_matrixFlowRHS_of_c2 hN β hg_c2 hf_c2 (isUnit_det_smul_orthogonal hs.ne' hQ)
  let γ : ℝ → Matrix (Fin d) (Fin d) ℝ := fun t ↦ (s • Q) * NormedSpace.exp (t • A)
  have hγ : HasDerivAt γ ((s • Q) * A) 0 := by
    have h := (leftMulCLM (s • Q)).hasFDerivAt.comp_hasDerivAt 0 (hasDerivAt_exp_smul_zero A)
    exact (h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦
      (leftMulCLM_apply _ _).symm)).congr_deriv (leftMulCLM_apply _ _)
  have hγ0 : γ 0 = s • Q := by simp [γ]
  have hcomp : HasDerivAt (fun t ↦ matrixFlowRHS E N d β (γ t))
      (fderiv ℝ (matrixFlowRHS E N d β) (s • Q) ((s • Q) * A)) 0 := by
    have hf0 : HasFDerivAt (matrixFlowRHS E N d β)
        (fderiv ℝ (matrixFlowRHS E N d β) (s • Q)) (γ 0) := hγ0.symm ▸ hF_diff.hasFDerivAt
    exact (hf0.comp_hasDerivAt 0 hγ).congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)
  have hconst : (fun t ↦ matrixFlowRHS E N d β (γ t)) = fun _ ↦ 0 := by
    funext t
    have hQt : Q * NormedSpace.exp (t • A) ∈ Matrix.orthogonalGroup (Fin d) ℝ :=
      Submonoid.mul_mem _ hQ (exp_smul_skew_mem_orthogonalGroup hA t)
    have hγt : γ t = s • (Q * NormedSpace.exp (t • A)) := by simp only [γ, Matrix.smul_mul]
    rw [hγt]
    exact matrixFlowRHS_eq_zero_on_orbit hN hd hβ hs hsol hg_diff hf_c1 hQt
  rw [hconst] at hcomp
  exact hcomp.unique (hasDerivAt_const (0 : ℝ) 0)

/-- Corollary 1.6 (`\label{cor:matrix-local-rates}`, part 2): at any isotropic equilibrium
`X_⋆ = s • Q`, `fderiv ℝ (matrixFlowRHS E N d β) X_⋆` acts as `rhoOne E N d β s` on
`span {X_⋆}`. -/
theorem fderiv_matrixFlowRHS_scaling {E : SpectralEnergy} {N d : ℕ} (hN : 1 ≤ N) (hd : 1 ≤ d)
    {β s : ℝ} (hβ : 0 < β) (hs : 0 < s) (hsol : IsBalanceSolution E N d β s)
    (hg_c2 : ContDiff ℝ 2 E.g) (hf_c2 : ContDiffOn ℝ 2 E.f (Set.Ioi 0))
    {Q : Matrix (Fin d) (Fin d) ℝ} (hQ : Q ∈ Matrix.orthogonalGroup (Fin d) ℝ)
    {M : Matrix (Fin d) (Fin d) ℝ} (hM : M ∈ scalingSubspace d (s • Q)) :
    fderiv ℝ (matrixFlowRHS E N d β) (s • Q) M = rhoOne E N d β s • M := by
  rcases (mem_scalingSubspace_iff d (s • Q) M).mp hM with ⟨c, rfl⟩
  rw [map_smul, smul_comm]
  congr 1
  have hg_diff : Differentiable ℝ E.g := hg_c2.differentiable (by norm_num)
  have hf_c1 : ContDiffOn ℝ 1 E.f (Set.Ioi 0) := hf_c2.of_le (by norm_num : (1 : ℕ∞ω) ≤ 2)
  have hF_diff : DifferentiableAt ℝ (matrixFlowRHS E N d β) (s • Q) :=
    differentiableAt_matrixFlowRHS_of_c2 hN β hg_c2 hf_c2 (isUnit_det_smul_orthogonal hs.ne' hQ)
  let σ : ℝ → Fin d → ℝ := fun t ↦ vecDiag d ((1 + t) * s)
  let diagTwistLM : (Fin d → ℝ) →ₗ[ℝ] Matrix (Fin d) (Fin d) ℝ :=
    { toFun := fun v ↦ Matrix.diagonal v * Q
      map_add' := fun u v ↦ by
        rw [show Matrix.diagonal (u + v) = Matrix.diagonal u + Matrix.diagonal v from
          (Matrix.diagonal_add u v).symm, Matrix.add_mul]
      map_smul' := fun r u ↦ by
        rw [show Matrix.diagonal (r • u) = r • Matrix.diagonal u by simp [Matrix.diagonal_smul],
          Matrix.smul_mul]; rfl }
  let diagTwistCLM : (Fin d → ℝ) →L[ℝ] Matrix (Fin d) (Fin d) ℝ :=
    diagTwistLM.toContinuousLinearMap
  let γ : ℝ → Matrix (Fin d) (Fin d) ℝ := fun t ↦ diagTwistCLM (σ t)
  have hσ_deriv : HasDerivAt σ (s • vecDiag d 1) 0 := by
    have hfun : σ = fun t ↦ vecDiag d s + t • (s • vecDiag d 1) := by
      funext t; ext i; simp [σ, vecDiag_apply]; ring
    rw [hfun]
    have h := (hasDerivAt_id (0 : ℝ)).smul_const (s • vecDiag d 1)
    simpa using h.const_add (vecDiag d s)
  have hγ : HasDerivAt γ (s • Q) 0 := by
    have hcomp := diagTwistCLM.hasFDerivAt.comp_hasDerivAt 0 hσ_deriv
    refine (hcomp.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)).congr_deriv ?_
    ext i j
    simp only [diagTwistCLM, diagTwistLM, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk,
      AddHom.coe_mk, Matrix.smul_apply, Pi.smul_apply, smul_eq_mul, Matrix.diagonal_mul,
      vecDiag_apply, mul_one]
  have hγ0 : γ 0 = s • Q := by
    ext i j
    simp [γ, diagTwistCLM, diagTwistLM, σ, Matrix.diagonal_mul, vecDiag_apply]
  have hLHS : HasDerivAt (fun t ↦ matrixFlowRHS E N d β (γ t))
      (fderiv ℝ (matrixFlowRHS E N d β) (s • Q) (s • Q)) 0 := by
    have hf0 : HasFDerivAt (matrixFlowRHS E N d β)
        (fderiv ℝ (matrixFlowRHS E N d β) (s • Q)) (γ 0) := hγ0.symm ▸ hF_diff.hasFDerivAt
    exact (hf0.comp_hasDerivAt 0 hγ).congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)
  have hcham_fderiv := hasFDerivAt_chamberFlowVec_vecDiag hN hd hβ hs hsol hg_c2 hf_c2
  have hσ0 : σ 0 = vecDiag d s := by ext i; simp [σ]
  have hcham_deriv : HasDerivAt (fun t ↦ chamberFlowVec E N d β (σ t))
      (rhoOne E N d β s • (s • vecDiag d 1)) 0 := by
    have hc0 := hσ0.symm ▸ hcham_fderiv
    have hcomp := hc0.comp_hasDerivAt 0 hσ_deriv
    refine (hcomp.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)).congr_deriv ?_
    simp only [LinearMap.coe_toContinuousLinearMap', Matrix.mulVecLin_apply, Matrix.mulVec_smul]
    rw [hσ0, linearizedChamberFlow_mulVec_ones hN hd β s hs hg_c2 hf_c2, smul_comm]
  have hRHS : HasDerivAt (fun t ↦ diagTwistCLM (chamberFlowVec E N d β (σ t)))
      (rhoOne E N d β s • (s • Q)) 0 := by
    have hcomp := diagTwistCLM.hasFDerivAt.comp_hasDerivAt 0 hcham_deriv
    refine (hcomp.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)).congr_deriv ?_
    ext i j
    simp only [diagTwistCLM, diagTwistLM, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk,
      AddHom.coe_mk, Matrix.smul_apply, smul_eq_mul, Matrix.diagonal_mul, Pi.smul_apply,
      vecDiag_apply, mul_one]
    ring
  have hQt : Qᵀ ∈ Matrix.orthogonalGroup (Fin d) ℝ := by
    rw [Matrix.mem_orthogonalGroup_iff]
    simpa only [Matrix.transpose_transpose] using (Matrix.mem_orthogonalGroup_iff' (Fin d) ℝ).mp hQ
  have hev : (fun t ↦ matrixFlowRHS E N d β (γ t)) =ᶠ[𝓝 (0 : ℝ)]
      (fun t ↦ diagTwistCLM (chamberFlowVec E N d β (σ t))) := by
    filter_upwards [isOpen_Ioi.mem_nhds (by norm_num : (0 : ℝ) ∈ Set.Ioi (-1 : ℝ))] with t ht
    have ht_pos : ∀ i : Fin d, 0 < σ t i := fun _ ↦ by
      simp only [σ, vecDiag_apply]
      exact mul_pos (by linarith [Set.mem_Ioi.mp ht]) hs
    have hγt : γ t = (1 : Matrix (Fin d) (Fin d) ℝ) * Matrix.diagonal (σ t) * Qᵀᵀ := by
      simp [γ, diagTwistCLM, diagTwistLM]
    rw [hγt, matrixFlowRHS_svd_eq hN β hg_diff hf_c1 (Submonoid.one_mem _) hQt ht_pos,
      Matrix.one_mul, Matrix.transpose_transpose]
    rfl
  exact hLHS.unique (hRHS.congr_of_eventuallyEq hev)

/-- Corollary 1.6 (`\label{cor:matrix-local-rates}`, part 3): at any isotropic equilibrium
`X_⋆ = s • Q`, `fderiv ℝ (matrixFlowRHS E N d β) X_⋆` acts as `rhoPerp E N d β s` on
`{Q S : Sᵀ = S, tr S = 0}`. -/
theorem fderiv_matrixFlowRHS_tracelessSymmTwist {E : SpectralEnergy} {N d : ℕ} (hN : 1 ≤ N)
    (hd : 1 ≤ d) {β s : ℝ} (hβ : 0 < β) (hs : 0 < s) (hsol : IsBalanceSolution E N d β s)
    (hg_c2 : ContDiff ℝ 2 E.g) (hf_c2 : ContDiffOn ℝ 2 E.f (Set.Ioi 0))
    {Q : Matrix (Fin d) (Fin d) ℝ} (hQ : Q ∈ Matrix.orthogonalGroup (Fin d) ℝ)
    {M : Matrix (Fin d) (Fin d) ℝ} (hM : M ∈ tracelessSymmTwistSubspace d Q) :
    fderiv ℝ (matrixFlowRHS E N d β) (s • Q) M = rhoPerp E N d β s • M := by
  rcases (mem_tracelessSymmTwistSubspace_iff d Q M).mp hM with ⟨S, hSt, hStr, rfl⟩
  have hS_herm : S.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, hSt]
  let U : Matrix (Fin d) (Fin d) ℝ := hS_herm.eigenvectorUnitary
  let lam : Fin d → ℝ := hS_herm.eigenvalues
  have hU_orth : U ∈ Matrix.orthogonalGroup (Fin d) ℝ := by
    rw [Matrix.mem_orthogonalGroup_iff]
    simpa only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
      (Matrix.mem_unitaryGroup_iff).mp hS_herm.eigenvectorUnitary.2
  have hUorth : U * Uᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (Fin d) ℝ).mp hU_orth
  have hspec : S = U * Matrix.diagonal lam * Uᵀ := by
    have h := hS_herm.spectral_theorem
    simpa only [Unitary.conjStarAlgAut_apply, RCLike.ofReal_real_eq_id, Function.id_comp,
      Unitary.coe_star, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial] using h
  have hlam_sum : ∑ i : Fin d, lam i = 0 := by
    simpa [lam] using (hS_herm.trace_eq_sum_eigenvalues.symm.trans hStr)
  have hg_diff : Differentiable ℝ E.g := hg_c2.differentiable (by norm_num)
  have hf_c1 : ContDiffOn ℝ 1 E.f (Set.Ioi 0) := hf_c2.of_le (by norm_num : (1 : ℕ∞ω) ≤ 2)
  have hF_diff : DifferentiableAt ℝ (matrixFlowRHS E N d β) (s • Q) :=
    differentiableAt_matrixFlowRHS_of_c2 hN β hg_c2 hf_c2 (isUnit_det_smul_orthogonal hs.ne' hQ)
  let twistLM : (Fin d → ℝ) →ₗ[ℝ] Matrix (Fin d) (Fin d) ℝ :=
    { toFun := fun v ↦ (Q * U) * Matrix.diagonal v * Uᵀ
      map_add' := fun u v ↦ by
        rw [show Matrix.diagonal (u + v) = Matrix.diagonal u + Matrix.diagonal v from
          (Matrix.diagonal_add u v).symm, Matrix.mul_add, Matrix.add_mul]
      map_smul' := fun r u ↦ by
        rw [show Matrix.diagonal (r • u) = r • Matrix.diagonal u by simp [Matrix.diagonal_smul],
          Matrix.mul_smul, Matrix.smul_mul]; rfl }
  let twistCLM : (Fin d → ℝ) →L[ℝ] Matrix (Fin d) (Fin d) ℝ := twistLM.toContinuousLinearMap
  let σ : ℝ → Fin d → ℝ := fun t ↦ vecDiag d s + t • lam
  let γ : ℝ → Matrix (Fin d) (Fin d) ℝ := fun t ↦ twistCLM (σ t)
  have hσ_deriv : HasDerivAt σ lam 0 := by
    have h : HasDerivAt (fun t : ℝ ↦ vecDiag d s + t • lam) (0 + (1 : ℝ) • lam) 0 :=
      (hasDerivAt_const (0 : ℝ) (vecDiag d s)).add ((hasDerivAt_id (0 : ℝ)).smul_const lam)
    simpa [σ] using h
  have hγ : HasDerivAt γ (Q * S) 0 := by
    have hcomp := twistCLM.hasFDerivAt.comp_hasDerivAt 0 hσ_deriv
    refine (hcomp.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)).congr_deriv ?_
    change (Q * U) * Matrix.diagonal lam * Uᵀ = Q * S
    rw [hspec]
    simp only [Matrix.mul_assoc]
  have hγ0 : γ 0 = s • Q := by
    have hdiag_s : Matrix.diagonal (vecDiag d s) = s • (1 : Matrix (Fin d) (Fin d) ℝ) := by
      ext i j; simp [Matrix.diagonal_apply, Matrix.one_apply, vecDiag_apply]
    change (Q * U) * Matrix.diagonal (σ 0) * Uᵀ = s • Q
    simp only [σ, zero_smul, add_zero, hdiag_s, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
      Matrix.mul_assoc, hUorth]
  have hLHS : HasDerivAt (fun t ↦ matrixFlowRHS E N d β (γ t))
      (fderiv ℝ (matrixFlowRHS E N d β) (s • Q) (Q * S)) 0 := by
    have hf0 : HasFDerivAt (matrixFlowRHS E N d β)
        (fderiv ℝ (matrixFlowRHS E N d β) (s • Q)) (γ 0) := hγ0.symm ▸ hF_diff.hasFDerivAt
    exact (hf0.comp_hasDerivAt 0 hγ).congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)
  have hcham_fderiv := hasFDerivAt_chamberFlowVec_vecDiag hN hd hβ hs hsol hg_c2 hf_c2
  have hσ0 : σ 0 = vecDiag d s := by simp [σ]
  have hcham_deriv : HasDerivAt (fun t ↦ chamberFlowVec E N d β (σ t))
      (rhoPerp E N d β s • lam) 0 := by
    have hc0 := hσ0.symm ▸ hcham_fderiv
    have hcomp := hc0.comp_hasDerivAt 0 hσ_deriv
    refine (hcomp.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)).congr_deriv ?_
    simp only [LinearMap.coe_toContinuousLinearMap', Matrix.mulVecLin_apply]
    rw [hσ0]
    exact linearizedChamberFlow_mulVec_of_sum_eq_zero hN hd β s hs hg_c2 hf_c2 hlam_sum
  have hRHS : HasDerivAt (fun t ↦ twistCLM (chamberFlowVec E N d β (σ t)))
      (rhoPerp E N d β s • (Q * S)) 0 := by
    have hcomp := twistCLM.hasFDerivAt.comp_hasDerivAt 0 hcham_deriv
    refine (hcomp.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)).congr_deriv ?_
    change (Q * U) * Matrix.diagonal (rhoPerp E N d β s • lam) * Uᵀ =
      rhoPerp E N d β s • (Q * S)
    rw [show Matrix.diagonal (rhoPerp E N d β s • lam) =
        rhoPerp E N d β s • Matrix.diagonal lam by simp [Matrix.diagonal_smul],
      Matrix.mul_smul, Matrix.smul_mul, hspec]
    simp only [Matrix.mul_assoc]
  have hQU_orth : Q * U ∈ Matrix.orthogonalGroup (Fin d) ℝ := Submonoid.mul_mem _ hQ hU_orth
  have hev : (fun t ↦ matrixFlowRHS E N d β (γ t)) =ᶠ[𝓝 (0 : ℝ)]
      (fun t ↦ twistCLM (chamberFlowVec E N d β (σ t))) := by
    have hopen : IsOpen {t : ℝ | ∀ i : Fin d, 0 < σ t i} := by
      rw [show {t : ℝ | ∀ i : Fin d, 0 < σ t i} =
          ⋂ i : Fin d, {t : ℝ | 0 < s + t * lam i} by ext t; simp [σ, vecDiag_apply]]
      exact isOpen_iInter_of_finite fun i ↦
        isOpen_lt continuous_const (continuous_const.add (continuous_id.mul continuous_const))
    filter_upwards [hopen.mem_nhds (by simpa [σ] using fun _ ↦ hs)] with t ht
    have hγt : γ t = (Q * U) * Matrix.diagonal (σ t) * Uᵀ := rfl
    rw [hγt, matrixFlowRHS_svd_eq hN β hg_diff hf_c1 hQU_orth hU_orth ht]
    rfl
  exact hLHS.unique (hRHS.congr_of_eventuallyEq hev)

/-- Corollary 1.6 (`\label{cor:matrix-local-rates}`, `\label{eq:matrix-linear-splitting}`):
complete Frobenius-orthogonal direct-sum diagonalization, dimensions, and rate-limiting hierarchy
for the linearization of `matrixFlowRHS E N d β` at any isotropic equilibrium `X_⋆ = s • Q`. -/
theorem matrix_local_rates_splitting {E : SpectralEnergy} {N d : ℕ} (hN : 1 ≤ N) (hd : 1 ≤ d)
    {β s : ℝ} (hβ : 0 < β) (hs : 0 < s) (hsol : IsBalanceSolution E N d β s)
    (hg_c2 : ContDiff ℝ 2 E.g) (hf_c2 : ContDiffOn ℝ 2 E.f (Set.Ioi 0))
    {Q : Matrix (Fin d) (Fin d) ℝ} (hQ : Q ∈ Matrix.orthogonalGroup (Fin d) ℝ) :
    let X_star := s • Q
    let W₁ := orbitTangentSubspace d X_star
    let W₂ := scalingSubspace d X_star
    let W₃ := tracelessSymmTwistSubspace d Q
    (W₁ ⊔ W₂ ⊔ W₃ = ⊤) ∧ Disjoint W₁ W₂ ∧ Disjoint (W₁ ⊔ W₂) W₃ ∧
      (∀ M₁ ∈ W₁, ∀ M₂ ∈ W₂, ⟪M₁, M₂⟫_ℝ = 0) ∧
      (∀ M₁ ∈ W₁, ∀ M₃ ∈ W₃, ⟪M₁, M₃⟫_ℝ = 0) ∧
      (∀ M₂ ∈ W₂, ∀ M₃ ∈ W₃, ⟪M₂, M₃⟫_ℝ = 0) ∧
      Module.finrank ℝ W₁ = d * (d - 1) / 2 ∧
      Module.finrank ℝ W₂ = 1 ∧
      Module.finrank ℝ W₃ = d * (d + 1) / 2 - 1 ∧
      (∀ M₁ ∈ W₁, fderiv ℝ (matrixFlowRHS E N d β) X_star M₁ = 0) ∧
      (∀ M₂ ∈ W₂, fderiv ℝ (matrixFlowRHS E N d β) X_star M₂ = rhoOne E N d β s • M₂) ∧
      (∀ M₃ ∈ W₃, fderiv ℝ (matrixFlowRHS E N d β) X_star M₃ = rhoPerp E N d β s • M₃) := by
  refine ⟨sup_matrix_splitting_eq_top hd hs.ne' hQ, disjoint_orbitTangent_scaling hQ,
    disjoint_sup_orbitTangent_scaling_tracelessSymmTwist hQ,
    fun M₁ h₁ M₂ h₂ ↦ orbitTangent_inner_scaling_eq_zero hQ h₁ h₂,
    fun M₁ h₁ M₃ h₃ ↦ orbitTangent_inner_tracelessSymmTwist_eq_zero hQ h₁ h₃,
    fun M₂ h₂ M₃ h₃ ↦ scaling_inner_tracelessSymmTwist_eq_zero hQ h₂ h₃,
    finrank_orbitTangentSubspace hs.ne' hQ,
    finrank_scalingSubspace hd hs.ne' hQ,
    finrank_tracelessSymmTwistSubspace hd hs.ne' hQ,
    fun M₁ h₁ ↦ fderiv_matrixFlowRHS_orbitTangent hN hd hβ hs hsol hg_c2 hf_c2 hQ h₁,
    fun M₂ h₂ ↦ fderiv_matrixFlowRHS_scaling hN hd hβ hs hsol hg_c2 hf_c2 hQ h₂,
    fun M₃ h₃ ↦ fderiv_matrixFlowRHS_tracelessSymmTwist hN hd hβ hs hsol hg_c2 hf_c2 hQ h₃⟩

end Papers.arxiv_2512_06137
