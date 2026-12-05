module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Alex Dunbar, Elizabeth Newman, "Tensor-Tensor Products, Group Representations, and Semidefinite
Programming", arXiv:2507.12729 (2025-07-17), https://arxiv.org/abs/2507.12729. Original paper
copyright (c) 2025 Alex Dunbar and Elizabeth Newman, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv-2507.12729/README.md. -/

public import Papers.arxiv_2507_12729.Equivariance
public import Papers.arxiv_2507_12729.SemidefiniteProgram

import Mathlib.Algebra.Order.Star.Real
import TauCeti.RepresentationTheory.Irreducible

/-!
# Invariant Matrix SDPs and Equivariant $M$-Semidefinite Programs

Formalization of invariant matrix semidefinite programs, the connection between symmetry-adapted
$M$-SDPs and invariant matrix SDPs, and the $S_2$ Hadamard $M$-SDP example from
`main.tex` (`arXiv:2507.12729v1`, Section
`\label{sec:MProdEquivariance}`), verified under standard Lean axioms.

## Main declarations and source correspondence

* `main.tex` (`arXiv:2507.12729v1`, Section
  `\label{sec:MProdEquivariance}`):
  * Invariant matrix SDPs (`\label{eq:action_symmetric}`): `symMatrixAction`,
    `isSymm_symMatrixAction`, `isHermitian_symMatrixAction`, `posSemidef_symMatrixAction`,
    `symMatrixAction_eq_self_iff_commute`, `forall_symMatrixAction_eq_self_iff_mem_endSubalgebra`,
    `IsInvariantMatrixSDP`, `isInvariantMatrixSDP_of_forall_fixed`.
  * Equivariant tensor subspaces and linear equality encoding:
    `equivariantTubeTensorSubmodule`, `equivariantSymTensorSet`,
    `equivariantSymTensorSubmodule`, `equivariantConstraintTensor`,
    `isStarMHermitian_equivariantConstraintTensor`,
    `forall_tubeOf_mem_equivariantTubeSubspace_iff_tensorInner_eq_zero`,
    `setOf_isStarMPSD_inter_equivariantSymTensorSet_eq_msdpFeasibleSet`,
    `msdpFeasibleSet_inter_equivariantTubeSubspace_eq`.
  * Equivariant $M$-SDPs yield invariant matrix SDPs (`\label{thm:InvariantSDP}`):
    `kronLiftRep`, `kronLiftGLRep`, `kronLiftRep_mem_orthogonalGroup`,
    `transpose_mul_tubalRep_eq_of_mem_equivariantTubeSubspace`,
    `symMatrixAction_kronLiftRep_kronMatRep_eq`, `dotProduct_vec_eq_trace_tubalRep_mul`,
    `tensorInner_eq_trace_transpose_kronMatRep_mul`, `tensorInner_eq_trace_kronMatRep_mul`,
    `isInvariantMatrixSDP_msdp_kronMatRep`, `isSymm_and_isInvariantMatrixSDP_msdp_kronMatRep`.
  * $S_2$ Hadamard invariant SDP example (`\label{ex:Invariant_SDP}`,
    `\label{eq:Example_MSDP_Invariant}`, `\label{eq:Example_MSDP_Invariant_Transform}`):
    `hadamard2_mul_symGroupPermRep_swap_mul_transpose`, `isSymmetryAdaptedMatrix_hadamard2`,
    `pairwise_isEmpty_equiv_adaptedBlockRep_hadamard2`,
    `equivariantTubeSubspace_hadamard2_eq_top`, `exInvariantTensor`,
    `frontalSlice_mode3Prod_exInvariantTensor_hadamard2_zero`,
    `frontalSlice_mode3Prod_exInvariantTensor_hadamard2_one`,
    `tensorInner_faceId_exInvariantTensor`,
    `symMatrixAction_kronLiftRep_kronMatRep_exInvariantTensor`,
    `isInvariantMatrixSDP_exInvariantTensor_kronMatRep`,
    `bdiag_mode3Prod_eq_submatrix_prodComm_kronMatRep`,
    `symMatrixAction_diagonal_one_neg_one_bdiag_exInvariantTensor`,
    `isInvariantMatrixSDP_exInvariantTensor_bdiag`.
-/

public section

open scoped Matrix Kronecker

namespace Papers.arxiv_2507_12729

/-! ### 1. Invariant Matrix Semidefinite Programs -/

section InvariantMatrixSDP

/-- The congruence action $g \cdot X = \rho(g)^\top X \rho(g)$ of a matrix family
$\rho : G \to \mathbb{R}^{\sigma \times \sigma}$ on real square matrices. -/
def symMatrixAction {G σ : Type*} [Fintype σ]
    (ρ : G → Matrix σ σ ℝ) (g : G) (X : Matrix σ σ ℝ) : Matrix σ σ ℝ :=
  (ρ g)ᵀ * X * ρ g
theorem symMatrixAction_def {G σ : Type*} [Fintype σ] (ρ : G → Matrix σ σ ℝ) (g : G) :
    symMatrixAction ρ g = fun X ↦ (ρ g)ᵀ * X * ρ g := by rfl
@[simp, grind =] theorem symMatrixAction_apply {G σ : Type*} [Fintype σ]
    (ρ : G → Matrix σ σ ℝ) (g : G) (X : Matrix σ σ ℝ) :
    symMatrixAction ρ g X = (ρ g)ᵀ * X * ρ g := by rfl
theorem symMatrixAction_zero {G σ : Type*} [Fintype σ]
    (ρ : G → Matrix σ σ ℝ) (g : G) : symMatrixAction ρ g 0 = 0 := by simp [symMatrixAction_apply]
theorem symMatrixAction_add {G σ : Type*} [Fintype σ] (ρ : G → Matrix σ σ ℝ) (g : G)
    (X Y : Matrix σ σ ℝ) :
    symMatrixAction ρ g (X + Y) = symMatrixAction ρ g X + symMatrixAction ρ g Y := by
  simp [symMatrixAction_apply, Matrix.mul_add, Matrix.add_mul]
theorem symMatrixAction_smul {G σ : Type*} [Fintype σ] (ρ : G → Matrix σ σ ℝ) (g : G)
    (c : ℝ) (X : Matrix σ σ ℝ) :
    symMatrixAction ρ g (c • X) = c • symMatrixAction ρ g X := by simp [symMatrixAction_apply]

/-- The matrix congruence action preserves symmetry. -/
theorem isSymm_symMatrixAction {G σ : Type*} [Fintype σ]
    {X : Matrix σ σ ℝ} (hX : X.IsSymm) (ρ : G → Matrix σ σ ℝ) (g : G) :
    (symMatrixAction ρ g X).IsSymm := by
  rw [Matrix.IsSymm, symMatrixAction_apply, Matrix.transpose_mul, Matrix.transpose_mul,
    Matrix.transpose_transpose, hX.eq, Matrix.mul_assoc]

/-- The matrix congruence action preserves Hermitianness over $\mathbb{R}$. -/
theorem isHermitian_symMatrixAction {G σ : Type*} [Fintype σ]
    {X : Matrix σ σ ℝ} (hX : X.IsHermitian) (ρ : G → Matrix σ σ ℝ) (g : G) :
    (symMatrixAction ρ g X).IsHermitian := by
  rw [symMatrixAction_apply, ← Matrix.conjTranspose_eq_transpose_of_trivial]
  exact Matrix.isHermitian_conjTranspose_mul_mul (ρ g) hX

/-- The matrix congruence action preserves positive semidefiniteness. -/
theorem posSemidef_symMatrixAction {G σ : Type*} [Fintype σ]
    {X : Matrix σ σ ℝ} (hX : X.PosSemidef) (ρ : G → Matrix σ σ ℝ) (g : G) :
    (symMatrixAction ρ g X).PosSemidef := by
  rw [symMatrixAction_apply, ← Matrix.conjTranspose_eq_transpose_of_trivial]
  exact hX.conjTranspose_mul_mul_same (ρ g)

/-- For an orthogonal matrix $\rho(g)$, $X$ is fixed under `symMatrixAction ρ g` if and only if
$\rho(g)$ commutes with $X$. -/
theorem symMatrixAction_eq_self_iff_commute {G σ : Type*} [Fintype σ] [DecidableEq σ]
    {ρ : G → Matrix σ σ ℝ} {g : G} (hρ : ρ g ∈ Matrix.orthogonalGroup σ ℝ)
    (X : Matrix σ σ ℝ) :
    symMatrixAction ρ g X = X ↔ ρ g * X = X * ρ g := by
  have h1 : ρ g * (ρ g)ᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (A := ρ g)).mp hρ
  have h2 : (ρ g)ᵀ * ρ g = 1 := (Matrix.mem_orthogonalGroup_iff' (A := ρ g)).mp hρ
  rw [symMatrixAction_apply]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · calc ρ g * X = (ρ g * (ρ g)ᵀ) * X * ρ g := by nth_rw 1 [← h]; simp only [Matrix.mul_assoc]
      _ = X * ρ g := by rw [h1, Matrix.one_mul]
  · calc (ρ g)ᵀ * X * ρ g = ((ρ g)ᵀ * ρ g) * X := by rw [Matrix.mul_assoc, ← h, Matrix.mul_assoc]
      _ = X := by rw [h2, Matrix.one_mul]

/-- For an orthogonal representation $\rho : G \to \mathrm{GL}_m(\mathbb{R})$, $X$ is fixed under
`symMatrixAction` for all $g \in G$ iff $v \mapsto Xv$ is $\rho$-equivariant. -/
theorem forall_symMatrixAction_eq_self_iff_mem_endSubalgebra {G : Type*} [Monoid G] {m : ℕ}
    {ρ : G →* Matrix.GeneralLinearGroup (Fin m) ℝ}
    (hρ : ∀ g : G, (ρ g : Matrix (Fin m) (Fin m) ℝ) ∈ Matrix.orthogonalGroup (Fin m) ℝ)
    (X : Matrix (Fin m) (Fin m) ℝ) :
    (∀ g : G, symMatrixAction (fun g ↦ (ρ g : Matrix (Fin m) (Fin m) ℝ)) g X = X) ↔
      Matrix.mulVecLin X ∈ (matrixGLRep ρ).endSubalgebra := by
  rw [Representation.mem_endSubalgebra_iff]
  refine forall_congr' fun g ↦ ?_
  rw [symMatrixAction_eq_self_iff_commute
    (ρ := fun g ↦ (ρ g : Matrix (Fin m) (Fin m) ℝ)) (hρ g) X]
  refine ⟨fun h ↦ LinearMap.ext fun v ↦ funext fun i ↦ ?_, fun h ↦ Matrix.ext fun i j ↦ ?_⟩
  · simpa [LinearMap.comp_apply, matrixGLRep_apply, Matrix.mulVec_mulVec] using
      congrFun (congrArg (· *ᵥ v) h.symm) i
  · simpa [LinearMap.comp_apply, matrixGLRep_apply, Matrix.mulVec_mulVec, Matrix.mulVec,
      dotProduct, Matrix.mul_apply, Pi.single_apply, Matrix.col_apply] using
      (congrFun (LinearMap.congr_fun h (Pi.single j 1)) i).symm

/-- A real matrix semidefinite program with cost matrix $C$ and feasible region $\Omega$ is
invariant under $\rho : G \to \mathbb{R}^{\sigma \times \sigma}$ if each $g \in G$ maps $\Omega$
onto $\Omega$ and preserves the trace objective $\mathrm{tr}(C^\top X)$ on $\Omega$. -/
def IsInvariantMatrixSDP {G σ : Type*} [Fintype σ]
    (ρ : G → Matrix σ σ ℝ) (C : Matrix σ σ ℝ) (Ω : Set (Matrix σ σ ℝ)) : Prop :=
  (∀ g : G, symMatrixAction ρ g '' Ω = Ω) ∧
    ∀ (g : G), ∀ X ∈ Ω, (Cᵀ * symMatrixAction ρ g X).trace = (Cᵀ * X).trace
theorem isInvariantMatrixSDP_def {G σ : Type*} [Fintype σ]
    (ρ : G → Matrix σ σ ℝ) (C : Matrix σ σ ℝ) (Ω : Set (Matrix σ σ ℝ)) :
    IsInvariantMatrixSDP ρ C Ω =
      ((∀ g : G, symMatrixAction ρ g '' Ω = Ω) ∧
        ∀ (g : G), ∀ X ∈ Ω, (Cᵀ * symMatrixAction ρ g X).trace = (Cᵀ * X).trace) := by rfl
@[simp, grind =] theorem isInvariantMatrixSDP_iff {G σ : Type*} [Fintype σ]
    (ρ : G → Matrix σ σ ℝ) (C : Matrix σ σ ℝ) (Ω : Set (Matrix σ σ ℝ)) :
    IsInvariantMatrixSDP ρ C Ω ↔
      (∀ g : G, symMatrixAction ρ g '' Ω = Ω) ∧
        ∀ (g : G), ∀ X ∈ Ω, (Cᵀ * symMatrixAction ρ g X).trace = (Cᵀ * X).trace := by rfl

/-- Any feasible set $\Omega$ whose elements are pointwise fixed under `symMatrixAction ρ g`
defines an invariant matrix SDP for every cost matrix $C$. -/
theorem isInvariantMatrixSDP_of_forall_fixed {G σ : Type*} [Fintype σ]
    {ρ : G → Matrix σ σ ℝ} (C : Matrix σ σ ℝ) {Ω : Set (Matrix σ σ ℝ)}
    (hfix : ∀ (g : G), ∀ X ∈ Ω, symMatrixAction ρ g X = X) :
    IsInvariantMatrixSDP ρ C Ω :=
  ⟨fun g ↦ Set.ext fun Y ↦ ⟨by rintro ⟨X, hX, rfl⟩; rwa [hfix g X hX],
    fun hY ↦ ⟨Y, hY, hfix g Y hY⟩⟩, fun g X hX ↦ by rw [hfix g X hX]⟩

end InvariantMatrixSDP

/-! ### 2. Equivariant Tensor Subspaces and Homogeneous Linear Constraints -/

section EquivariantSubspaceConstraints

private lemma isUnit_of_mem_orthogonalGroup {n₃ : ℕ} {M : Matrix (Fin n₃) (Fin n₃) ℝ}
    (hM : M ∈ Matrix.orthogonalGroup (Fin n₃) ℝ) : IsUnit M :=
  ⟨⟨M, Mᵀ, (Matrix.mem_orthogonalGroup_iff (A := M)).mp hM,
    (Matrix.mem_orthogonalGroup_iff' (A := M)).mp hM⟩, rfl⟩

/-- Linear projection extracting the $(i, j)$-th tube of an $n_1 \times n_2 \times n_3$ tensor. -/
def tubeOfLinearMap (𝕜 : Type*) [Semiring 𝕜] {n₁ n₂ n₃ : ℕ} (i : Fin n₁) (j : Fin n₂) :
    (Fin n₁ → Fin n₂ → Fin n₃ → 𝕜) →ₗ[𝕜] (Fin 1 → Fin 1 → Fin n₃ → 𝕜) where
  toFun X := tubeOf X i j
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
@[simp, grind =] theorem tubeOfLinearMap_apply (𝕜 : Type*) [Semiring 𝕜] {n₁ n₂ n₃ : ℕ}
    (i : Fin n₁) (j : Fin n₂) (X : Fin n₁ → Fin n₂ → Fin n₃ → 𝕜) :
    tubeOfLinearMap 𝕜 i j X = tubeOf X i j := by rfl

/-- The $\mathbb{k}$-submodule of $n \times n \times n_3$ tensors whose every tube lies in
`equivariantTubeSubspace 𝕜 d hd M`. -/
noncomputable def equivariantTubeTensorSubmodule (𝕜 : Type*) [CommRing 𝕜] (n : ℕ) {m n₃ : ℕ}
    (d : Fin m → ℕ) (hd : ∑ j : Fin m, d j = n₃)
    (M : Matrix.GeneralLinearGroup (Fin n₃) 𝕜) :
    Submodule 𝕜 (Fin n → Fin n → Fin n₃ → 𝕜) :=
  ⨅ (i : Fin n) (j : Fin n),
    (equivariantTubeSubspace 𝕜 d hd M).comap (tubeOfLinearMap 𝕜 i j)
@[simp, grind =] theorem mem_equivariantTubeTensorSubmodule_iff {𝕜 : Type*} [CommRing 𝕜]
    {m n n₃ : ℕ} {d : Fin m → ℕ} {hd : ∑ j : Fin m, d j = n₃}
    {M : Matrix.GeneralLinearGroup (Fin n₃) 𝕜} {X : Fin n → Fin n → Fin n₃ → 𝕜} :
    X ∈ equivariantTubeTensorSubmodule 𝕜 n d hd M ↔
      ∀ i j : Fin n, tubeOf X i j ∈ equivariantTubeSubspace 𝕜 d hd M := by
  simp [equivariantTubeTensorSubmodule]

/-- The set $U$ of $\star_M$-symmetric $n \times n \times n_3$ real tensors whose tubes belong to
the equivariant tube subspace $W_\rho$. -/
def equivariantSymTensorSet {m n n₃ : ℕ} {M : Matrix (Fin n₃) (Fin n₃) ℝ}
    (hM : M ∈ Matrix.orthogonalGroup (Fin n₃) ℝ) (d : Fin m → ℕ)
    (hd : ∑ j : Fin m, d j = n₃) : Set (Fin n → Fin n → Fin n₃ → ℝ) :=
  {X | IsStarMHermitian M X ∧
    ∀ i j : Fin n, tubeOf X i j ∈ equivariantTubeSubspace ℝ d hd (orthogonalToGL hM)}
theorem equivariantSymTensorSet_def {m n n₃ : ℕ} {M : Matrix (Fin n₃) (Fin n₃) ℝ}
    (hM : M ∈ Matrix.orthogonalGroup (Fin n₃) ℝ) (d : Fin m → ℕ)
    (hd : ∑ j : Fin m, d j = n₃) :
    equivariantSymTensorSet (n := n) hM d hd =
      {X | IsStarMHermitian M X ∧
        ∀ i j : Fin n, tubeOf X i j ∈ equivariantTubeSubspace ℝ d hd (orthogonalToGL hM)} := by
  rfl
@[simp, grind =] theorem mem_equivariantSymTensorSet_iff {m n n₃ : ℕ}
    {M : Matrix (Fin n₃) (Fin n₃) ℝ} (hM : M ∈ Matrix.orthogonalGroup (Fin n₃) ℝ)
    (d : Fin m → ℕ) (hd : ∑ j : Fin m, d j = n₃) (X : Fin n → Fin n → Fin n₃ → ℝ) :
    X ∈ equivariantSymTensorSet hM d hd ↔
      IsStarMHermitian M X ∧
        ∀ i j : Fin n, tubeOf X i j ∈ equivariantTubeSubspace ℝ d hd (orthogonalToGL hM) := by
  rfl

/-- The $\mathbb{R}$-vector space $U$ of $\star_M$-symmetric $n \times n \times n_3$ tensors whose
tubes belong to $W_\rho$, bundled as a `Submodule ℝ`. -/
noncomputable def equivariantSymTensorSubmodule (n : ℕ) {m n₃ : ℕ}
    {M : Matrix (Fin n₃) (Fin n₃) ℝ} (hM : M ∈ Matrix.orthogonalGroup (Fin n₃) ℝ)
    (d : Fin m → ℕ) (hd : ∑ j : Fin m, d j = n₃) :
    Submodule ℝ (Fin n → Fin n → Fin n₃ → ℝ) where
  carrier := equivariantSymTensorSet hM d hd
  zero_mem' := ⟨(isStarMHermitian_real_iff (isUnit_of_mem_orthogonalGroup hM) _).mpr
    fun _ _ _ ↦ rfl, fun _ _ ↦ (equivariantTubeSubspace ℝ d hd (orthogonalToGL hM)).zero_mem⟩
  add_mem' {X Y} hX hY := by
    have hunit := isUnit_of_mem_orthogonalGroup hM
    refine ⟨(isStarMHermitian_real_iff hunit _).mpr fun i j k ↦ ?_, fun i j ↦
      (equivariantTubeSubspace ℝ d hd (orthogonalToGL hM)).add_mem (hX.2 i j) (hY.2 i j)⟩
    simp [(isStarMHermitian_real_iff hunit X).mp hX.1 i j k,
      (isStarMHermitian_real_iff hunit Y).mp hY.1 i j k]
  smul_mem' c {X} hX := by
    have hunit := isUnit_of_mem_orthogonalGroup hM
    refine ⟨(isStarMHermitian_real_iff hunit _).mpr fun i j k ↦ ?_,
      fun i j ↦ (equivariantTubeSubspace ℝ d hd (orthogonalToGL hM)).smul_mem c (hX.2 i j)⟩
    simp [(isStarMHermitian_real_iff hunit X).mp hX.1 i j k]
@[simp, grind =] theorem coe_equivariantSymTensorSubmodule (n : ℕ) {m n₃ : ℕ}
    {M : Matrix (Fin n₃) (Fin n₃) ℝ} (hM : M ∈ Matrix.orthogonalGroup (Fin n₃) ℝ)
    (d : Fin m → ℕ) (hd : ∑ j : Fin m, d j = n₃) :
    (equivariantSymTensorSubmodule n hM d hd : Set (Fin n → Fin n → Fin n₃ → ℝ)) =
      equivariantSymTensorSet hM d hd := by rfl
@[simp, grind =] theorem mem_equivariantSymTensorSubmodule_iff {m n n₃ : ℕ}
    {M : Matrix (Fin n₃) (Fin n₃) ℝ} (hM : M ∈ Matrix.orthogonalGroup (Fin n₃) ℝ)
    (d : Fin m → ℕ) (hd : ∑ j : Fin m, d j = n₃) (X : Fin n → Fin n → Fin n₃ → ℝ) :
    X ∈ equivariantSymTensorSubmodule n hM d hd ↔ X ∈ equivariantSymTensorSet hM d hd := by rfl

/-- Block-constancy characterization of $W_\rho$: a tube $\mathbf{a}$ belongs to
`equivariantTubeSubspace` if and only if $M\,\mathrm{vec}(\mathbf{a})$ is constant across indices
in the same symmetry-adapted block. -/
theorem mem_equivariantTubeSubspace_iff_forall_block_eq {𝕜 : Type*} [CommRing 𝕜] {m n₃ : ℕ}
    {d : Fin m → ℕ} {hd : ∑ j : Fin m, d j = n₃}
    {M : Matrix.GeneralLinearGroup (Fin n₃) 𝕜} {a : Fin 1 → Fin 1 → Fin n₃ → 𝕜} :
    a ∈ equivariantTubeSubspace 𝕜 d hd M ↔
      ∀ k₁ k₂ : Fin n₃,
        ((blockEquiv d hd).symm k₁).1 = ((blockEquiv d hd).symm k₂).1 →
          ((M : Matrix (Fin n₃) (Fin n₃) 𝕜) *ᵥ vec a) k₁ =
            ((M : Matrix (Fin n₃) (Fin n₃) 𝕜) *ᵥ vec a) k₂ := by
  rw [mem_equivariantTubeSubspace_iff]
  refine ⟨fun ⟨c, hc⟩ k₁ k₂ hblk ↦ by
    rw [hc, auxBlockOnesMatrix_mulVec, auxBlockOnesMatrix_mulVec, hblk], fun hconst ↦ ?_⟩
  refine ⟨fun j ↦ if hj : 0 < d j then
    ((M : Matrix (Fin n₃) (Fin n₃) 𝕜) *ᵥ vec a) (blockEquiv d hd ⟨j, ⟨0, hj⟩⟩) else 0, ?_⟩
  ext k; rw [auxBlockOnesMatrix_mulVec]
  rcases hpk : (blockEquiv d hd).symm k with ⟨j, r⟩
  simp only [r.pos, ↓reduceDIte]
  exact hconst k (blockEquiv d hd ⟨j, ⟨0, r.pos⟩⟩) (by rw [hpk, Equiv.symm_apply_apply])

/-- Index type for homogeneous linear inner-product constraints encoding tube membership in
`equivariantTubeSubspace`. -/
abbrev EquivariantConstraintIdx {m n₃ : ℕ} (n : ℕ) (d : Fin m → ℕ)
    (hd : ∑ j : Fin m, d j = n₃) : Type :=
  Fin n × Fin n ×
    {p : Fin n₃ × Fin n₃ // ((blockEquiv d hd).symm p.1).1 = ((blockEquiv d hd).symm p.2).1}

/-- Explicit $\star_M$-symmetric constraint tensors $\mathcal{A}^{(r)}$ whose homogeneous inner
products $\langle \mathcal{A}^{(r)}, \mathcal{X} \rangle = 0$ enforce $\mathcal{X}_{i,j,:} \in
W_\rho$ on $\star_M$-symmetric tensors. -/
def equivariantConstraintTensor {m n n₃ : ℕ} (M : Matrix (Fin n₃) (Fin n₃) ℝ)
    (d : Fin m → ℕ) (hd : ∑ j : Fin m, d j = n₃)
    (r : EquivariantConstraintIdx n d hd) : Fin n → Fin n → Fin n₃ → ℝ :=
  fun i j s ↦
    ((if i = r.1 ∧ j = r.2.1 then (1 : ℝ) else 0) +
      (if i = r.2.1 ∧ j = r.1 then (1 : ℝ) else 0)) * (M r.2.2.1.1 s - M r.2.2.1.2 s)
theorem equivariantConstraintTensor_def {m n n₃ : ℕ} (M : Matrix (Fin n₃) (Fin n₃) ℝ)
    (d : Fin m → ℕ) (hd : ∑ j : Fin m, d j = n₃) (r : EquivariantConstraintIdx n d hd) :
    equivariantConstraintTensor M d hd r = fun i j s ↦
      ((if i = r.1 ∧ j = r.2.1 then (1 : ℝ) else 0) +
        (if i = r.2.1 ∧ j = r.1 then (1 : ℝ) else 0)) *
        (M r.2.2.1.1 s - M r.2.2.1.2 s) := by rfl
@[simp, grind =] theorem equivariantConstraintTensor_apply {m n n₃ : ℕ}
    (M : Matrix (Fin n₃) (Fin n₃) ℝ) (d : Fin m → ℕ) (hd : ∑ j : Fin m, d j = n₃)
    (r : EquivariantConstraintIdx n d hd) (i j : Fin n) (s : Fin n₃) :
    equivariantConstraintTensor M d hd r i j s =
      ((if i = r.1 ∧ j = r.2.1 then (1 : ℝ) else 0) +
        (if i = r.2.1 ∧ j = r.1 then (1 : ℝ) else 0)) *
        (M r.2.2.1.1 s - M r.2.2.1.2 s) := by rfl

/-- Each equivariant constraint tensor `equivariantConstraintTensor M d hd r` is
$\star_M$-symmetric whenever $M$ is invertible. -/
theorem isStarMHermitian_equivariantConstraintTensor {m n n₃ : ℕ}
    {M : Matrix (Fin n₃) (Fin n₃) ℝ} (hM : IsUnit M)
    (d : Fin m → ℕ) (hd : ∑ j : Fin m, d j = n₃) (r : EquivariantConstraintIdx n d hd) :
    IsStarMHermitian M (equivariantConstraintTensor M d hd r) := by
  rw [isStarMHermitian_real_iff hM]; intro i j s
  simp only [equivariantConstraintTensor_apply]
  congr 1; rw [add_comm]
  congr 1 <;> exact ite_congr (propext and_comm) (fun _ ↦ rfl) (fun _ ↦ rfl)

/-- On $\star_M$-symmetric tensors $\mathcal{X}$, tube membership in $W_\rho$ is equivalent to the
homogeneous inner-product equations $\langle \mathcal{A}^{(r)}, \mathcal{X} \rangle = 0$. -/
theorem forall_tubeOf_mem_equivariantTubeSubspace_iff_tensorInner_eq_zero {m n n₃ : ℕ}
    {M : Matrix (Fin n₃) (Fin n₃) ℝ} (hM : M ∈ Matrix.orthogonalGroup (Fin n₃) ℝ)
    (d : Fin m → ℕ) (hd : ∑ j : Fin m, d j = n₃)
    {X : Fin n → Fin n → Fin n₃ → ℝ} (hX : IsStarMHermitian M X) :
    (∀ i j : Fin n, tubeOf X i j ∈ equivariantTubeSubspace ℝ d hd (orthogonalToGL hM)) ↔
      ∀ r : EquivariantConstraintIdx n d hd,
        tensorInner (equivariantConstraintTensor M d hd r) X = 0 := by
  have hsym := (isStarMHermitian_real_iff (isUnit_of_mem_orthogonalGroup hM) X).mp hX
  have hsingle (a b : Fin n) (k₁ k₂ : Fin n₃) :
      (∑ i : Fin n, ∑ j : Fin n, ∑ s : Fin n₃,
        (if i = a ∧ j = b then (1 : ℝ) else 0) * (M k₁ s - M k₂ s) * X i j s) =
        ∑ s : Fin n₃, (M k₁ s - M k₂ s) * X a b s := by
    rw [Finset.sum_eq_single a]
    · rw [Finset.sum_eq_single b]
      · simp
      · intro j _ hj; simp [hj]
      · intro hb; exact False.elim (hb (Finset.mem_univ b))
    · intro i _ hi
      exact Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [hi]
    · intro ha; exact False.elim (ha (Finset.mem_univ a))
  have hval : ∀ r : EquivariantConstraintIdx n d hd,
      tensorInner (equivariantConstraintTensor M d hd r) X =
        2 * (((M *ᵥ vec (tubeOf X r.1 r.2.1)) r.2.2.1.1) -
          ((M *ᵥ vec (tubeOf X r.1 r.2.1)) r.2.2.1.2)) := by
    rintro ⟨i₀, j₀, ⟨⟨k₁, k₂⟩, _⟩⟩
    rw [tensorInner_def]
    simp only [star_trivial, equivariantConstraintTensor_apply, add_mul, Finset.sum_add_distrib]
    rw [hsingle i₀ j₀ k₁ k₂, hsingle j₀ i₀ k₁ k₂,
      show (∑ s : Fin n₃, (M k₁ s - M k₂ s) * X j₀ i₀ s) =
        ∑ s : Fin n₃, (M k₁ s - M k₂ s) * X i₀ j₀ s from
        Finset.sum_congr rfl fun s _ ↦ by rw [hsym i₀ j₀ s], ← two_mul]
    congr 1; simp [Matrix.mulVec, dotProduct, sub_mul, Finset.sum_sub_distrib]
  simp_rw [mem_equivariantTubeSubspace_iff_forall_block_eq, coe_orthogonalToGL, hval,
    mul_eq_zero, OfNat.ofNat_ne_zero, false_or, sub_eq_zero]
  exact ⟨fun h ⟨i, j, ⟨⟨k₁, k₂⟩, hp⟩⟩ ↦ h i j k₁ k₂ hp,
    fun h i j k₁ k₂ hp ↦ h ⟨i, j, ⟨⟨k₁, k₂⟩, hp⟩⟩⟩

/-- The equivariant PSD cone $\mathrm{PSD}_M^n \cap U$ is itself a genuine $M$-SDP feasible set
defined by homogeneous symmetric inner-product constraints. -/
theorem setOf_isStarMPSD_inter_equivariantSymTensorSet_eq_msdpFeasibleSet {m n n₃ : ℕ}
    {M : Matrix (Fin n₃) (Fin n₃) ℝ} (hM : M ∈ Matrix.orthogonalGroup (Fin n₃) ℝ)
    (d : Fin m → ℕ) (hd : ∑ j : Fin m, d j = n₃) :
    {X : Fin n → Fin n → Fin n₃ → ℝ | IsStarMPSD M X} ∩ equivariantSymTensorSet hM d hd =
      msdpFeasibleSet M (equivariantConstraintTensor M d hd) 0 := by
  ext X
  simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, mem_equivariantSymTensorSet_iff,
    mem_msdpFeasibleSet_iff, Pi.zero_apply]
  exact ⟨fun ⟨hPSD, _, hW⟩ ↦ ⟨hPSD,
    (forall_tubeOf_mem_equivariantTubeSubspace_iff_tensorInner_eq_zero hM d hd
      hPSD.isStarMHermitian).mp hW⟩,
    fun ⟨hPSD, h0⟩ ↦ ⟨hPSD, hPSD.isStarMHermitian,
      (forall_tubeOf_mem_equivariantTubeSubspace_iff_tensorInner_eq_zero hM d hd
        hPSD.isStarMHermitian).mpr h0⟩⟩

/-- Intersecting any $M$-SDP feasible set with the equivariant subspace $U$ yields a standard
$M$-SDP feasible set obtained by adjoining homogeneous symmetric equality constraints. -/
theorem msdpFeasibleSet_inter_equivariantTubeSubspace_eq {ι : Type*} {m n n₃ : ℕ}
    {M : Matrix (Fin n₃) (Fin n₃) ℝ} (hM : M ∈ Matrix.orthogonalGroup (Fin n₃) ℝ)
    (d : Fin m → ℕ) (hd : ∑ j : Fin m, d j = n₃)
    (A : ι → Fin n → Fin n → Fin n₃ → ℝ) (b : ι → ℝ) :
    {X ∈ msdpFeasibleSet M A b |
        ∀ i j : Fin n, tubeOf X i j ∈ equivariantTubeSubspace ℝ d hd (orthogonalToGL hM)} =
      msdpFeasibleSet M (Sum.elim A (equivariantConstraintTensor M d hd)) (Sum.elim b 0) := by
  ext X
  simp only [Set.mem_ofPred_eq, mem_msdpFeasibleSet_iff, Sum.forall, Sum.elim_inl, Sum.elim_inr,
    Pi.zero_apply]
  exact ⟨fun ⟨⟨hPSD, hA⟩, hW⟩ ↦ ⟨hPSD, hA,
    (forall_tubeOf_mem_equivariantTubeSubspace_iff_tensorInner_eq_zero hM d hd
      hPSD.isStarMHermitian).mp hW⟩,
    fun ⟨hPSD, hA, h0⟩ ↦ ⟨⟨hPSD, hA⟩,
      (forall_tubeOf_mem_equivariantTubeSubspace_iff_tensorInner_eq_zero hM d hd
        hPSD.isStarMHermitian).mpr h0⟩⟩

end EquivariantSubspaceConstraints

/-! ### 3. Equivariant $M$-SDPs and Invariant Matrix SDPs -/

section TheoremInvariantSDP

private lemma transpose_one_kronecker {𝕜 : Type*} [Semiring 𝕜] {n n₃ : ℕ}
    (Q : Matrix (Fin n₃) (Fin n₃) 𝕜) :
    ((1 : Matrix (Fin n) (Fin n) 𝕜) ⊗ₖ Q)ᵀ = (1 : Matrix (Fin n) (Fin n) 𝕜) ⊗ₖ Qᵀ := by
  ext ⟨i, k⟩ ⟨j, l⟩; simp [Matrix.kroneckerMap_apply, Matrix.one_apply, eq_comm]

/-- The Kronecker lifted matrix family $\hat{\rho}(g) = I_n \otimes \rho(g)$ on
$\mathbb{k}^{(n \times n_3) \times (n \times n_3)}$. -/
def kronLiftRep {𝕜 G : Type*} [CommRing 𝕜] [Monoid G] (n : ℕ) {n₃ : ℕ}
    (ρ : G →* Matrix.GeneralLinearGroup (Fin n₃) 𝕜) (g : G) :
    Matrix (Fin n × Fin n₃) (Fin n × Fin n₃) 𝕜 :=
  (1 : Matrix (Fin n) (Fin n) 𝕜) ⊗ₖ (ρ g : Matrix (Fin n₃) (Fin n₃) 𝕜)
theorem kronLiftRep_def {𝕜 G : Type*} [CommRing 𝕜] [Monoid G] (n : ℕ) {n₃ : ℕ}
    (ρ : G →* Matrix.GeneralLinearGroup (Fin n₃) 𝕜) :
    kronLiftRep n ρ =
      fun g ↦ (1 : Matrix (Fin n) (Fin n) 𝕜) ⊗ₖ (ρ g : Matrix (Fin n₃) (Fin n₃) 𝕜) := by rfl
@[simp, grind =] theorem kronLiftRep_apply {𝕜 G : Type*} [CommRing 𝕜] [Monoid G] (n : ℕ)
    {n₃ : ℕ} (ρ : G →* Matrix.GeneralLinearGroup (Fin n₃) 𝕜) (g : G) :
    kronLiftRep n ρ g =
      (1 : Matrix (Fin n) (Fin n) 𝕜) ⊗ₖ (ρ g : Matrix (Fin n₃) (Fin n₃) 𝕜) := by rfl
theorem kronLiftRep_one {𝕜 G : Type*} [CommRing 𝕜] [Monoid G] (n : ℕ) {n₃ : ℕ}
    (ρ : G →* Matrix.GeneralLinearGroup (Fin n₃) 𝕜) :
    kronLiftRep n ρ 1 = 1 := by simp [kronLiftRep_apply]
theorem kronLiftRep_mul {𝕜 G : Type*} [CommRing 𝕜] [Monoid G] (n : ℕ) {n₃ : ℕ}
    (ρ : G →* Matrix.GeneralLinearGroup (Fin n₃) 𝕜) (g h : G) :
    kronLiftRep n ρ (g * h) = kronLiftRep n ρ g * kronLiftRep n ρ h := by
  rw [kronLiftRep_apply, kronLiftRep_apply, kronLiftRep_apply, map_mul,
    Matrix.GeneralLinearGroup.coe_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul]
theorem kronLiftRep_transpose {𝕜 G : Type*} [CommRing 𝕜] [Monoid G] (n : ℕ) {n₃ : ℕ}
    (ρ : G →* Matrix.GeneralLinearGroup (Fin n₃) 𝕜) (g : G) :
    (kronLiftRep n ρ g)ᵀ =
      (1 : Matrix (Fin n) (Fin n) 𝕜) ⊗ₖ (ρ g : Matrix (Fin n₃) (Fin n₃) 𝕜)ᵀ := by
  rw [kronLiftRep_apply, transpose_one_kronecker]

/-- The Kronecker lifted group homomorphism
$\hat{\rho} : G \to \mathrm{GL}_{n \times n_3}(\mathbb{k})$ sending $g$ to $I_n \otimes \rho(g)$.
-/
def kronLiftGLRep {𝕜 G : Type*} [CommRing 𝕜] [Monoid G] (n : ℕ) {n₃ : ℕ}
    (ρ : G →* Matrix.GeneralLinearGroup (Fin n₃) 𝕜) :
    G →* Matrix.GeneralLinearGroup (Fin n × Fin n₃) 𝕜 where
  toFun g :=
    ⟨kronLiftRep n ρ g,
      (1 : Matrix (Fin n) (Fin n) 𝕜) ⊗ₖ ((ρ g)⁻¹ : Matrix.GeneralLinearGroup (Fin n₃) 𝕜),
      by
        rw [kronLiftRep_apply, ← Matrix.mul_kronecker_mul, Matrix.mul_one,
          ← Matrix.GeneralLinearGroup.coe_mul, mul_inv_cancel,
          Matrix.GeneralLinearGroup.coe_one, Matrix.one_kronecker_one],
      by
        rw [kronLiftRep_apply, ← Matrix.mul_kronecker_mul, Matrix.mul_one,
          ← Matrix.GeneralLinearGroup.coe_mul, inv_mul_cancel,
          Matrix.GeneralLinearGroup.coe_one, Matrix.one_kronecker_one]⟩
  map_one' := by apply Units.ext; simp
  map_mul' g h := by apply Units.ext; exact kronLiftRep_mul n ρ g h
@[simp, grind =] theorem coe_kronLiftGLRep {𝕜 G : Type*} [CommRing 𝕜] [Monoid G] (n : ℕ)
    {n₃ : ℕ} (ρ : G →* Matrix.GeneralLinearGroup (Fin n₃) 𝕜) (g : G) :
    (kronLiftGLRep n ρ g : Matrix (Fin n × Fin n₃) (Fin n × Fin n₃) 𝕜) =
      kronLiftRep n ρ g := by rfl

/-- If $\rho(g)$ is orthogonal, then $\hat{\rho}(g) = I_n \otimes \rho(g)$ is orthogonal. -/
theorem kronLiftRep_mem_orthogonalGroup {G : Type*} [Monoid G] (n : ℕ) {n₃ : ℕ}
    {ρ : G →* Matrix.GeneralLinearGroup (Fin n₃) ℝ} {g : G}
    (hρ : (ρ g : Matrix (Fin n₃) (Fin n₃) ℝ) ∈ Matrix.orthogonalGroup (Fin n₃) ℝ) :
    kronLiftRep n ρ g ∈ Matrix.orthogonalGroup (Fin n × Fin n₃) ℝ := by
  rw [Matrix.mem_orthogonalGroup_iff, kronLiftRep_transpose, kronLiftRep_apply,
    ← Matrix.mul_kronecker_mul, Matrix.mul_one,
    (Matrix.mem_orthogonalGroup_iff (A := (ρ g : Matrix (Fin n₃) (Fin n₃) ℝ))).mp hρ,
    Matrix.one_kronecker_one]

/-- Over $\mathbb{R}$, for $M \in \mathrm{O}_{n_3}(\mathbb{R})$, `tubalRep M a` equals
$M^\top \mathrm{diag}(M\,\mathrm{vec}(\mathbf{a})) M$. -/
theorem tubalRep_orthogonal_eq {n₃ : ℕ} {M : Matrix (Fin n₃) (Fin n₃) ℝ}
    (hM : M ∈ Matrix.orthogonalGroup (Fin n₃) ℝ) (a : Fin 1 → Fin 1 → Fin n₃ → ℝ) :
    tubalRep M a = Mᵀ * Matrix.diagonal (M *ᵥ vec a) * M := by
  rw [tubalRep_def, Matrix.inv_eq_left_inv ((Matrix.mem_orthogonalGroup_iff' (A := M)).mp hM)]

/-- For a tube $\mathbf{a} \in W_\rho$ and orthogonal $\rho(g)$, $\rho(g)^\top$ commutes with
$\mathrm{tubalRep}_M(\mathbf{a}) = M^\top \mathrm{diag}(M\,\mathrm{vec}(\mathbf{a})) M$. -/
theorem transpose_mul_tubalRep_eq_of_mem_equivariantTubeSubspace {G : Type*} [Monoid G]
    {m n₃ : ℕ} {M : Matrix (Fin n₃) (Fin n₃) ℝ}
    (hM : M ∈ Matrix.orthogonalGroup (Fin n₃) ℝ) {d : Fin m → ℕ}
    {hd : ∑ j : Fin m, d j = n₃} {ρ : G →* Matrix.GeneralLinearGroup (Fin n₃) ℝ}
    (hM_sa : IsSymmetryAdaptedMatrix (orthogonalToGL hM) d hd ρ)
    {g : G} (hρ : (ρ g : Matrix (Fin n₃) (Fin n₃) ℝ) ∈ Matrix.orthogonalGroup (Fin n₃) ℝ)
    {a : Fin 1 → Fin 1 → Fin n₃ → ℝ}
    (ha : a ∈ equivariantTubeSubspace ℝ d hd (orthogonalToGL hM)) :
    (ρ g : Matrix (Fin n₃) (Fin n₃) ℝ)ᵀ * tubalRep M a =
      tubalRep M a * (ρ g : Matrix (Fin n₃) (Fin n₃) ℝ)ᵀ := by
  have heq := (isRepEquivariant_tubeStarM_iff_mem_equivariantTubeSubspace hM_sa a).mpr ha
  rw [coe_orthogonalToGL] at heq
  have hcomm := (isRepEquivariant_tubeStarM_iff_commute ρ M a).mp heq g
  have h1 : (ρ g : Matrix (Fin n₃) (Fin n₃) ℝ) * (ρ g : Matrix (Fin n₃) (Fin n₃) ℝ)ᵀ = 1 :=
    (Matrix.mem_orthogonalGroup_iff (A := (ρ g : Matrix (Fin n₃) (Fin n₃) ℝ))).mp hρ
  have h2 : (ρ g : Matrix (Fin n₃) (Fin n₃) ℝ)ᵀ * (ρ g : Matrix (Fin n₃) (Fin n₃) ℝ) = 1 :=
    (Matrix.mem_orthogonalGroup_iff' (A := (ρ g : Matrix (Fin n₃) (Fin n₃) ℝ))).mp hρ
  calc (ρ g : Matrix (Fin n₃) (Fin n₃) ℝ)ᵀ * tubalRep M a
      = (ρ g : Matrix (Fin n₃) (Fin n₃) ℝ)ᵀ * (tubalRep M a *
          (ρ g : Matrix (Fin n₃) (Fin n₃) ℝ)) * (ρ g : Matrix (Fin n₃) (Fin n₃) ℝ)ᵀ := by
          simp only [Matrix.mul_assoc, h1, Matrix.mul_one]
    _ = ((ρ g : Matrix (Fin n₃) (Fin n₃) ℝ)ᵀ * (ρ g : Matrix (Fin n₃) (Fin n₃) ℝ)) *
          tubalRep M a * (ρ g : Matrix (Fin n₃) (Fin n₃) ℝ)ᵀ := by
          rw [hcomm]; simp only [Matrix.mul_assoc]
    _ = tubalRep M a * (ρ g : Matrix (Fin n₃) (Fin n₃) ℝ)ᵀ := by rw [h2, Matrix.one_mul]

private lemma one_kronecker_mul_kronMatRep {𝕜 : Type*} [CommRing 𝕜] {n₁ n₂ n₃ : ℕ}
    (Q M : Matrix (Fin n₃) (Fin n₃) 𝕜) (X : Fin n₁ → Fin n₂ → Fin n₃ → 𝕜)
    (i : Fin n₁) (k : Fin n₃) (j : Fin n₂) (l : Fin n₃) :
    (((1 : Matrix (Fin n₁) (Fin n₁) 𝕜) ⊗ₖ Q) * kronMatRep M X) (i, k) (j, l) =
      (Q * tubalRep M (tubeOf X i j)) k l := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single i]
  · simp only [Matrix.kroneckerMap_apply, Matrix.one_apply_eq, one_mul, kronMatRep_apply]; rfl
  · intro i' _ hi'
    exact Finset.sum_eq_zero fun _ _ ↦ by
      simp [Matrix.kroneckerMap_apply, Matrix.one_apply_ne (Ne.symm hi')]
  · intro hi; exact False.elim (hi (Finset.mem_univ i))

private lemma kronMatRep_mul_one_kronecker {𝕜 : Type*} [CommRing 𝕜] {n₁ n₂ n₃ : ℕ}
    (Q M : Matrix (Fin n₃) (Fin n₃) 𝕜) (X : Fin n₁ → Fin n₂ → Fin n₃ → 𝕜)
    (i : Fin n₁) (k : Fin n₃) (j : Fin n₂) (l : Fin n₃) :
    (kronMatRep M X * ((1 : Matrix (Fin n₂) (Fin n₂) 𝕜) ⊗ₖ Q)) (i, k) (j, l) =
      (tubalRep M (tubeOf X i j) * Q) k l := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single j]
  · simp only [Matrix.kroneckerMap_apply, Matrix.one_apply_eq, one_mul, kronMatRep_apply]; rfl
  · intro j' _ hj'
    exact Finset.sum_eq_zero fun _ _ ↦ by
      simp [Matrix.kroneckerMap_apply, Matrix.one_apply_ne hj']
  · intro hj; exact False.elim (hj (Finset.mem_univ j))

/-- If every tube of $\mathcal{X}$ lies in $W_\rho$, then $\hat{\rho}(g)^\top$ commutes with
$\hat{X} = \mathrm{kronMatRep}\ M\ \mathcal{X}$. -/
theorem transpose_kronLiftRep_commute_kronMatRep {G : Type*} [Monoid G] {m n n₃ : ℕ}
    {M : Matrix (Fin n₃) (Fin n₃) ℝ} (hM : M ∈ Matrix.orthogonalGroup (Fin n₃) ℝ)
    {d : Fin m → ℕ} {hd : ∑ j : Fin m, d j = n₃}
    {ρ : G →* Matrix.GeneralLinearGroup (Fin n₃) ℝ}
    (hM_sa : IsSymmetryAdaptedMatrix (orthogonalToGL hM) d hd ρ)
    {g : G} (hρ : (ρ g : Matrix (Fin n₃) (Fin n₃) ℝ) ∈ Matrix.orthogonalGroup (Fin n₃) ℝ)
    {X : Fin n → Fin n → Fin n₃ → ℝ}
    (hX : ∀ i j : Fin n, tubeOf X i j ∈ equivariantTubeSubspace ℝ d hd (orthogonalToGL hM)) :
    (kronLiftRep n ρ g)ᵀ * kronMatRep M X = kronMatRep M X * (kronLiftRep n ρ g)ᵀ := by
  ext ⟨i, k⟩ ⟨j, l⟩
  rw [kronLiftRep_transpose, one_kronecker_mul_kronMatRep, kronMatRep_mul_one_kronecker,
    transpose_mul_tubalRep_eq_of_mem_equivariantTubeSubspace hM hM_sa hρ (hX i j)]

/-- Pointwise invariance of the spatial matrix representative: if every tube of $\mathcal{X}$
belongs to $W_\rho$, then $\hat{\rho}(g)^\top \hat{X} \hat{\rho}(g) = \hat{X}$. -/
theorem symMatrixAction_kronLiftRep_kronMatRep_eq {G : Type*} [Monoid G] {m n n₃ : ℕ}
    {M : Matrix (Fin n₃) (Fin n₃) ℝ} (hM : M ∈ Matrix.orthogonalGroup (Fin n₃) ℝ)
    {d : Fin m → ℕ} {hd : ∑ j : Fin m, d j = n₃}
    {ρ : G →* Matrix.GeneralLinearGroup (Fin n₃) ℝ}
    (hM_sa : IsSymmetryAdaptedMatrix (orthogonalToGL hM) d hd ρ)
    {g : G} (hρ : (ρ g : Matrix (Fin n₃) (Fin n₃) ℝ) ∈ Matrix.orthogonalGroup (Fin n₃) ℝ)
    {X : Fin n → Fin n → Fin n₃ → ℝ}
    (hX : ∀ i j : Fin n, tubeOf X i j ∈ equivariantTubeSubspace ℝ d hd (orthogonalToGL hM)) :
    symMatrixAction (kronLiftRep n ρ) g (kronMatRep M X) = kronMatRep M X := by
  have horth : (kronLiftRep n ρ g)ᵀ * kronLiftRep n ρ g = 1 :=
    (Matrix.mem_orthogonalGroup_iff' (A := kronLiftRep n ρ g)).mp
      (kronLiftRep_mem_orthogonalGroup n hρ)
  rw [symMatrixAction_apply, transpose_kronLiftRep_commute_kronMatRep hM hM_sa hρ hX,
    Matrix.mul_assoc, horth, Matrix.mul_one]

/-- Tubal inner-product trace chain: for $M \in \mathrm{O}_{n_3}(\mathbb{R})$ and real tubes
$\mathbf{a}, \mathbf{b}$, $\langle \mathbf{a}, \mathbf{b} \rangle$ equals the trace of
$\mathrm{diag}(M\,\mathrm{vec}(\mathbf{a}))\,\mathrm{diag}(M\,\mathrm{vec}(\mathbf{b}))$ and
$\mathrm{tr}(\mathrm{tubalRep}_M(\mathbf{a})\,\mathrm{tubalRep}_M(\mathbf{b}))$. -/
theorem dotProduct_vec_eq_trace_tubalRep_mul {n₃ : ℕ}
    {M : Matrix (Fin n₃) (Fin n₃) ℝ} (hM : M ∈ Matrix.orthogonalGroup (Fin n₃) ℝ)
    (a b : Fin 1 → Fin 1 → Fin n₃ → ℝ) :
    star (vec a) ⬝ᵥ vec b =
        (Matrix.diagonal (M *ᵥ vec a) * Matrix.diagonal (M *ᵥ vec b)).trace ∧
      (Matrix.diagonal (M *ᵥ vec a) * Matrix.diagonal (M *ᵥ vec b)).trace =
        (tubalRep M a * tubalRep M b).trace := by
  have hMMT : M * Mᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (A := M)).mp hM
  refine ⟨by
    simpa [tensorInner_def, Fin.sum_univ_one, dotProduct, mode3Prod_apply, vec_def,
      Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal] using
      (tensorInner_mode3Prod_orthogonal hM a b).symm, ?_⟩
  symm
  calc (tubalRep M a * tubalRep M b).trace
      = (Mᵀ * (Matrix.diagonal (M *ᵥ vec a) * Matrix.diagonal (M *ᵥ vec b)) * M).trace := by
          rw [tubalRep_orthogonal_eq hM a, tubalRep_orthogonal_eq hM b]
          congr 1
          calc Mᵀ * Matrix.diagonal (M *ᵥ vec a) * M * (Mᵀ * Matrix.diagonal (M *ᵥ vec b) * M)
              = Mᵀ * Matrix.diagonal (M *ᵥ vec a) * (M * Mᵀ) *
                  Matrix.diagonal (M *ᵥ vec b) * M := by simp only [Matrix.mul_assoc]
            _ = Mᵀ * (Matrix.diagonal (M *ᵥ vec a) * Matrix.diagonal (M *ᵥ vec b)) * M := by
                  rw [hMMT, Matrix.mul_one, Matrix.mul_assoc Mᵀ]
    _ = (M * (Mᵀ * (Matrix.diagonal (M *ᵥ vec a) * Matrix.diagonal (M *ᵥ vec b)))).trace :=
          Matrix.trace_mul_comm _ M
    _ = (Matrix.diagonal (M *ᵥ vec a) * Matrix.diagonal (M *ᵥ vec b)).trace := by
          rw [← Matrix.mul_assoc, hMMT, Matrix.one_mul]

/-- For $M \in \mathrm{O}_{n_3}(\mathbb{R})$ and arbitrary real tensors
$\mathcal{B}, \mathcal{X} \in \mathbb{R}^{n_1 \times n_2 \times n_3}$, the tensor inner product
equals the Frobenius inner product of their Kronecker matrix representatives. -/
theorem tensorInner_eq_trace_transpose_kronMatRep_mul {n₁ n₂ n₃ : ℕ}
    {M : Matrix (Fin n₃) (Fin n₃) ℝ} (hM : M ∈ Matrix.orthogonalGroup (Fin n₃) ℝ)
    (B X : Fin n₁ → Fin n₂ → Fin n₃ → ℝ) :
    tensorInner B X = ((kronMatRep M B)ᵀ * kronMatRep M X).trace := by
  have hMMT : M * Mᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (A := M)).mp hM
  let U₁ : Matrix (Fin n₁ × Fin n₃) (Fin n₁ × Fin n₃) ℝ :=
    (1 : Matrix (Fin n₁) (Fin n₁) ℝ) ⊗ₖ M
  let U₂ : Matrix (Fin n₂ × Fin n₃) (Fin n₂ × Fin n₃) ℝ :=
    (1 : Matrix (Fin n₂) (Fin n₂) ℝ) ⊗ₖ M
  have hU₁ : U₁ * U₁ᵀ = 1 := by
    dsimp [U₁]
    rw [transpose_one_kronecker, ← Matrix.mul_kronecker_mul, Matrix.mul_one, hMMT,
      Matrix.one_kronecker_one]
  have hU₂ : U₂ * U₂ᵀ = 1 := by
    dsimp [U₂]
    rw [transpose_one_kronecker, ← Matrix.mul_kronecker_mul, Matrix.mul_one, hMMT,
      Matrix.one_kronecker_one]
  have hrep (T : Fin n₁ → Fin n₂ → Fin n₃ → ℝ) : kronMatRep M T = U₁ᵀ * matM M T * U₂ := by
    rw [kronMatRep_eq_transpose_real hM]; dsimp [U₁, U₂]; rw [transpose_one_kronecker]
  have htr : ((kronMatRep M B)ᵀ * kronMatRep M X).trace = ((matM M B)ᵀ * matM M X).trace := by
    calc ((kronMatRep M B)ᵀ * kronMatRep M X).trace
        = (U₂ᵀ * ((matM M B)ᵀ * matM M X) * U₂).trace := by
            congr 1
            rw [hrep B, hrep X, Matrix.transpose_mul, Matrix.transpose_mul,
              Matrix.transpose_transpose]
            calc U₂ᵀ * ((matM M B)ᵀ * U₁) * (U₁ᵀ * matM M X * U₂)
                = U₂ᵀ * (matM M B)ᵀ * (U₁ * U₁ᵀ) * matM M X * U₂ := by
                    simp only [Matrix.mul_assoc]
              _ = U₂ᵀ * ((matM M B)ᵀ * matM M X) * U₂ := by
                    rw [hU₁, Matrix.mul_one, Matrix.mul_assoc U₂ᵀ]
      _ = (U₂ * (U₂ᵀ * ((matM M B)ᵀ * matM M X))).trace := Matrix.trace_mul_comm _ U₂
      _ = ((matM M B)ᵀ * matM M X).trace := by rw [← Matrix.mul_assoc, hU₂, Matrix.one_mul]
  rw [htr, ← tensorInner_mode3Prod_orthogonal hM B X, tensorInner_def]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply,
    Fintype.sum_prod_type, matM_apply, mode3Prod_apply, star_trivial]
  calc ∑ i : Fin n₁, ∑ j : Fin n₂, ∑ k : Fin n₃, (M *ᵥ B i j) k * (M *ᵥ X i j) k
      = ∑ j : Fin n₂, ∑ i : Fin n₁, ∑ k : Fin n₃, (M *ᵥ B i j) k * (M *ᵥ X i j) k :=
        Finset.sum_comm
    _ = ∑ j : Fin n₂, ∑ k : Fin n₃, ∑ i : Fin n₁, (M *ᵥ B i j) k * (M *ᵥ X i j) k :=
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    _ = ∑ j : Fin n₂, ∑ k : Fin n₃, ∑ i : Fin n₁, ∑ l : Fin n₃,
          (if l = k then (M *ᵥ B i j) l else 0) *
            (if l = k then (M *ᵥ X i j) l else 0) := by
        refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦
          Finset.sum_congr rfl fun i _ ↦ ?_
        symm
        rw [Finset.sum_eq_single k]
        · simp
        · intro l _ hlk; simp [hlk]
        · intro hk; exact False.elim (hk (Finset.mem_univ k))

/-- For $M \in \mathrm{O}_{n_3}(\mathbb{R})$ and $\star_M$-symmetric $\mathcal{B}$,
$\langle \mathcal{B}, \mathcal{X} \rangle = \mathrm{tr}(\hat{B}\hat{X})$. -/
theorem tensorInner_eq_trace_kronMatRep_mul {n n₃ : ℕ}
    {M : Matrix (Fin n₃) (Fin n₃) ℝ} (hM : M ∈ Matrix.orthogonalGroup (Fin n₃) ℝ)
    {B : Fin n → Fin n → Fin n₃ → ℝ} (hB : IsStarMHermitian M B)
    (X : Fin n → Fin n → Fin n₃ → ℝ) :
    tensorInner B X = (kronMatRep M B * kronMatRep M X).trace := by
  have htr : (kronMatRep M B)ᵀ = kronMatRep M B := by
    rw [← kronMatRep_starMConjTranspose_real hM B, (isStarMHermitian_iff M B).mp hB]
  rw [tensorInner_eq_trace_transpose_kronMatRep_mul hM B X, htr]

/-- Every matrix in the `kronMatRep M` image of an $M$-SDP feasible set is positive semidefinite
(and hence symmetric). -/
theorem posSemidef_of_mem_kronMatRep_msdpFeasibleSet {ι : Type*} {n n₃ : ℕ}
    {M : Matrix (Fin n₃) (Fin n₃) ℝ} (hM : M ∈ Matrix.orthogonalGroup (Fin n₃) ℝ)
    {A : ι → Fin n → Fin n → Fin n₃ → ℝ} {b : ι → ℝ}
    {Y : Matrix (Fin n × Fin n₃) (Fin n × Fin n₃) ℝ}
    (hY : Y ∈ kronMatRep M '' msdpFeasibleSet M A b) :
    Y.PosSemidef := by
  rcases hY with ⟨X, hX, rfl⟩
  rw [mem_msdpFeasibleSet_iff] at hX
  exact (isStarMPSD_iff_posSemidef_kronMatRep hM X).mp hX.1

/-- **Invariant $M$-SDP Theorem**: for an orthogonal representation $\rho$ with symmetry-adapted
orthogonal matrix $M \in \mathrm{O}_{n_3}(\mathbb{R})$, restricting any $M$-SDP feasible region to
tensors with tubes in $W_\rho$ yields an invariant matrix SDP under
$\hat{\rho}(g) = I_n \otimes \rho(g)$. -/
theorem isInvariantMatrixSDP_msdp_kronMatRep {G ι : Type*} [Monoid G] {m n n₃ : ℕ}
    {M : Matrix (Fin n₃) (Fin n₃) ℝ} (hM : M ∈ Matrix.orthogonalGroup (Fin n₃) ℝ)
    {d : Fin m → ℕ} {hd : ∑ j : Fin m, d j = n₃}
    {ρ : G →* Matrix.GeneralLinearGroup (Fin n₃) ℝ}
    (hM_sa : IsSymmetryAdaptedMatrix (orthogonalToGL hM) d hd ρ)
    (hρ_orth : ∀ g : G,
      (ρ g : Matrix (Fin n₃) (Fin n₃) ℝ) ∈ Matrix.orthogonalGroup (Fin n₃) ℝ)
    (C : Fin n → Fin n → Fin n₃ → ℝ)
    (A : ι → Fin n → Fin n → Fin n₃ → ℝ) (b : ι → ℝ) :
    IsInvariantMatrixSDP (kronLiftRep n ρ) (kronMatRep M C)
      (kronMatRep M '' {X ∈ msdpFeasibleSet M A b |
        ∀ i j : Fin n, tubeOf X i j ∈ equivariantTubeSubspace ℝ d hd (orthogonalToGL hM)}) := by
  refine isInvariantMatrixSDP_of_forall_fixed (kronMatRep M C) fun g Y hY ↦ ?_
  rcases hY with ⟨X, ⟨_, hW⟩, rfl⟩
  exact symMatrixAction_kronLiftRep_kronMatRep_eq hM hM_sa (hρ_orth g) hW

/-- Full matrix-SDP translation for an equivariant $M$-SDP with $\star_M$-symmetric cost and
constraint tensors: `kronMatRep M` maps cost and constraints to symmetric matrices, preserves all
inner products as matrix traces $\mathrm{tr}(\hat{B}\hat{X})$, maps feasible tensors into the PSD
cone, and yields an invariant matrix SDP under $\hat{\rho}(g) = I_n \otimes \rho(g)$. -/
theorem isSymm_and_isInvariantMatrixSDP_msdp_kronMatRep {G ι : Type*} [Monoid G] {m n n₃ : ℕ}
    {M : Matrix (Fin n₃) (Fin n₃) ℝ} (hM : M ∈ Matrix.orthogonalGroup (Fin n₃) ℝ)
    {d : Fin m → ℕ} {hd : ∑ j : Fin m, d j = n₃}
    {ρ : G →* Matrix.GeneralLinearGroup (Fin n₃) ℝ}
    (hM_sa : IsSymmetryAdaptedMatrix (orthogonalToGL hM) d hd ρ)
    (hρ_orth : ∀ g : G,
      (ρ g : Matrix (Fin n₃) (Fin n₃) ℝ) ∈ Matrix.orthogonalGroup (Fin n₃) ℝ)
    {C : Fin n → Fin n → Fin n₃ → ℝ} (hC : IsStarMHermitian M C)
    {A : ι → Fin n → Fin n → Fin n₃ → ℝ} (hA : ∀ ℓ : ι, IsStarMHermitian M (A ℓ))
    (b : ι → ℝ) :
    (kronMatRep M C).IsSymm ∧
      (∀ ℓ : ι, (kronMatRep M (A ℓ)).IsSymm) ∧
      (∀ X ∈ {X ∈ msdpFeasibleSet M A b |
          ∀ i j : Fin n, tubeOf X i j ∈ equivariantTubeSubspace ℝ d hd (orthogonalToGL hM)},
        (kronMatRep M X).PosSemidef ∧
          tensorInner C X = (kronMatRep M C * kronMatRep M X).trace ∧
          ∀ ℓ : ι, (kronMatRep M (A ℓ) * kronMatRep M X).trace = b ℓ) ∧
      IsInvariantMatrixSDP (kronLiftRep n ρ) (kronMatRep M C)
        (kronMatRep M '' {X ∈ msdpFeasibleSet M A b |
          ∀ i j : Fin n, tubeOf X i j ∈ equivariantTubeSubspace ℝ d hd (orthogonalToGL hM)}) := by
  have hCSym : (kronMatRep M C).IsSymm := by
    rw [Matrix.IsSymm, ← kronMatRep_starMConjTranspose_real hM C,
      (isStarMHermitian_iff M C).mp hC]
  have hASym : ∀ ℓ : ι, (kronMatRep M (A ℓ)).IsSymm := fun ℓ ↦ by
    rw [Matrix.IsSymm, ← kronMatRep_starMConjTranspose_real hM (A ℓ),
      (isStarMHermitian_iff M (A ℓ)).mp (hA ℓ)]
  refine ⟨hCSym, hASym, fun X ⟨hX, _⟩ ↦ ?_,
    isInvariantMatrixSDP_msdp_kronMatRep hM hM_sa hρ_orth C A b⟩
  rw [mem_msdpFeasibleSet_iff] at hX
  refine ⟨(isStarMPSD_iff_posSemidef_kronMatRep hM X).mp hX.1,
    tensorInner_eq_trace_kronMatRep_mul hM hC X, fun ℓ ↦ ?_⟩
  rw [← tensorInner_eq_trace_kronMatRep_mul hM (hA ℓ) X]; exact hX.2 ℓ

end TheoremInvariantSDP

/-! ### 4. $S_2$ Hadamard Example and Invariance Analysis -/

section ExampleInvariantSDP

/-- Every permutation matrix in `symGroupPermRep ℝ n` is orthogonal. -/
theorem symGroupPermRep_mem_orthogonalGroup {n : ℕ} (g : Equiv.Perm (Fin n)) :
    (symGroupPermRep ℝ n g : Matrix (Fin n) (Fin n) ℝ) ∈ Matrix.orthogonalGroup (Fin n) ℝ := by
  rw [Matrix.mem_orthogonalGroup_iff]; ext i j; rw [Matrix.mul_apply, Matrix.one_apply]
  have hent (a k : Fin n) :
      (symGroupPermRep ℝ n g : Matrix (Fin n) (Fin n) ℝ) a k = if g⁻¹ a = k then 1 else 0 := by
    have h1 := congrFun (symGroupPermRep_mulVec (𝕜 := ℝ) g (Pi.single k 1)) a
    simpa only [Matrix.mulVec, dotProduct, Pi.single_apply, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] using h1
  simp_rw [Matrix.transpose_apply, hent]; rw [Finset.sum_eq_single (g⁻¹ i)]
  · by_cases hij : i = j
    · subst hij
      rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h, ite_eq_left_iff.mpr fun h ↦ absurd rfl h,
        mul_one]
    · have hne : g⁻¹ j ≠ g⁻¹ i := fun h ↦ hij (g⁻¹.injective h.symm)
      rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h, ite_eq_right_iff.mpr fun h ↦ absurd h hne,
        ite_eq_right_iff.mpr fun h ↦ absurd h hij, mul_zero]
  · intro k _ hk; rw [ite_eq_right_iff.mpr fun h ↦ absurd h.symm hk, zero_mul]
  · intro hk; exact False.elim (hk (Finset.mem_univ _))

/-- Explicit swap matrix $\rho(\sigma) = \begin{bmatrix} 0 & 1 \\ 1 & 0 \end{bmatrix}$ for
$\sigma = (0\ 1) \in S_2$. -/
theorem symGroupPermRep_fin2_swap :
    (symGroupPermRep ℝ 2 (Equiv.swap 0 1) : Matrix (Fin 2) (Fin 2) ℝ) = !![0, 1; 1, 0] := by
  ext i j
  have h := congrFun (symGroupPermRep_mulVec (𝕜 := ℝ) (Equiv.swap (0 : Fin 2) 1)
    (Pi.single j 1)) i
  simp only [Matrix.mulVec, dotProduct, Pi.single_apply, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at h
  rw [h]; fin_cases i <;> fin_cases j <;> simp

private lemma perm_fin_two_eq_one_or_swap :
    ∀ g : Equiv.Perm (Fin 2), g = 1 ∨ g = Equiv.swap 0 1 := by decide

/-- Conjugating the $S_2$ swap matrix by `hadamard2` yields $\mathrm{diag}(1, -1)$. -/
theorem hadamard2_mul_symGroupPermRep_swap_mul_transpose :
    hadamard2 * (symGroupPermRep ℝ 2 (Equiv.swap 0 1) : Matrix (Fin 2) (Fin 2) ℝ) *
      hadamard2ᵀ = Matrix.diagonal ![1, -1] := by
  have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hinv : (1 / Real.sqrt 2) * (1 / Real.sqrt 2) = 1 / 2 := by
    rw [one_div, ← mul_inv, hsq, one_div]
  rw [symGroupPermRep_fin2_swap, hadamard2_transpose]; ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Matrix.mul_apply, Fin.sum_univ_two, hadamard2_apply,
      Matrix.diagonal_apply, Matrix.of_apply, Fin.isValue, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, ↓reduceIte, one_ne_zero, zero_ne_one]
  · calc (((1 / Real.sqrt 2) * 1 * 0 + (1 / Real.sqrt 2) * 1 * 1) * ((1 / Real.sqrt 2) * 1) +
          ((1 / Real.sqrt 2) * 1 * 1 + (1 / Real.sqrt 2) * 1 * 0) * ((1 / Real.sqrt 2) * 1))
        = 2 * ((1 / Real.sqrt 2) * (1 / Real.sqrt 2)) := by ring
      _ = 1 := by rw [hinv]; norm_num
  · ring
  · ring
  · calc (((1 / Real.sqrt 2) * 1 * 0 + (1 / Real.sqrt 2) * (-1) * 1) * ((1 / Real.sqrt 2) * 1) +
          ((1 / Real.sqrt 2) * 1 * 1 + (1 / Real.sqrt 2) * (-1) * 0) * ((1 / Real.sqrt 2) * (-1)))
        = -(2 * ((1 / Real.sqrt 2) * (1 / Real.sqrt 2))) := by ring
      _ = -1 := by rw [hinv]; norm_num

/-- For every $g \in S_2$, `hadamard2 * ρ(g) * hadamard2⁻¹` is diagonal. -/
theorem isDiag_hadamard2_conj_symGroupPermRep (g : Equiv.Perm (Fin 2)) :
    (hadamard2 * (symGroupPermRep ℝ 2 g : Matrix (Fin 2) (Fin 2) ℝ) * hadamard2⁻¹).IsDiag := by
  rw [Matrix.inv_eq_left_inv ((Matrix.mem_orthogonalGroup_iff' (A := hadamard2)).mp
    hadamard2_mem_orthogonalGroup)]
  rcases perm_fin_two_eq_one_or_swap g with rfl | rfl
  · rw [map_one, Matrix.GeneralLinearGroup.coe_one, Matrix.mul_one, hadamard2_transpose,
      hadamard2_mul_self]
    exact Matrix.isDiag_one
  · rw [hadamard2_mul_symGroupPermRep_swap_mul_transpose]; exact Matrix.isDiag_diagonal _

/-- Every tube $\mathbf{a} \in \mathbb{R}^{1 \times 1 \times 2}$ defines a
`symGroupPermRep ℝ 2`-equivariant $\star_H$-multiplication map for $H = \mathrm{hadamard2}$. -/
theorem isRepEquivariant_hadamard2_tubeStarM (a : Fin 1 → Fin 1 → Fin 2 → ℝ) :
    IsRepEquivariant (symGroupPermRep ℝ 2) (tubeStarM hadamard2 a) := by
  have h := (forall_isRepEquivariant_tubeStarM_iff_isDiag (symGroupPermRep ℝ 2)
    (orthogonalToGL hadamard2_mem_orthogonalGroup)).mpr
    (fun g ↦ by rw [coe_orthogonalToGL]; exact isDiag_hadamard2_conj_symGroupPermRep g) a
  rwa [coe_orthogonalToGL] at h

/-- Block dimension tuple `(1, 1)` for the $S_2$ permutation representation on $\mathbb{R}^2$. -/
abbrev sym2Dim : Fin 2 → ℕ := fun _ ↦ 1

/-- The $S_2$ block dimensions `(1, 1)` sum to `2`. -/
theorem sym2Dim_sum : ∑ j : Fin 2, sym2Dim j = 2 := by decide

/-- `hadamard2` is a symmetry-adapted orthogonal matrix for `symGroupPermRep ℝ 2` with block
dimensions `(1, 1)`. -/
theorem isSymmetryAdaptedMatrix_hadamard2 :
    IsSymmetryAdaptedMatrix (orthogonalToGL hadamard2_mem_orthogonalGroup)
      sym2Dim sym2Dim_sum (symGroupPermRep ℝ 2) := by
  have hblock : ∀ g : Equiv.Perm (Fin 2), IsBlockDiagBy sym2Dim sym2Dim_sum
      ((orthogonalToGL hadamard2_mem_orthogonalGroup : Matrix (Fin 2) (Fin 2) ℝ) *
        (symGroupPermRep ℝ 2 g : Matrix (Fin 2) (Fin 2) ℝ) *
        (orthogonalToGL hadamard2_mem_orthogonalGroup : Matrix (Fin 2) (Fin 2) ℝ)⁻¹) := by
    intro g; rw [isBlockDiagBy_iff]; intro j₁ j₂ hj r₁ r₂; rw [coe_orthogonalToGL]
    exact isDiag_hadamard2_conj_symGroupPermRep g
      (fun h ↦ hj (congrArg Sigma.fst ((blockEquiv sym2Dim sym2Dim_sum).injective h)))
  have hfin (j : Fin 2) : Module.finrank ℝ (Fin (sym2Dim j) → ℝ) = 1 :=
    Module.finrank_fin_fun (R := ℝ) (n := 1)
  exact ⟨hblock, fun j ↦ Representation.isIrreducible_of_finrank_eq_one _ (hfin j),
    fun j ↦ Representation.isOfRealType_of_finrank_eq_one _ (hfin j)⟩

/-- The two 1-dimensional irreducible constituents (trivial and sign) of `symGroupPermRep ℝ 2`
under `hadamard2` are non-isomorphic, confirming multiplicity one. -/
theorem pairwise_isEmpty_equiv_adaptedBlockRep_hadamard2 :
    Pairwise fun j₁ j₂ : Fin 2 ↦
      IsEmpty ((adaptedBlockRep (orthogonalToGL hadamard2_mem_orthogonalGroup) sym2Dim
        sym2Dim_sum (symGroupPermRep ℝ 2) isSymmetryAdaptedMatrix_hadamard2.blockDiag j₁).Equiv
        (adaptedBlockRep (orthogonalToGL hadamard2_mem_orthogonalGroup) sym2Dim sym2Dim_sum
          (symGroupPermRep ℝ 2) isSymmetryAdaptedMatrix_hadamard2.blockDiag j₂)) := by
  have h01 : IsEmpty ((adaptedBlockRep (orthogonalToGL hadamard2_mem_orthogonalGroup) sym2Dim
      sym2Dim_sum (symGroupPermRep ℝ 2) isSymmetryAdaptedMatrix_hadamard2.blockDiag 0).Equiv
      (adaptedBlockRep (orthogonalToGL hadamard2_mem_orthogonalGroup) sym2Dim sym2Dim_sum
        (symGroupPermRep ℝ 2) isSymmetryAdaptedMatrix_hadamard2.blockDiag 1)) := by
    refine ⟨fun e ↦ ?_⟩
    have hinv : hadamard2⁻¹ = hadamard2ᵀ :=
      Matrix.inv_eq_left_inv ((Matrix.mem_orthogonalGroup_iff' (A := hadamard2)).mp
        hadamard2_mem_orthogonalGroup)
    let v : Fin (sym2Dim 0) → ℝ := fun _ ↦ 1
    have hb0 : blockEquiv sym2Dim sym2Dim_sum ⟨0, 0⟩ = 0 := rfl
    have hb1 : blockEquiv sym2Dim sym2Dim_sum ⟨1, 0⟩ = 1 := rfl
    have h0 : adaptedBlockMatrix (orthogonalToGL hadamard2_mem_orthogonalGroup) sym2Dim
        sym2Dim_sum (symGroupPermRep ℝ 2) (Equiv.swap 0 1) 0 *ᵥ v = v := by
      ext r; rw [Subsingleton.elim r 0]
      simp [adaptedBlockMatrix_def, coe_orthogonalToGL, hinv,
        hadamard2_mul_symGroupPermRep_swap_mul_transpose, Matrix.mulVec, dotProduct, hb0, v]
    have h1 : (adaptedBlockMatrix (orthogonalToGL hadamard2_mem_orthogonalGroup) sym2Dim
        sym2Dim_sum (symGroupPermRep ℝ 2) (Equiv.swap 0 1) 1 *ᵥ e.toLinearMap v) 0 =
        -(e.toLinearMap v 0) := by
      simp [adaptedBlockMatrix_def, coe_orthogonalToGL, hinv,
        hadamard2_mul_symGroupPermRep_swap_mul_transpose, Matrix.mulVec, dotProduct, hb1]
    have heq := congrFun (LinearMap.congr_fun (e.isIntertwining' (Equiv.swap 0 1)) v) 0
    simp only [LinearMap.comp_apply, adaptedBlockRep_apply] at heq
    rw [h0] at heq
    have he0 : e.toLinearMap v 0 = 0 := by linarith [heq.trans h1]
    have hev : e v = e 0 := by
      ext r; rw [Subsingleton.elim r 0, map_zero, Pi.zero_apply]; exact he0
    exact one_ne_zero (congrFun (e.injective hev) 0)
  intro j₁ j₂ hj
  fin_cases j₁ <;> fin_cases j₂
  · exact absurd rfl hj
  · exact h01
  · exact ⟨fun e ↦ h01.false e.symm⟩
  · exact absurd rfl hj

/-- For the $S_2$ swap representation with $H = \mathrm{hadamard2}$, the equivariant tube subspace
$W_\rho$ is the entire tube space $\mathbb{R}^{1 \times 1 \times 2}$. -/
theorem equivariantTubeSubspace_hadamard2_eq_top :
    equivariantTubeSubspace ℝ sym2Dim sym2Dim_sum
      (orthogonalToGL hadamard2_mem_orthogonalGroup) = ⊤ := by
  rw [Submodule.eq_top_iff']; intro a
  apply (isRepEquivariant_tubeStarM_iff_mem_equivariantTubeSubspace
    isSymmetryAdaptedMatrix_hadamard2 a).mp
  rw [coe_orthogonalToGL]; exact isRepEquivariant_hadamard2_tubeStarM a

/-- Consequently, $\mathrm{PSD}_H^2 \cap U = \mathrm{PSD}_H^2$ for $H = \mathrm{hadamard2}$. -/
theorem setOf_isStarMPSD_inter_equivariantSymTensorSet_hadamard2 :
    {X : Fin 2 → Fin 2 → Fin 2 → ℝ | IsStarMPSD hadamard2 X} ∩
      equivariantSymTensorSet hadamard2_mem_orthogonalGroup sym2Dim sym2Dim_sum =
      {X : Fin 2 → Fin 2 → Fin 2 → ℝ | IsStarMPSD hadamard2 X} := by
  ext X
  simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, mem_equivariantSymTensorSet_iff,
    equivariantTubeSubspace_hadamard2_eq_top, Submodule.mem_top, implies_true, and_true]
  exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, h.isStarMHermitian⟩⟩

/-- The parameterized $2 \times 2 \times 2$ tensor $\mathcal{X}(x_1, x_2, y_1, y_2)$ with frontal
slices $\begin{bmatrix} x_1 & 1 \\ 1 & y_1 \end{bmatrix}$ and
$\begin{bmatrix} x_2 & 1 \\ 1 & y_2 \end{bmatrix}$. -/
def exInvariantTensor (x₁ x₂ y₁ y₂ : ℝ) : Fin 2 → Fin 2 → Fin 2 → ℝ :=
  fun i j k ↦
    if k = 0 then if i = 0 then (if j = 0 then x₁ else 1) else (if j = 0 then 1 else y₁)
    else if i = 0 then (if j = 0 then x₂ else 1) else (if j = 0 then 1 else y₂)
theorem exInvariantTensor_def (x₁ x₂ y₁ y₂ : ℝ) :
    exInvariantTensor x₁ x₂ y₁ y₂ = fun i j k ↦
      if k = 0 then if i = 0 then (if j = 0 then x₁ else 1) else (if j = 0 then 1 else y₁)
      else if i = 0 then (if j = 0 then x₂ else 1) else (if j = 0 then 1 else y₂) := by rfl
@[simp, grind =] theorem exInvariantTensor_apply (x₁ x₂ y₁ y₂ : ℝ) (i j k : Fin 2) :
    exInvariantTensor x₁ x₂ y₁ y₂ i j k =
      if k = 0 then if i = 0 then (if j = 0 then x₁ else 1) else (if j = 0 then 1 else y₁)
      else if i = 0 then (if j = 0 then x₂ else 1) else (if j = 0 then 1 else y₂) := by rfl
@[simp] theorem frontalSlice_exInvariantTensor_zero (x₁ x₂ y₁ y₂ : ℝ) :
    frontalSlice (exInvariantTensor x₁ x₂ y₁ y₂) 0 = !![x₁, 1; 1, y₁] := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl
@[simp] theorem frontalSlice_exInvariantTensor_one (x₁ x₂ y₁ y₂ : ℝ) :
    frontalSlice (exInvariantTensor x₁ x₂ y₁ y₂) 1 = !![x₂, 1; 1, y₂] := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

/-- `exInvariantTensor x₁ x₂ y₁ y₂` is $\star_M$-symmetric for any invertible $M$. -/
theorem isStarMHermitian_exInvariantTensor {M : Matrix (Fin 2) (Fin 2) ℝ} (hM : IsUnit M)
    (x₁ x₂ y₁ y₂ : ℝ) :
    IsStarMHermitian M (exInvariantTensor x₁ x₂ y₁ y₂) := by
  rw [isStarMHermitian_real_iff hM]
  intro i j k; fin_cases i <;> fin_cases j <;> fin_cases k <;> rfl

/-- First transformed frontal slice of `exInvariantTensor x₁ x₂ y₁ y₂` under `hadamard2`
($\alpha = 1 / \sqrt{2}$):
$\begin{bmatrix} \alpha(x_1 + x_2) & 2\alpha \\ 2\alpha & \alpha(y_1 + y_2) \end{bmatrix}$. -/
theorem frontalSlice_mode3Prod_exInvariantTensor_hadamard2_zero (x₁ x₂ y₁ y₂ : ℝ) :
    frontalSlice (mode3Prod (exInvariantTensor x₁ x₂ y₁ y₂) hadamard2) 0 =
      !![(1 / Real.sqrt 2) * (x₁ + x₂), 2 * (1 / Real.sqrt 2);
        2 * (1 / Real.sqrt 2), (1 / Real.sqrt 2) * (y₁ + y₂)] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, frontalSlice_apply, mode3Prod_apply_eq_sum,
      Fin.sum_univ_two, hadamard2_apply, exInvariantTensor_apply, Fin.isValue, ↓reduceIte,
      one_ne_zero, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one] <;> ring

/-- Second transformed frontal slice of `exInvariantTensor x₁ x₂ y₁ y₂` under `hadamard2`
($\alpha = 1 / \sqrt{2}$):
$\begin{bmatrix} \alpha(x_1 - x_2) & 0 \\ 0 & \alpha(y_1 - y_2) \end{bmatrix}$. -/
theorem frontalSlice_mode3Prod_exInvariantTensor_hadamard2_one (x₁ x₂ y₁ y₂ : ℝ) :
    frontalSlice (mode3Prod (exInvariantTensor x₁ x₂ y₁ y₂) hadamard2) 1 =
      !![(1 / Real.sqrt 2) * (x₁ - x₂), 0;
        0, (1 / Real.sqrt 2) * (y₁ - y₂)] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, frontalSlice_apply, mode3Prod_apply_eq_sum,
      Fin.sum_univ_two, hadamard2_apply, exInvariantTensor_apply, Fin.isValue, ↓reduceIte,
      one_ne_zero, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one] <;> ring

/-- Spatial and transform-domain objective evaluation:
$\langle \mathcal{I}, \mathcal{X} \rangle = \langle \widehat{\mathcal{I}}, \widehat{\mathcal{X}}
\rangle = x_1 + x_2 + y_1 + y_2$. -/
theorem tensorInner_faceId_exInvariantTensor (x₁ x₂ y₁ y₂ : ℝ) :
    tensorInner (faceId 2 2 ℝ) (exInvariantTensor x₁ x₂ y₁ y₂) =
        tensorInner (mode3Prod (faceId 2 2 ℝ) hadamard2)
          (mode3Prod (exInvariantTensor x₁ x₂ y₁ y₂) hadamard2) ∧
      tensorInner (faceId 2 2 ℝ) (exInvariantTensor x₁ x₂ y₁ y₂) = x₁ + x₂ + y₁ + y₂ := by
  refine ⟨(tensorInner_mode3Prod_orthogonal hadamard2_mem_orthogonalGroup _ _).symm, ?_⟩
  simp only [tensorInner_def, Fin.sum_univ_two, faceId_apply, exInvariantTensor_apply,
    Fin.isValue, ↓reduceIte, one_ne_zero, zero_ne_one, star_trivial]
  ring

private lemma posSemidef_fin2_symm_iff {S : Matrix (Fin 2) (Fin 2) ℝ} (hSym : S 0 1 = S 1 0) :
    S.PosSemidef ↔ 0 ≤ S 0 0 ∧ 0 ≤ S 1 1 ∧ 0 ≤ S 0 0 * S 1 1 - S 0 1 ^ 2 := by
  refine ⟨fun hPSD ↦ ?_, fun ⟨ha, hc, hdet⟩ ↦ ?_⟩
  · have ha : 0 ≤ S 0 0 := by
      simpa [dotProduct, Matrix.mulVec, Fin.sum_univ_two] using
        hPSD.dotProduct_mulVec_nonneg ![1, 0]
    have hc : 0 ≤ S 1 1 := by
      simpa [dotProduct, Matrix.mulVec, Fin.sum_univ_two] using
        hPSD.dotProduct_mulVec_nonneg ![0, 1]
    refine ⟨ha, hc, ?_⟩
    by_cases ha0 : S 0 0 = 0
    · by_cases hc0 : S 1 1 = 0
      · have hq := hPSD.dotProduct_mulVec_nonneg ![1, -S 0 1]
        simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, Pi.star_apply, star_trivial,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, ← hSym] at hq
        nlinarith
      · have hc_pos : 0 < S 1 1 := lt_of_le_of_ne hc (Ne.symm hc0)
        have hq := hPSD.dotProduct_mulVec_nonneg ![S 1 1, -S 0 1]
        simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, Pi.star_apply, star_trivial,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, ← hSym] at hq
        nlinarith
    · have ha_pos : 0 < S 0 0 := lt_of_le_of_ne ha (Ne.symm ha0)
      have hq := hPSD.dotProduct_mulVec_nonneg ![-S 0 1, S 0 0]
      simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, Pi.star_apply, star_trivial,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, ← hSym] at hq
      nlinarith
  · have hHerm : S.IsHermitian := by ext i j; fin_cases i <;> fin_cases j <;> simp [hSym]
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hHerm fun v ↦ ?_
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, Pi.star_apply, star_trivial, ← hSym]
    by_cases ha0 : S 0 0 = 0
    · have hb0 : S 0 1 = 0 := by nlinarith
      rw [ha0, hb0]; nlinarith [sq_nonneg (v 1)]
    · have ha_pos : 0 < S 0 0 := lt_of_le_of_ne ha (Ne.symm ha0)
      have hsq : 0 ≤ (S 0 0 * v 0 + S 0 1 * v 1) ^ 2 + (S 0 0 * S 1 1 - S 0 1 ^ 2) * v 1 ^ 2 :=
        add_nonneg (sq_nonneg _) (mul_nonneg hdet (sq_nonneg _))
      nlinarith

/-- Explicit algebraic characterization of $\mathcal{X}(x_1, x_2, y_1, y_2) \succeq_H 0$ for
$H = \mathrm{hadamard2}$. -/
theorem isStarMPSD_hadamard2_exInvariantTensor_iff (x₁ x₂ y₁ y₂ : ℝ) :
    IsStarMPSD hadamard2 (exInvariantTensor x₁ x₂ y₁ y₂) ↔
      0 ≤ x₁ + x₂ ∧ 0 ≤ y₁ + y₂ ∧ 4 ≤ (x₁ + x₂) * (y₁ + y₂) ∧ x₂ ≤ x₁ ∧ y₂ ≤ y₁ := by
  have hα : 0 < (1 : ℝ) / Real.sqrt 2 := div_pos one_pos (Real.sqrt_pos.mpr (by norm_num))
  have hα2 : ((1 : ℝ) / Real.sqrt 2) ^ 2 = 1 / 2 := by
    rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]
  rw [isStarMPSD_iff_forall_posSemidef_frontalSlice hadamard2_mem_orthogonalGroup,
    Fin.forall_fin_two, frontalSlice_mode3Prod_exInvariantTensor_hadamard2_zero,
    frontalSlice_mode3Prod_exInvariantTensor_hadamard2_one,
    posSemidef_fin2_symm_iff rfl, posSemidef_fin2_symm_iff rfl]
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  have hdet_eq :
      (1 / Real.sqrt 2) * (x₁ + x₂) * ((1 / Real.sqrt 2) * (y₁ + y₂)) -
        (2 * (1 / Real.sqrt 2)) ^ 2 =
      ((1 / Real.sqrt 2) ^ 2) * ((x₁ + x₂) * (y₁ + y₂) - 4) := by ring
  rw [hdet_eq, hα2]
  refine ⟨fun ⟨⟨hxsum, hysum, hdet0⟩, ⟨hxdiff, hydiff, _⟩⟩ ↦
    ⟨nonneg_of_mul_nonneg_right hxsum hα, nonneg_of_mul_nonneg_right hysum hα, by linarith,
      by linarith [nonneg_of_mul_nonneg_right hxdiff hα],
      by linarith [nonneg_of_mul_nonneg_right hydiff hα]⟩,
    fun ⟨hxsum, hysum, hprod, hxle, hyle⟩ ↦ ?_⟩
  have hxdiff : 0 ≤ x₁ - x₂ := by linarith
  have hydiff : 0 ≤ y₁ - y₂ := by linarith
  exact ⟨⟨mul_nonneg hα.le hxsum, mul_nonneg hα.le hysum, by linarith⟩,
    ⟨mul_nonneg hα.le hxdiff, mul_nonneg hα.le hydiff,
      by simpa using mul_nonneg (mul_nonneg hα.le hxdiff) (mul_nonneg hα.le hydiff)⟩⟩

/-- The mode-3 swap action $\sigma \cdot \mathcal{X}$ permutes $(x_1, x_2, y_1, y_2)$ to
$(x_2, x_1, y_2, y_1)$. -/
theorem repMode3Action_swap_exInvariantTensor (x₁ x₂ y₁ y₂ : ℝ) :
    repMode3Action (symGroupPermRep ℝ 2) (Equiv.swap 0 1) (exInvariantTensor x₁ x₂ y₁ y₂) =
      exInvariantTensor x₂ x₁ y₂ y₁ := by
  ext i j k; rw [repMode3Action_apply, symGroupPermRep_mulVec]
  fin_cases i <;> fin_cases j <;> fin_cases k <;> simp

/-- For all $g \in S_2$ and all $x_1, x_2, y_1, y_2$,
`kronMatRep hadamard2 (exInvariantTensor x₁ x₂ y₁ y₂)` is pointwise fixed under conjugation by
$\hat{\rho}(g) = I_2 \otimes \rho(g)$. -/
theorem symMatrixAction_kronLiftRep_kronMatRep_exInvariantTensor (g : Equiv.Perm (Fin 2))
    (x₁ x₂ y₁ y₂ : ℝ) :
    symMatrixAction (kronLiftRep 2 (symGroupPermRep ℝ 2)) g
      (kronMatRep hadamard2 (exInvariantTensor x₁ x₂ y₁ y₂)) =
      kronMatRep hadamard2 (exInvariantTensor x₁ x₂ y₁ y₂) :=
  symMatrixAction_kronLiftRep_kronMatRep_eq hadamard2_mem_orthogonalGroup
    isSymmetryAdaptedMatrix_hadamard2 (symGroupPermRep_mem_orthogonalGroup g)
    (fun _ _ ↦ by simp [equivariantTubeSubspace_hadamard2_eq_top])

/-- The `kronMatRep hadamard2` image of the feasible region of `exInvariantTensor` is an
invariant matrix SDP under $\hat{\rho}(g) = I_2 \otimes \rho(g)$. -/
theorem isInvariantMatrixSDP_exInvariantTensor_kronMatRep :
    IsInvariantMatrixSDP (kronLiftRep 2 (symGroupPermRep ℝ 2))
      (kronMatRep hadamard2 (faceId 2 2 ℝ))
      (kronMatRep hadamard2 '' {X | ∃ x₁ x₂ y₁ y₂ : ℝ,
        X = exInvariantTensor x₁ x₂ y₁ y₂ ∧ IsStarMPSD hadamard2 X}) := by
  refine isInvariantMatrixSDP_of_forall_fixed _ fun g Y hY ↦ ?_
  rcases hY with ⟨_, ⟨x₁, x₂, y₁, y₂, rfl, _⟩, rfl⟩
  exact symMatrixAction_kronLiftRep_kronMatRep_exInvariantTensor g x₁ x₂ y₁ y₂

/-- Basis-change and `Equiv.prodComm` relation between `kronMatRep M X` and
`bdiag (mode3Prod X M)` for any orthogonal $M \in \mathrm{O}_{n_3}(\mathbb{R})$. -/
theorem bdiag_mode3Prod_eq_submatrix_prodComm_kronMatRep {n n₃ : ℕ}
    {M : Matrix (Fin n₃) (Fin n₃) ℝ} (hM : M ∈ Matrix.orthogonalGroup (Fin n₃) ℝ)
    (X : Fin n → Fin n → Fin n₃ → ℝ) :
    bdiag (mode3Prod X M) =
      (((1 : Matrix (Fin n) (Fin n) ℝ) ⊗ₖ M) * kronMatRep M X *
        ((1 : Matrix (Fin n) (Fin n) ℝ) ⊗ₖ Mᵀ)).submatrix
        (Equiv.prodComm (Fin n₃) (Fin n)) (Equiv.prodComm (Fin n₃) (Fin n)) := by
  have hL : ((1 : Matrix (Fin n) (Fin n) ℝ) ⊗ₖ M) *
      ((1 : Matrix (Fin n) (Fin n) ℝ) ⊗ₖ Mᵀ) = 1 := by
    rw [← Matrix.mul_kronecker_mul, Matrix.mul_one,
      (Matrix.mem_orthogonalGroup_iff (A := M)).mp hM, Matrix.one_kronecker_one]
  have hmatM : ((1 : Matrix (Fin n) (Fin n) ℝ) ⊗ₖ M) * kronMatRep M X *
      ((1 : Matrix (Fin n) (Fin n) ℝ) ⊗ₖ Mᵀ) = matM M X := by
    rw [kronMatRep_eq_transpose_real hM]
    calc ((1 : Matrix (Fin n) (Fin n) ℝ) ⊗ₖ M) *
          (((1 : Matrix (Fin n) (Fin n) ℝ) ⊗ₖ Mᵀ) * matM M X *
            ((1 : Matrix (Fin n) (Fin n) ℝ) ⊗ₖ M)) *
          ((1 : Matrix (Fin n) (Fin n) ℝ) ⊗ₖ Mᵀ)
        = (((1 : Matrix (Fin n) (Fin n) ℝ) ⊗ₖ M) * ((1 : Matrix (Fin n) (Fin n) ℝ) ⊗ₖ Mᵀ)) *
            matM M X *
            (((1 : Matrix (Fin n) (Fin n) ℝ) ⊗ₖ M) * ((1 : Matrix (Fin n) (Fin n) ℝ) ⊗ₖ Mᵀ)) := by
          simp only [Matrix.mul_assoc]
      _ = matM M X := by rw [hL, Matrix.one_mul, Matrix.mul_one]
  rw [hmatM]; ext ⟨k₁, i⟩ ⟨k₂, j⟩; simp [bdiag_apply, matM_apply, mode3Prod_apply]

/-- Conjugating $\hat{\rho}(g) = I_n \otimes \rho(g)$ by $I_n \otimes M^\top$ and permuting
factors via `Equiv.prodComm` yields $(M \rho(g) M^\top) \otimes I_n$. -/
theorem submatrix_prodComm_conj_kronLiftRep {G : Type*} [Monoid G] (n : ℕ) {n₃ : ℕ}
    (M : Matrix (Fin n₃) (Fin n₃) ℝ) (ρ : G →* Matrix.GeneralLinearGroup (Fin n₃) ℝ) (g : G) :
    (((1 : Matrix (Fin n) (Fin n) ℝ) ⊗ₖ M) * kronLiftRep n ρ g *
      ((1 : Matrix (Fin n) (Fin n) ℝ) ⊗ₖ Mᵀ)).submatrix
      (Equiv.prodComm (Fin n₃) (Fin n)) (Equiv.prodComm (Fin n₃) (Fin n)) =
      (M * (ρ g : Matrix (Fin n₃) (Fin n₃) ℝ) * Mᵀ) ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℝ) := by
  rw [kronLiftRep_apply, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
    Matrix.mul_one, Matrix.one_mul]
  ext ⟨k₁, i⟩ ⟨k₂, j⟩; simp [Matrix.kroneckerMap_apply, mul_comm]

/-- In the transform domain, $\mathrm{bdiag}(\mathcal{X} \times_3 H)$ is pointwise fixed under
conjugation by $\mathrm{diag}(1, -1) \otimes I_2 = (H \rho(\sigma) H^\top) \otimes I_2$. -/
theorem symMatrixAction_diagonal_one_neg_one_bdiag_exInvariantTensor (x₁ x₂ y₁ y₂ : ℝ) :
    ((Matrix.diagonal ![1, -1] : Matrix (Fin 2) (Fin 2) ℝ) ⊗ₖ
        (1 : Matrix (Fin 2) (Fin 2) ℝ))ᵀ *
      bdiag (mode3Prod (exInvariantTensor x₁ x₂ y₁ y₂) hadamard2) *
      ((Matrix.diagonal ![1, -1] : Matrix (Fin 2) (Fin 2) ℝ) ⊗ₖ
        (1 : Matrix (Fin 2) (Fin 2) ℝ)) =
      bdiag (mode3Prod (exInvariantTensor x₁ x₂ y₁ y₂) hadamard2) := by
  ext ⟨k₁, i⟩ ⟨k₂, j⟩
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.transpose_apply,
    Matrix.kroneckerMap_apply, Matrix.diagonal_apply, Matrix.one_apply, bdiag_apply]
  fin_cases k₁ <;> fin_cases k₂ <;> fin_cases i <;> fin_cases j <;> simp

/-- The `bdiag` transform-domain matrix SDP of `exInvariantTensor` is invariant under the induced
representation $g \mapsto (H \rho(g) H^\top) \otimes I_2$. -/
theorem isInvariantMatrixSDP_exInvariantTensor_bdiag :
    IsInvariantMatrixSDP
      (fun g : Equiv.Perm (Fin 2) ↦
        (hadamard2 * (symGroupPermRep ℝ 2 g : Matrix (Fin 2) (Fin 2) ℝ) * hadamard2ᵀ) ⊗ₖ
          (1 : Matrix (Fin 2) (Fin 2) ℝ))
      (bdiag (mode3Prod (faceId 2 2 ℝ) hadamard2))
      ((fun X ↦ bdiag (mode3Prod X hadamard2)) ''
        {X | ∃ x₁ x₂ y₁ y₂ : ℝ, X = exInvariantTensor x₁ x₂ y₁ y₂ ∧ IsStarMPSD hadamard2 X}) := by
  refine isInvariantMatrixSDP_of_forall_fixed _ fun g Y hY ↦ ?_
  rcases hY with ⟨_, ⟨x₁, x₂, y₁, y₂, rfl, _⟩, rfl⟩
  rcases perm_fin_two_eq_one_or_swap g with rfl | rfl
  · simp [symMatrixAction_apply, hadamard2_transpose, hadamard2_mul_self]
  · rw [symMatrixAction_apply, hadamard2_mul_symGroupPermRep_swap_mul_transpose]
    exact symMatrixAction_diagonal_one_neg_one_bdiag_exInvariantTensor x₁ x₂ y₁ y₂

/-- At $(x_1, x_2, y_1, y_2) = (2, 0, 2, 0)$, `exInvariantTensor 2 0 2 0` is $\star_H$-PSD,
whereas its mode-3 $\sigma$-permuted image `exInvariantTensor 0 2 0 2` is not $\star_H$-PSD. -/
theorem exInvariantTensor_two_zero_psd_not_perm_psd :
    IsStarMPSD hadamard2 (exInvariantTensor 2 0 2 0) ∧
      repMode3Action (symGroupPermRep ℝ 2) (Equiv.swap 0 1) (exInvariantTensor 2 0 2 0) =
        exInvariantTensor 0 2 0 2 ∧
      ¬ IsStarMPSD hadamard2 (exInvariantTensor 0 2 0 2) :=
  ⟨by rw [isStarMPSD_hadamard2_exInvariantTensor_iff]; norm_num,
    repMode3Action_swap_exInvariantTensor 2 0 2 0,
    by rw [isStarMPSD_hadamard2_exInvariantTensor_iff]; norm_num⟩

/-- The feasible region $\mathcal{X} \succeq_H 0$ of `exInvariantTensor` is not invariant under
the coordinate permutation $(x_1, x_2, y_1, y_2) \mapsto (x_2, x_1, y_2, y_1)$ induced by
`repMode3Action`. -/
theorem exists_exInvariantTensor_psd_not_perm_psd :
    ∃ x₁ x₂ y₁ y₂ : ℝ,
      IsStarMPSD hadamard2 (exInvariantTensor x₁ x₂ y₁ y₂) ∧
        repMode3Action (symGroupPermRep ℝ 2) (Equiv.swap 0 1)
          (exInvariantTensor x₁ x₂ y₁ y₂) = exInvariantTensor x₂ x₁ y₂ y₁ ∧
        ¬ IsStarMPSD hadamard2
          (repMode3Action (symGroupPermRep ℝ 2) (Equiv.swap 0 1)
            (exInvariantTensor x₁ x₂ y₁ y₂)) := by
  obtain ⟨hpsd, hswap, hnpsd⟩ := exInvariantTensor_two_zero_psd_not_perm_psd
  exact ⟨2, 0, 2, 0, hpsd, hswap, by rwa [hswap]⟩

/-- At $(x_1, x_2, y_1, y_2) = (3, 1, 2, 0)$, `exInvariantTensor 3 1 2 0` is $\star_H$-PSD, yet
`bdiag (mode3Prod (exInvariantTensor 3 1 2 0) hadamard2)` is fixed neither under conjugation by
$I_2 \otimes \rho(\sigma)$ nor under conjugation by $\rho(\sigma) \otimes I_2$. -/
theorem exInvariantTensor_three_one_two_zero_bdiag_not_kronLift_invariant :
    IsStarMPSD hadamard2 (exInvariantTensor 3 1 2 0) ∧
      symMatrixAction (kronLiftRep 2 (symGroupPermRep ℝ 2)) (Equiv.swap 0 1)
        (bdiag (mode3Prod (exInvariantTensor 3 1 2 0) hadamard2)) ≠
        bdiag (mode3Prod (exInvariantTensor 3 1 2 0) hadamard2) ∧
      ((symGroupPermRep ℝ 2 (Equiv.swap 0 1) : Matrix (Fin 2) (Fin 2) ℝ) ⊗ₖ
          (1 : Matrix (Fin 2) (Fin 2) ℝ))ᵀ *
        bdiag (mode3Prod (exInvariantTensor 3 1 2 0) hadamard2) *
        ((symGroupPermRep ℝ 2 (Equiv.swap 0 1) : Matrix (Fin 2) (Fin 2) ℝ) ⊗ₖ
          (1 : Matrix (Fin 2) (Fin 2) ℝ)) ≠
        bdiag (mode3Prod (exInvariantTensor 3 1 2 0) hadamard2) := by
  have hα : (1 : ℝ) / Real.sqrt 2 ≠ 0 :=
    (div_pos one_pos (Real.sqrt_pos.mpr (by norm_num))).ne'
  refine ⟨by rw [isStarMPSD_hadamard2_exInvariantTensor_iff]; norm_num, fun h1 ↦ ?_, fun h2 ↦ ?_⟩
  · have hent := congrFun (congrFun h1 (0, 0)) (0, 0)
    simp only [symMatrixAction_apply, kronLiftRep_apply, symGroupPermRep_fin2_swap,
      Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two, Matrix.transpose_apply,
      Matrix.kroneckerMap_apply, Matrix.one_apply, bdiag_apply, mode3Prod_apply_eq_sum,
      hadamard2_apply, exInvariantTensor_apply, Matrix.of_apply, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, ↓reduceIte,
      one_ne_zero, zero_ne_one] at hent
    exact hα (by linarith)
  · have hent := congrFun (congrFun h2 (0, 0)) (0, 0)
    simp only [symGroupPermRep_fin2_swap, Matrix.mul_apply, Fintype.sum_prod_type,
      Fin.sum_univ_two, Matrix.transpose_apply, Matrix.kroneckerMap_apply, Matrix.one_apply,
      bdiag_apply, mode3Prod_apply_eq_sum, hadamard2_apply, exInvariantTensor_apply,
      Matrix.of_apply, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, ↓reduceIte, one_ne_zero, zero_ne_one] at hent
    exact hα (by linarith)

/-- There exists a $\star_H$-PSD tensor of the form `exInvariantTensor x₁ x₂ y₁ y₂` whose
transform-domain block diagonalization `bdiag (mode3Prod X hadamard2)` is not invariant under
`kronLiftRep 2 (symGroupPermRep ℝ 2)`. -/
theorem exists_exInvariantTensor_psd_bdiag_not_kronLift_invariant :
    ∃ x₁ x₂ y₁ y₂ : ℝ,
      IsStarMPSD hadamard2 (exInvariantTensor x₁ x₂ y₁ y₂) ∧
        symMatrixAction (kronLiftRep 2 (symGroupPermRep ℝ 2)) (Equiv.swap 0 1)
          (bdiag (mode3Prod (exInvariantTensor x₁ x₂ y₁ y₂) hadamard2)) ≠
          bdiag (mode3Prod (exInvariantTensor x₁ x₂ y₁ y₂) hadamard2) := by
  obtain ⟨hpsd, hne1, _⟩ := exInvariantTensor_three_one_two_zero_bdiag_not_kronLift_invariant
  exact ⟨3, 1, 2, 0, hpsd, hne1⟩

end ExampleInvariantSDP

end Papers.arxiv_2507_12729
