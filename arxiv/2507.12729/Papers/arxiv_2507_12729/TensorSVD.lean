module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Alex Dunbar, Elizabeth Newman, "Tensor-Tensor Products, Group Representations, and Semidefinite
Programming", arXiv:2507.12729 (2025-07-17), https://arxiv.org/abs/2507.12729. Original paper
copyright (c) 2025 Alex Dunbar and Elizabeth Newman, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv-2507.12729/README.md. -/

public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Spectrum
public import Papers.arxiv_2507_12729.TensorProduct
public import TauCeti.Analysis.InnerProductSpace.SingularValues

import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.SingularValues

/-!
# Tensor $\star_M$-SVD, $\star_M$-Rank, and Symmetric $\star_M$-SVD Repairs

Formalization of `\label{thm:SVD}`, `\label{eq:facewise_svd}`, `\label{def:starm_rank}`, and
the symmetric $\star_M$-SVD remark from `main.tex`
(`arXiv:2507.12729v1`, Section `\label{sec:notation}`), verified under standard Lean axioms.

## Main declarations

* **Matrix SVD**: `rectDiag`, `exists_ordered_matrix_svd`,
  `singularValues_toEuclideanLin_of_ordered_matrix_svd`, `exists_unitary_spectral_of_isHermitian`.
* **Tensor $\star_M$-SVD & $\star_M$-Rank**: `IsOrderedStarMSVD`, `exists_starMSVD`,
  `exists_ordered_starMSVD`, `IsOrderedStarMSVD.singularValues_eq`, `starMRank`,
  `starMRank_le_min`, `starMRank_eq_sup_rank`, `starMRank_eq_card_nonzero_singularTube`.
* **Errata & Repairs**: `exists_starMId_literalRankSetCard_ne_starMRank` (the literal set in
  `\label{def:starm_rank}` collapses $\mathcal{I}_I \in \mathbb{R}^{2\times 2\times 2}$ to $1$
  instead of $2$), `exists_starMHermitian_real_no_same_unitary_svd` ($\mathcal{U} = \mathcal{V}$
  with nonnegative $\mathcal{S}$ fails for $n = n_3 = 1$, $M = 1$, $\mathcal{A} = -1$),
  `exists_starMSVD_of_slicewise_posSemidef` (PSD repair), and
  `exists_starM_spectral_of_isStarMHermitian` ($\star_M$-spectral repair).
-/

public section

open scoped Matrix ComplexOrder

namespace Papers.arxiv_2507_12729

/-! ### 1. Rectangular Diagonal Matrices and Ordered Matrix SVD over `[RCLike 𝕜]` -/

section MatrixSVD

/-- Rectangular $n_1 \times n_2$ matrix with `d` along its first $r$ main diagonal entries. -/
def rectDiag {R : Type*} [Zero R] (n₁ n₂ : ℕ) {r : ℕ} (d : Fin r → R) :
    Matrix (Fin n₁) (Fin n₂) R :=
  Matrix.of fun (i : Fin n₁) (j : Fin n₂) ↦
    if h : (i : ℕ) = (j : ℕ) ∧ (i : ℕ) < r then d ⟨i, h.2⟩ else 0

theorem rectDiag_def {R : Type*} [Zero R] (n₁ n₂ : ℕ) {r : ℕ} (d : Fin r → R) :
    rectDiag n₁ n₂ d = Matrix.of fun (i : Fin n₁) (j : Fin n₂) ↦
      if h : (i : ℕ) = (j : ℕ) ∧ (i : ℕ) < r then d ⟨i, h.2⟩ else 0 := (rfl)

@[simp, grind =]
theorem rectDiag_apply {R : Type*} [Zero R] (n₁ n₂ : ℕ) {r : ℕ} (d : Fin r → R)
    (i : Fin n₁) (j : Fin n₂) :
    rectDiag n₁ n₂ d i j =
      if h : (i : ℕ) = (j : ℕ) ∧ (i : ℕ) < r then d ⟨i, h.2⟩ else 0 := (rfl)

theorem rectDiag_apply_same {R : Type*} [Zero R] (n₁ n₂ : ℕ) {r : ℕ} (d : Fin r → R)
    (i : Fin n₁) (j : Fin n₂) (hij : (i : ℕ) = (j : ℕ)) (hi : (i : ℕ) < r) :
    rectDiag n₁ n₂ d i j = d ⟨i, hi⟩ := by rw [rectDiag_apply, dite_eq_left ⟨hij, hi⟩]

theorem rectDiag_apply_ne {R : Type*} [Zero R] (n₁ n₂ : ℕ) {r : ℕ} (d : Fin r → R)
    {i : Fin n₁} {j : Fin n₂} (hij : (i : ℕ) ≠ (j : ℕ)) : rectDiag n₁ n₂ d i j = 0 := by
  simp [rectDiag_apply, hij]

theorem rectDiag_eq_diagonal {R : Type*} [Zero R] {n : ℕ} (d : Fin n → R) :
    rectDiag n n d = Matrix.diagonal d := by
  ext i j; by_cases hij : i = j
  · subst hij; simp
  · simp [Fin.val_ne_of_ne hij, hij]

@[simp, grind =]
theorem rectDiag_conjTranspose {R : Type*} [AddMonoid R] [StarAddMonoid R]
    (n₁ n₂ : ℕ) {r : ℕ} (d : Fin r → R) : (rectDiag n₁ n₂ d)ᴴ = rectDiag n₂ n₁ (star d) := by
  ext i j; simp only [Matrix.conjTranspose_apply, rectDiag_apply, Pi.star_apply]
  split_ifs with h1 h2 h2 <;> first | exact congrArg (star ∘ d) (Fin.ext h1.1) |
    exact (h2 ⟨h1.1.symm, h1.1 ▸ h1.2⟩).elim | exact (h1 ⟨h2.1.symm, h2.1 ▸ h2.2⟩).elim | simp

/-- Full ordered unitary singular value decomposition of any matrix over `[RCLike 𝕜]`. -/
theorem exists_ordered_matrix_svd {𝕜 : Type*} [RCLike 𝕜] {n₁ n₂ : ℕ}
    (A : Matrix (Fin n₁) (Fin n₂) 𝕜) :
    ∃ (U : Matrix (Fin n₁) (Fin n₁) 𝕜) (V : Matrix (Fin n₂) (Fin n₂) 𝕜),
      U ∈ Matrix.unitaryGroup (Fin n₁) 𝕜 ∧ V ∈ Matrix.unitaryGroup (Fin n₂) 𝕜 ∧
      (∀ i : Fin (min n₁ n₂), 0 ≤ (Matrix.toEuclideanLin A).singularValues i) ∧
      Antitone (fun i : Fin (min n₁ n₂) ↦ (Matrix.toEuclideanLin A).singularValues i) ∧
      A = U * rectDiag n₁ n₂ (fun i : Fin (min n₁ n₂) ↦
        ((Matrix.toEuclideanLin A).singularValues i : 𝕜)) * Vᴴ := by
  let e := EuclideanSpace.basisFun (Fin n₂) 𝕜; let f := EuclideanSpace.basisFun (Fin n₁) 𝕜
  obtain ⟨U₀, V₀, hA⟩ :=
    (Matrix.toEuclideanLin A).exists_linearIsometryEquiv_eq_comp_toLin_comp e f
  let U := U₀.toMatrix f.toBasis f.toBasis; let V₁ := V₀.toMatrix e.toBasis e.toBasis
  have hsigma : Matrix.of (fun (j : Fin n₁) (i : Fin n₂) ↦
        if (j : ℕ) = i then ((Matrix.toEuclideanLin A).singularValues i : 𝕜) else 0) =
      rectDiag n₁ n₂ (fun i : Fin (min n₁ n₂) ↦
        ((Matrix.toEuclideanLin A).singularValues i : 𝕜)) := by
    ext j i; simp only [Matrix.of_apply, rectDiag_apply]
    by_cases hji : (j : ℕ) = (i : ℕ)
    · rw [ite_eq_left hji, dite_eq_left ⟨hji, lt_min j.2 (hji ▸ i.2)⟩, hji]
    · rw [ite_eq_right hji, dite_eq_right (fun h ↦ hji h.1)]
  rw [hsigma, show (U₀ : EuclideanSpace 𝕜 (Fin n₁) →ₗ[𝕜] _) = U₀.toLinearEquiv.toLinearMap from
      LinearMap.ext fun _ ↦ rfl,
    show (V₀ : EuclideanSpace 𝕜 (Fin n₂) →ₗ[𝕜] _) = V₀.toLinearEquiv.toLinearMap from
      LinearMap.ext fun _ ↦ rfl] at hA
  refine ⟨U, V₁ᴴ, U₀.toMatrix_mem_unitaryGroup f f,
    Unitary.star_mem (V₀.toMatrix_mem_unitaryGroup e e),
    fun i ↦ (Matrix.toEuclideanLin A).singularValues_nonneg i,
    fun _ _ hij ↦ (Matrix.toEuclideanLin A).singularValues_antitone hij, ?_⟩
  rw [Matrix.conjTranspose_conjTranspose]
  simpa only [e, f, U, V₁, Matrix.toEuclideanLin_eq_toLin_orthonormal,
    LinearMap.toMatrix_comp e.toBasis e.toBasis f.toBasis,
    LinearMap.toMatrix_comp e.toBasis f.toBasis f.toBasis,
    LinearMap.toMatrix_toLin, Matrix.mul_assoc] using
    congrArg (LinearMap.toMatrix e.toBasis f.toBasis) hA

/-- In any ordered unitary SVD `A = U * rectDiag n₁ n₂ (fun i ↦ (σ i : 𝕜)) * Vᴴ` with
nonnegative nonincreasing `σ`, `σ i` agrees with `(Matrix.toEuclideanLin A).singularValues i`. -/
theorem singularValues_toEuclideanLin_of_ordered_matrix_svd {𝕜 : Type*} [RCLike 𝕜] {n₁ n₂ : ℕ}
    {A : Matrix (Fin n₁) (Fin n₂) 𝕜}
    {U : Matrix (Fin n₁) (Fin n₁) 𝕜} {V : Matrix (Fin n₂) (Fin n₂) 𝕜}
    {σ : Fin (min n₁ n₂) → ℝ}
    (hU : U ∈ Matrix.unitaryGroup (Fin n₁) 𝕜) (hV : V ∈ Matrix.unitaryGroup (Fin n₂) 𝕜)
    (hnonneg : ∀ i, 0 ≤ σ i) (hanti : Antitone σ)
    (hA : A = U * rectDiag n₁ n₂ (fun i ↦ (σ i : 𝕜)) * Vᴴ) (i : Fin (min n₁ n₂)) :
    (Matrix.toEuclideanLin A).singularValues i = σ i := by
  rw [hA, Matrix.singularValues_toEuclideanLin_mul_unitary _ ⟨Vᴴ, Unitary.star_mem hV⟩,
    Matrix.singularValues_toEuclideanLin_unitary_mul _ ⟨U, hU⟩]
  let D := rectDiag n₁ n₂ (fun j : Fin (min n₁ n₂) ↦ (σ j : 𝕜))
  let e := EuclideanSpace.basisFun (Fin n₂) 𝕜
  let μ : Fin n₂ → ℝ := fun j ↦ if hj : (j : ℕ) < n₁ then σ ⟨j, lt_min hj j.2⟩ ^ 2 else 0
  have hμ_anti : Antitone μ := fun j₁ j₂ hj ↦ by
    dsimp only [μ]; by_cases h₁ : (j₁ : ℕ) < n₁ <;> by_cases h₂ : (j₂ : ℕ) < n₁
    · rw [dite_eq_left h₁, dite_eq_left h₂]; exact pow_le_pow_left₀ (hnonneg _) (hanti hj) 2
    · rw [dite_eq_left h₁, dite_eq_right h₂]; exact sq_nonneg _
    · exact (h₁ (lt_of_le_of_lt hj h₂)).elim
    · rw [dite_eq_right h₁, dite_eq_right h₂]
  have hGram : Dᴴ * D = Matrix.diagonal (fun j : Fin n₂ ↦ (μ j : 𝕜)) := by
    ext a b; rw [rectDiag_conjTranspose, Matrix.mul_apply]; dsimp only [D, μ]
    by_cases hab : a = b
    · subst hab; rw [Matrix.diagonal_apply_eq]; by_cases ha : (a : ℕ) < n₁
      · rw [dite_eq_left ha, Finset.sum_eq_single (⟨a, ha⟩ : Fin n₁)
          (fun t _ ht ↦ by rw [rectDiag_apply_ne n₂ n₁ _ (fun e ↦ ht (Fin.ext e.symm)), zero_mul])
          (fun hm ↦ (hm (Finset.mem_univ _)).elim),
          rectDiag_apply_same n₂ n₁ _ a ⟨a, ha⟩ rfl (lt_min ha a.2), Pi.star_apply,
          rectDiag_apply_same n₁ n₂ _ ⟨a, ha⟩ a rfl (lt_min ha a.2)]
        simp [RCLike.star_def, RCLike.conj_ofReal, sq]
      · rw [dite_eq_right ha, RCLike.ofReal_zero]; exact Finset.sum_eq_zero fun t _ ↦ by
          rw [rectDiag_apply_ne n₂ n₁ _ (fun hat ↦ ha (hat ▸ t.2)), zero_mul]
    · rw [Matrix.diagonal_apply_ne _ hab]; refine Finset.sum_eq_zero fun t _ ↦ ?_
      by_cases hat : (a : ℕ) = (t : ℕ)
      · rw [rectDiag_apply_ne n₁ n₂ _ (hat ▸ Fin.val_ne_of_ne hab), mul_zero]
      · rw [rectDiag_apply_ne n₂ n₁ _ hat, zero_mul]
  have heig (j : Fin n₂) : (LinearMap.adjoint (Matrix.toEuclideanLin D) ∘ₗ
      Matrix.toEuclideanLin D) (e j) = (μ j : 𝕜) • e j := by
    rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint, Matrix.toEuclideanLin,
      ← Matrix.toLpLin_mul_same, ← Matrix.toEuclideanLin, hGram,
      Matrix.toEuclideanLin_eq_toLin_orthonormal]
    exact Matrix.toLin_diagonal_apply_self e (fun t ↦ (μ t : 𝕜)) j
  have hsq : (Matrix.toEuclideanLin D).singularValues i ^ 2 = σ i ^ 2 := by
    simpa [μ, lt_of_lt_of_le i.2 (min_le_left n₁ n₂)] using
      (Matrix.toEuclideanLin D).sq_singularValues_eq_of_adjoint_comp_self_eigenbasis e hμ_anti
        heig ⟨i, lt_of_lt_of_le i.2 (min_le_right n₁ n₂)⟩
  exact (sq_eq_sq₀ ((Matrix.toEuclideanLin D).singularValues_nonneg _) (hnonneg i)).mp hsq

/-- Ordered unitary spectral theorem over `[RCLike 𝕜]` via `Matrix.IsHermitian.spectral_theorem`:
every Hermitian `Fin n × Fin n` matrix factors as `U * diagonal (d : Fin n → 𝕜) * Uᴴ` with
`U ∈ unitaryGroup` and `Antitone d : Fin n → ℝ`. -/
theorem exists_unitary_spectral_of_isHermitian {𝕜 : Type*} [RCLike 𝕜] {n : ℕ}
    {A : Matrix (Fin n) (Fin n) 𝕜} (hA : A.IsHermitian) :
    ∃ (U : Matrix (Fin n) (Fin n) 𝕜) (d : Fin n → ℝ),
      U ∈ Matrix.unitaryGroup (Fin n) 𝕜 ∧ Antitone d ∧
      (∀ i, d i ∈ Set.range hA.eigenvalues) ∧
      A = U * Matrix.diagonal (fun i ↦ (d i : 𝕜)) * Uᴴ := by
  let e : Fin (Fintype.card (Fin n)) ≃ Fin n := Fintype.equivOfCardEq (Fintype.card_fin _)
  let d : Fin n → ℝ := fun i ↦ hA.eigenvalues₀ (Fin.cast (Fintype.card_fin n).symm i)
  let σ : Fin n ≃ Fin n := e.symm.trans (Fin.castOrderIso (Fintype.card_fin n)).toEquiv
  let U₀ : Matrix (Fin n) (Fin n) 𝕜 := hA.eigenvectorUnitary
  let U : Matrix (Fin n) (Fin n) 𝕜 := U₀.submatrix id σ.symm
  refine ⟨U, d, ?_, fun _ _ hij ↦ hA.eigenvalues₀_antitone hij,
    fun i ↦ ⟨e (Fin.cast (Fintype.card_fin n).symm i),
      by simp [Matrix.IsHermitian.eigenvalues, e, d]⟩, ?_⟩
  · rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]; ext r c
    change ∑ j : Fin n, U₀ r (σ.symm j) * star (U₀ c (σ.symm j)) =
      (1 : Matrix (Fin n) (Fin n) 𝕜) r c
    rw [σ.symm.sum_comp (fun x ↦ U₀ r x * star (U₀ c x))]
    exact congrFun (congrFun (Matrix.mem_unitaryGroup_iff.mp hA.eigenvectorUnitary.property) r) c
  · have hsp := hA.spectral_theorem; rw [Unitary.conjStarAlgAut_apply] at hsp
    change A = U₀ * Matrix.diagonal (fun i ↦ (hA.eigenvalues i : 𝕜)) * U₀ᴴ at hsp
    rw [hsp]; ext r c; rw [Matrix.mul_apply, Matrix.mul_apply]
    simp only [Matrix.mul_diagonal, Matrix.conjTranspose_apply, U, Matrix.submatrix_apply, id_eq]
    refine (Finset.sum_congr rfl fun i _ ↦ ?_).trans
      (Equiv.sum_comp σ fun j ↦ U₀ r (σ.symm j) * (d j : 𝕜) * star (U₀ c (σ.symm j)))
    rw [σ.symm_apply_apply i]; rfl

end MatrixSVD

/-! ### 2. Tensor $\star_M$-SVD (`thm:SVD`, `eq:SVD`, `eq:facewise_svd`) -/

section TensorStarMSVD

private lemma isUnit_of_mem_orthogonalGroup {n₃ : ℕ} {M : Matrix (Fin n₃) (Fin n₃) ℝ}
    (hM : M ∈ Matrix.orthogonalGroup (Fin n₃) ℝ) : IsUnit M :=
  ⟨⟨M, Mᵀ, (Matrix.mem_orthogonalGroup_iff (A := M)).mp hM,
    (Matrix.mem_orthogonalGroup_iff' (A := M)).mp hM⟩, rfl⟩

/-- The mode-3 product of an f-diagonal tensor is f-diagonal. -/
theorem isFDiagonal_mode3Prod {𝕜 : Type*} [Semiring 𝕜] {n₁ n₂ n₃ p : ℕ}
    {D : Fin n₁ → Fin n₂ → Fin n₃ → 𝕜} (hD : IsFDiagonal D) (N : Matrix (Fin p) (Fin n₃) 𝕜) :
    IsFDiagonal (mode3Prod D N) := fun i j _ hij ↦ by
  have h0 : (fun k ↦ D i j k) = 0 := funext fun k ↦ hD i j k hij
  rw [mode3Prod_apply, h0, Matrix.mulVec_zero, Pi.zero_apply]

/-- When $N$ is invertible, `mode3Prod D N` is f-diagonal iff `D` is f-diagonal. -/
theorem isFDiagonal_mode3Prod_iff {𝕜 : Type*} [CommRing 𝕜] {n₁ n₂ n₃ : ℕ}
    {N : Matrix (Fin n₃) (Fin n₃) 𝕜} (hN : IsUnit N) (D : Fin n₁ → Fin n₂ → Fin n₃ → 𝕜) :
    IsFDiagonal (mode3Prod D N) ↔ IsFDiagonal D := by
  refine ⟨fun h ↦ ?_, fun h ↦ isFDiagonal_mode3Prod h N⟩
  rw [← mode3Prod_inv_cancel D
    (Matrix.nonsing_inv_mul N ((Matrix.isUnit_iff_isUnit_det N).mp hN))]
  exact isFDiagonal_mode3Prod h N⁻¹

private lemma frontalSlice_eq_rectDiag_of_isFDiagonal {𝕜 : Type*} [Zero 𝕜] {n₁ n₂ n₃ : ℕ}
    {D : Fin n₁ → Fin n₂ → Fin n₃ → 𝕜} (hD : IsFDiagonal D) (k : Fin n₃)
    {σ : Fin (min n₁ n₂) → 𝕜}
    (hdiag : ∀ i : Fin (min n₁ n₂), frontalSlice D k (Fin.castLE (min_le_left n₁ n₂) i)
      (Fin.castLE (min_le_right n₁ n₂) i) = σ i) : frontalSlice D k = rectDiag n₁ n₂ σ := by
  ext a b; rw [frontalSlice_apply, rectDiag_apply]; split_ifs with h
  · let j : Fin (min n₁ n₂) := ⟨a, lt_min a.2 (h.1 ▸ b.2)⟩
    have ha : Fin.castLE (min_le_left n₁ n₂) j = a := Fin.ext rfl
    have hb : Fin.castLE (min_le_right n₁ n₂) j = b := Fin.ext h.1
    simpa only [frontalSlice_apply, ha, hb] using hdiag j
  · exact hD a b k fun hab ↦ h ⟨hab, lt_min a.2 (hab ▸ b.2)⟩

/-- Predicate asserting that `(U, S, V)` is an ordered $\star_M$-SVD of $\mathcal{A}$:
$\mathcal{U}$ and $\mathcal{V}$ are $\star_M$-unitary, $\mathcal{S}$ is f-diagonal,
$\mathcal{A} = \mathcal{U} \star_M \mathcal{S} \star_M \mathcal{V}^H$, and every transformed
frontal slice of $\mathcal{S}$ has nonnegative, nonincreasing real diagonal entries. -/
def IsOrderedStarMSVD {𝕜 : Type*} [RCLike 𝕜] {n₁ n₂ n₃ : ℕ}
    (M : Matrix (Fin n₃) (Fin n₃) 𝕜) (A : Fin n₁ → Fin n₂ → Fin n₃ → 𝕜)
    (U : Fin n₁ → Fin n₁ → Fin n₃ → 𝕜) (S : Fin n₁ → Fin n₂ → Fin n₃ → 𝕜)
    (V : Fin n₂ → Fin n₂ → Fin n₃ → 𝕜) : Prop :=
  IsStarMUnitary M U ∧ IsStarMUnitary M V ∧ IsFDiagonal S ∧
    A = starMProd M (starMProd M U S) (starMConjTranspose M V) ∧
    (∀ (k : Fin n₃) (i : Fin (min n₁ n₂)), RCLike.im (frontalSlice (mode3Prod S M) k
      (Fin.castLE (min_le_left n₁ n₂) i) (Fin.castLE (min_le_right n₁ n₂) i)) = 0) ∧
    (∀ (k : Fin n₃) (i : Fin (min n₁ n₂)), 0 ≤ RCLike.re (frontalSlice (mode3Prod S M) k
      (Fin.castLE (min_le_left n₁ n₂) i) (Fin.castLE (min_le_right n₁ n₂) i))) ∧
    (∀ k : Fin n₃, Antitone fun i : Fin (min n₁ n₂) ↦ RCLike.re (frontalSlice (mode3Prod S M) k
      (Fin.castLE (min_le_left n₁ n₂) i) (Fin.castLE (min_le_right n₁ n₂) i)))

theorem isOrderedStarMSVD_def {𝕜 : Type*} [RCLike 𝕜] {n₁ n₂ n₃ : ℕ}
    (M : Matrix (Fin n₃) (Fin n₃) 𝕜) (A : Fin n₁ → Fin n₂ → Fin n₃ → 𝕜)
    (U : Fin n₁ → Fin n₁ → Fin n₃ → 𝕜) (S : Fin n₁ → Fin n₂ → Fin n₃ → 𝕜)
    (V : Fin n₂ → Fin n₂ → Fin n₃ → 𝕜) :
    IsOrderedStarMSVD M A U S V = (IsStarMUnitary M U ∧ IsStarMUnitary M V ∧ IsFDiagonal S ∧
      A = starMProd M (starMProd M U S) (starMConjTranspose M V) ∧
      (∀ (k : Fin n₃) (i : Fin (min n₁ n₂)), RCLike.im (frontalSlice (mode3Prod S M) k
        (Fin.castLE (min_le_left n₁ n₂) i) (Fin.castLE (min_le_right n₁ n₂) i)) = 0) ∧
      (∀ (k : Fin n₃) (i : Fin (min n₁ n₂)), 0 ≤ RCLike.re (frontalSlice (mode3Prod S M) k
        (Fin.castLE (min_le_left n₁ n₂) i) (Fin.castLE (min_le_right n₁ n₂) i))) ∧
      (∀ k : Fin n₃, Antitone fun i : Fin (min n₁ n₂) ↦ RCLike.re (frontalSlice (mode3Prod S M) k
        (Fin.castLE (min_le_left n₁ n₂) i) (Fin.castLE (min_le_right n₁ n₂) i)))) := (rfl)

@[simp, grind =]
theorem isOrderedStarMSVD_iff {𝕜 : Type*} [RCLike 𝕜] {n₁ n₂ n₃ : ℕ}
    (M : Matrix (Fin n₃) (Fin n₃) 𝕜) (A : Fin n₁ → Fin n₂ → Fin n₃ → 𝕜)
    (U : Fin n₁ → Fin n₁ → Fin n₃ → 𝕜) (S : Fin n₁ → Fin n₂ → Fin n₃ → 𝕜)
    (V : Fin n₂ → Fin n₂ → Fin n₃ → 𝕜) :
    IsOrderedStarMSVD M A U S V ↔ IsStarMUnitary M U ∧ IsStarMUnitary M V ∧ IsFDiagonal S ∧
      A = starMProd M (starMProd M U S) (starMConjTranspose M V) ∧
      (∀ (k : Fin n₃) (i : Fin (min n₁ n₂)), RCLike.im (frontalSlice (mode3Prod S M) k
        (Fin.castLE (min_le_left n₁ n₂) i) (Fin.castLE (min_le_right n₁ n₂) i)) = 0) ∧
      (∀ (k : Fin n₃) (i : Fin (min n₁ n₂)), 0 ≤ RCLike.re (frontalSlice (mode3Prod S M) k
        (Fin.castLE (min_le_left n₁ n₂) i) (Fin.castLE (min_le_right n₁ n₂) i))) ∧
      (∀ k : Fin n₃, Antitone fun i : Fin (min n₁ n₂) ↦ RCLike.re (frontalSlice (mode3Prod S M) k
        (Fin.castLE (min_le_left n₁ n₂) i) (Fin.castLE (min_le_right n₁ n₂) i))) := (Iff.rfl)

private lemma starM_reconstruct_of_slices {𝕜 : Type*} [CommRing 𝕜] [StarRing 𝕜] {n₁ n₂ n₃ : ℕ}
    {M : Matrix (Fin n₃) (Fin n₃) 𝕜} (hM : IsUnit M) {A : Fin n₁ → Fin n₂ → Fin n₃ → 𝕜}
    (Uk : Fin n₃ → Matrix (Fin n₁) (Fin n₁) 𝕜) (Sk : Fin n₃ → Matrix (Fin n₁) (Fin n₂) 𝕜)
    (Vk : Fin n₃ → Matrix (Fin n₂) (Fin n₂) 𝕜)
    (hUk : ∀ k, Uk k ∈ Matrix.unitaryGroup (Fin n₁) 𝕜)
    (hVk : ∀ k, Vk k ∈ Matrix.unitaryGroup (Fin n₂) 𝕜)
    (hSk : ∀ k (i : Fin n₁) (j : Fin n₂), (i : ℕ) ≠ (j : ℕ) → Sk k i j = 0)
    (hEq : ∀ k, frontalSlice (mode3Prod A M) k = Uk k * Sk k * (Vk k)ᴴ) :
    let U := mode3Prod (fun i j k ↦ Uk k i j) M⁻¹
    let S := mode3Prod (fun i j k ↦ Sk k i j) M⁻¹
    let V := mode3Prod (fun i j k ↦ Vk k i j) M⁻¹
    IsStarMUnitary M U ∧ IsStarMUnitary M V ∧ IsFDiagonal S ∧
      A = starMProd M (starMProd M U S) (starMConjTranspose M V) ∧
      (∀ k, frontalSlice (mode3Prod S M) k = Sk k) := by
  have hdet : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det M).mp hM
  have hMM : M * M⁻¹ = 1 := Matrix.mul_nonsing_inv M hdet
  have hsl {p q : ℕ} (X : Fin n₃ → Matrix (Fin p) (Fin q) 𝕜) (k : Fin n₃) :
      frontalSlice (mode3Prod (mode3Prod (fun i j k ↦ X k i j) M⁻¹) M) k = X k := by
    ext i j; simp [mode3Prod_inv_cancel _ hMM]
  let U := mode3Prod (fun i j k ↦ Uk k i j) M⁻¹
  let S := mode3Prod (fun i j k ↦ Sk k i j) M⁻¹
  let V := mode3Prod (fun i j k ↦ Vk k i j) M⁻¹
  have hA_eq : A = starMProd M (starMProd M U S) (starMConjTranspose M V) := by
    have hmode : mode3Prod A M =
        mode3Prod (starMProd M (starMProd M U S) (starMConjTranspose M V)) M := by
      ext i j k
      have hRHS : frontalSlice (mode3Prod (starMProd M (starMProd M U S)
          (starMConjTranspose M V)) M) k = Uk k * Sk k * (Vk k)ᴴ := by
        rw [frontalSlice_mode3Prod_starMProd hM, frontalSlice_mode3Prod_starMProd hM,
          frontalSlice_mode3Prod_starMConjTranspose hM, hsl Uk k, hsl Sk k, hsl Vk k]
      simpa only [frontalSlice_apply] using congrFun (congrFun ((hEq k).trans hRHS.symm) i) j
    simpa only [mode3Prod_inv_cancel _ (Matrix.nonsing_inv_mul M hdet)] using
      congrArg (fun T ↦ mode3Prod T M⁻¹) hmode
  exact ⟨(isStarMUnitary_iff_frontalSlice hM U).mpr fun k ↦ by rw [hsl Uk k]; exact hUk k,
    (isStarMUnitary_iff_frontalSlice hM V).mpr fun k ↦ by rw [hsl Vk k]; exact hVk k,
    isFDiagonal_mode3Prod (fun i j k hij ↦ hSk k i j hij) M⁻¹, hA_eq, hsl Sk⟩

/-- Theorem `thm:SVD` and facewise SVD `eq:facewise_svd`: every tensor
$\mathcal{A} \in \mathbb{k}_M^{n_1 \times n_2}$ admits a $\star_M$-SVD
$\mathcal{A} = \mathcal{U} \star_M \mathcal{S} \star_M \mathcal{V}^H$ whose transformed
singular slices carry the ordered singular values of the transformed frontal slices of
$\mathcal{A}$. -/
theorem exists_starMSVD {𝕜 : Type*} [RCLike 𝕜] {n₁ n₂ n₃ : ℕ}
    {M : Matrix (Fin n₃) (Fin n₃) 𝕜} (hM : IsUnit M)
    (A : Fin n₁ → Fin n₂ → Fin n₃ → 𝕜) :
    ∃ (U : Fin n₁ → Fin n₁ → Fin n₃ → 𝕜) (S : Fin n₁ → Fin n₂ → Fin n₃ → 𝕜)
      (V : Fin n₂ → Fin n₂ → Fin n₃ → 𝕜),
      IsStarMUnitary M U ∧ IsStarMUnitary M V ∧ IsFDiagonal S ∧
      A = starMProd M (starMProd M U S) (starMConjTranspose M V) ∧
      (∀ (k : Fin n₃) (i : Fin (min n₁ n₂)),
        frontalSlice (mode3Prod S M) k
          (Fin.castLE (min_le_left n₁ n₂) i) (Fin.castLE (min_le_right n₁ n₂) i) =
          ((Matrix.toEuclideanLin (frontalSlice (mode3Prod A M) k)).singularValues i : 𝕜)) := by
  let svdSlice (k : Fin n₃) := exists_ordered_matrix_svd (frontalSlice (mode3Prod A M) k)
  obtain ⟨hU, hV, hS, hA, hS_sl⟩ := starM_reconstruct_of_slices hM
    (fun k ↦ (svdSlice k).choose) (fun k ↦ rectDiag n₁ n₂ fun i : Fin (min n₁ n₂) ↦
      ((Matrix.toEuclideanLin (frontalSlice (mode3Prod A M) k)).singularValues i : 𝕜))
    (fun k ↦ (svdSlice k).choose_spec.choose) (fun k ↦ (svdSlice k).choose_spec.choose_spec.1)
    (fun k ↦ (svdSlice k).choose_spec.choose_spec.2.1)
    (fun k i j hij ↦ rectDiag_apply_ne n₁ n₂ _ hij)
    (fun k ↦ (svdSlice k).choose_spec.choose_spec.2.2.2.2)
  exact ⟨_, _, _, hU, hV, hS, hA, fun k i ↦ by
    rw [hS_sl k]; exact rectDiag_apply_same n₁ n₂ _ _ _ rfl i.2⟩

/-- Every tensor $\mathcal{A} \in \mathbb{k}_M^{n_1 \times n_2}$ admits an ordered
$\star_M$-SVD. -/
theorem exists_ordered_starMSVD {𝕜 : Type*} [RCLike 𝕜] {n₁ n₂ n₃ : ℕ}
    {M : Matrix (Fin n₃) (Fin n₃) 𝕜} (hM : IsUnit M) (A : Fin n₁ → Fin n₂ → Fin n₃ → 𝕜) :
    ∃ (U : Fin n₁ → Fin n₁ → Fin n₃ → 𝕜) (S : Fin n₁ → Fin n₂ → Fin n₃ → 𝕜)
      (V : Fin n₂ → Fin n₂ → Fin n₃ → 𝕜), IsOrderedStarMSVD M A U S V := by
  obtain ⟨U, S, V, hU, hV, hS, hA, hdiag⟩ := exists_starMSVD hM A
  exact ⟨U, S, V, hU, hV, hS, hA, fun k i ↦ by rw [hdiag k i]; exact RCLike.ofReal_im _,
    fun k i ↦ by rw [hdiag k i, RCLike.ofReal_re]; exact LinearMap.singularValues_nonneg _ _,
    fun k i j hij ↦ by
      simp only [hdiag k, RCLike.ofReal_re]; exact LinearMap.singularValues_antitone _ hij⟩

/-- Uniqueness of transformed singular entries across any ordered $\star_M$-SVD. -/
theorem IsOrderedStarMSVD.singularValues_eq {𝕜 : Type*} [RCLike 𝕜] {n₁ n₂ n₃ : ℕ}
    {M : Matrix (Fin n₃) (Fin n₃) 𝕜} (hM : IsUnit M) {A : Fin n₁ → Fin n₂ → Fin n₃ → 𝕜}
    {U : Fin n₁ → Fin n₁ → Fin n₃ → 𝕜} {S : Fin n₁ → Fin n₂ → Fin n₃ → 𝕜}
    {V : Fin n₂ → Fin n₂ → Fin n₃ → 𝕜} (hSVD : IsOrderedStarMSVD M A U S V)
    (k : Fin n₃) (i : Fin (min n₁ n₂)) :
    frontalSlice (mode3Prod S M) k
      (Fin.castLE (min_le_left n₁ n₂) i) (Fin.castLE (min_le_right n₁ n₂) i) =
      ((Matrix.toEuclideanLin (frontalSlice (mode3Prod A M) k)).singularValues i : 𝕜) := by
  rcases hSVD with ⟨hU, hV, hS, hA, him, hnonneg, hanti⟩
  let σ : Fin (min n₁ n₂) → ℝ := fun j ↦ RCLike.re (frontalSlice (mode3Prod S M) k
    (Fin.castLE (min_le_left n₁ n₂) j) (Fin.castLE (min_le_right n₁ n₂) j))
  have hreal (j : Fin (min n₁ n₂)) : frontalSlice (mode3Prod S M) k
      (Fin.castLE (min_le_left n₁ n₂) j) (Fin.castLE (min_le_right n₁ n₂) j) = (σ j : 𝕜) := by
    have hre := RCLike.re_add_im (frontalSlice (mode3Prod S M) k
      (Fin.castLE (min_le_left n₁ n₂) j) (Fin.castLE (min_le_right n₁ n₂) j))
    rw [him k j, RCLike.ofReal_zero, zero_mul, add_zero] at hre; exact hre.symm
  rw [hreal i, singularValues_toEuclideanLin_of_ordered_matrix_svd
    ((isStarMUnitary_iff_frontalSlice hM U).mp hU k)
    ((isStarMUnitary_iff_frontalSlice hM V).mp hV k) (hnonneg k) (hanti k) (by
      have h1 := congrArg (fun T ↦ frontalSlice (mode3Prod T M) k) hA
      rwa [frontalSlice_mode3Prod_starMProd hM, frontalSlice_mode3Prod_starMProd hM,
        frontalSlice_mode3Prod_starMConjTranspose hM,
        frontalSlice_eq_rectDiag_of_isFDiagonal (isFDiagonal_mode3Prod hS M) k hreal] at h1) i]

end TensorStarMSVD

/-! ### 3. $\star_M$-Rank (`def:starm_rank`) and Set-Cardinality Counterexample -/

section StarMRank

/-- The $\star_M$-rank of $\mathcal{A} \in \mathbb{k}_M^{n_1 \times n_2}$
(`\label{def:starm_rank}`): the number of indices $i \in [\min(n_1, n_2)]$ whose transformed
singular tube is nonzero on at least one frontal slice. -/
noncomputable def starMRank {𝕜 : Type*} [RCLike 𝕜] {n₁ n₂ n₃ : ℕ}
    (M : Matrix (Fin n₃) (Fin n₃) 𝕜) (A : Fin n₁ → Fin n₂ → Fin n₃ → 𝕜) : ℕ :=
  {i : Fin (min n₁ n₂) | ∃ k : Fin n₃,
    (Matrix.toEuclideanLin (frontalSlice (mode3Prod A M) k)).singularValues i ≠ 0}.ncard

theorem starMRank_def {𝕜 : Type*} [RCLike 𝕜] {n₁ n₂ n₃ : ℕ}
    (M : Matrix (Fin n₃) (Fin n₃) 𝕜) (A : Fin n₁ → Fin n₂ → Fin n₃ → 𝕜) :
    starMRank M A = {i : Fin (min n₁ n₂) | ∃ k : Fin n₃,
      (Matrix.toEuclideanLin (frontalSlice (mode3Prod A M) k)).singularValues i ≠ 0}.ncard :=
  (rfl)

/-- The $\star_M$-rank never exceeds $\min(n_1, n_2)$. -/
theorem starMRank_le_min {𝕜 : Type*} [RCLike 𝕜] {n₁ n₂ n₃ : ℕ}
    (M : Matrix (Fin n₃) (Fin n₃) 𝕜) (A : Fin n₁ → Fin n₂ → Fin n₃ → 𝕜) :
    starMRank M A ≤ min n₁ n₂ := by
  rw [starMRank_def]
  exact (Set.ncard_le_ncard (Set.subset_univ _)).trans_eq (by rw [Set.ncard_univ, Nat.card_fin])

private lemma exists_singularValues_ne_zero_iff_lt_sup_rank {𝕜 : Type*} [RCLike 𝕜]
    {n₁ n₂ n₃ : ℕ} (M : Matrix (Fin n₃) (Fin n₃) 𝕜) (A : Fin n₁ → Fin n₂ → Fin n₃ → 𝕜)
    (i : ℕ) :
    (∃ k : Fin n₃,
      (Matrix.toEuclideanLin (frontalSlice (mode3Prod A M) k)).singularValues i ≠ 0) ↔
      i < Finset.univ.sup fun k : Fin n₃ ↦ (frontalSlice (mode3Prod A M) k).rank := by
  simp_rw [← LinearMap.singularValues_pos_iff_ne_zero,
    LinearMap.singularValues_pos_iff_lt_finrank_range,
    ← Matrix.rank_eq_finrank_range_toEuclideanLin]
  rw [← not_iff_not]; push Not; simp [Finset.sup_le_iff]

/-- The $\star_M$-rank equals the supremum of the matrix ranks of all transformed frontal slices
$(\mathcal{A} \times_3 M)_{:,:,k}$. -/
theorem starMRank_eq_sup_rank {𝕜 : Type*} [RCLike 𝕜] {n₁ n₂ n₃ : ℕ}
    (M : Matrix (Fin n₃) (Fin n₃) 𝕜) (A : Fin n₁ → Fin n₂ → Fin n₃ → 𝕜) :
    starMRank M A = Finset.univ.sup fun k : Fin n₃ ↦ (frontalSlice (mode3Prod A M) k).rank := by
  have hr_le : (Finset.univ.sup fun k : Fin n₃ ↦ (frontalSlice (mode3Prod A M) k).rank) ≤
      min n₁ n₂ := Finset.sup_le fun k _ ↦ le_min
    (by simpa only [Fintype.card_fin] using (frontalSlice (mode3Prod A M) k).rank_le_card_height)
    (by simpa only [Fintype.card_fin] using (frontalSlice (mode3Prod A M) k).rank_le_card_width)
  have hset : {i : Fin (min n₁ n₂) | ∃ k : Fin n₃,
      (Matrix.toEuclideanLin (frontalSlice (mode3Prod A M) k)).singularValues i ≠ 0} =
      Set.range (Fin.castLE hr_le) := by
    ext i; simp only [Set.mem_ofPred_eq, Set.mem_range,
      exists_singularValues_ne_zero_iff_lt_sup_rank M A i]
    exact ⟨fun hi ↦ ⟨⟨i, hi⟩, Fin.ext rfl⟩, fun ⟨j, hj⟩ ↦ hj ▸ j.2⟩
  rw [starMRank_def, hset, Set.ncard_range_of_injective (Fin.castLE_injective hr_le),
    Nat.card_fin]

/-- In any ordered $\star_M$-SVD, a diagonal singular tube at index `i` is nonzero iff
`(i : ℕ) < starMRank M A`. -/
theorem IsOrderedStarMSVD.tubeOf_ne_zero_iff_lt_starMRank {𝕜 : Type*} [RCLike 𝕜]
    {n₁ n₂ n₃ : ℕ} {M : Matrix (Fin n₃) (Fin n₃) 𝕜} (hM : IsUnit M)
    {A : Fin n₁ → Fin n₂ → Fin n₃ → 𝕜} {U : Fin n₁ → Fin n₁ → Fin n₃ → 𝕜}
    {S : Fin n₁ → Fin n₂ → Fin n₃ → 𝕜} {V : Fin n₂ → Fin n₂ → Fin n₃ → 𝕜}
    (hSVD : IsOrderedStarMSVD M A U S V) (i : Fin (min n₁ n₂)) :
    tubeOf S (Fin.castLE (min_le_left n₁ n₂) i) (Fin.castLE (min_le_right n₁ n₂) i) ≠ 0 ↔
      (i : ℕ) < starMRank M A := by
  have hMinvM : M⁻¹ * M = 1 := Matrix.nonsing_inv_mul M ((Matrix.isUnit_iff_isUnit_det M).mp hM)
  let iL := Fin.castLE (min_le_left n₁ n₂) i; let iR := Fin.castLE (min_le_right n₁ n₂) i
  have hne : tubeOf S iL iR ≠ 0 ↔ ∃ k : Fin n₃, frontalSlice (mode3Prod S M) k iL iR ≠ 0 := by
    rw [← not_iff_not]; push Not; refine ⟨fun h k ↦ ?_, fun h ↦ ?_⟩
    · have h0 : (fun s ↦ S iL iR s) = 0 := funext fun s ↦ by
        simpa [tubeOf_apply] using congrFun (congrFun (congrFun h 0) 0) s
      rw [frontalSlice_apply, mode3Prod_apply, h0, Matrix.mulVec_zero, Pi.zero_apply]
    · have hS0 := congrArg (M⁻¹ *ᵥ ·) (funext fun k ↦ by
        simpa [frontalSlice_apply, mode3Prod_apply] using h k : M *ᵥ (fun s ↦ S iL iR s) = 0)
      rw [Matrix.mulVec_mulVec, hMinvM, Matrix.one_mulVec, Matrix.mulVec_zero] at hS0
      ext a b k; rw [tubeOf_apply]; exact congrFun hS0 k
  rw [starMRank_eq_sup_rank]
  exact hne.trans ((exists_congr fun k ↦ by
      rw [hSVD.singularValues_eq hM k i]; exact RCLike.ofReal_ne_zero).trans
    (exists_singularValues_ne_zero_iff_lt_sup_rank M A i))

/-- Invariance of `starMRank` across any ordered $\star_M$-SVD `(U, S, V)`: `starMRank M A`
equals the number of indices `i : Fin (min n₁ n₂)` whose diagonal singular tube is nonzero. -/
theorem starMRank_eq_card_nonzero_singularTube {𝕜 : Type*} [RCLike 𝕜] {n₁ n₂ n₃ : ℕ}
    {M : Matrix (Fin n₃) (Fin n₃) 𝕜} (hM : IsUnit M) {A : Fin n₁ → Fin n₂ → Fin n₃ → 𝕜}
    {U : Fin n₁ → Fin n₁ → Fin n₃ → 𝕜} {S : Fin n₁ → Fin n₂ → Fin n₃ → 𝕜}
    {V : Fin n₂ → Fin n₂ → Fin n₃ → 𝕜} (hSVD : IsOrderedStarMSVD M A U S V) :
    starMRank M A = {i : Fin (min n₁ n₂) |
      tubeOf S (Fin.castLE (min_le_left n₁ n₂) i)
        (Fin.castLE (min_le_right n₁ n₂) i) ≠ 0}.ncard := by
  rw [show {i : Fin (min n₁ n₂) | tubeOf S (Fin.castLE (min_le_left n₁ n₂) i)
        (Fin.castLE (min_le_right n₁ n₂) i) ≠ 0} = Set.range (Fin.castLE (starMRank_le_min M A))
      from Set.ext fun i ↦ by
        simp only [Set.mem_ofPred_eq, Set.mem_range, hSVD.tubeOf_ne_zero_iff_lt_starMRank hM i]
        exact ⟨fun hi ↦ ⟨⟨i, hi⟩, Fin.ext rfl⟩, fun ⟨j, hj⟩ ↦ hj ▸ j.2⟩,
    Set.ncard_range_of_injective (Fin.castLE_injective (starMRank_le_min M A)), Nat.card_fin]

/-- Counterexample showing that the literal set cardinality
`#{S_{i,i,:} | S_{i,i,:} ≠ 0, i ∈ [min(n₁, n₂)]}` in `\label{def:starm_rank}` collapses
repeated nonzero singular tubes: for $M = I_2$ and $\mathcal{A} = \mathcal{I}_I \in
\mathbb{R}^{2\times 2\times 2}$ with $\star_I$-SVD $\mathcal{U} = \mathcal{S} = \mathcal{V} =
\mathcal{I}_I$, the literal set has cardinality $1$ while $\mathrm{starMRank}(\mathcal{I}_I) = 2$.
-/
theorem exists_starMId_literalRankSetCard_ne_starMRank :
    ∃ (M : Matrix (Fin 2) (Fin 2) ℝ) (A U S V : Fin 2 → Fin 2 → Fin 2 → ℝ),
      IsUnit M ∧ IsOrderedStarMSVD M A U S V ∧
      {t : Fin 1 → Fin 1 → Fin 2 → ℝ |
        t ≠ 0 ∧ ∃ i : Fin (min 2 2), tubeOf S i i = t}.ncard = 1 ∧
      starMRank M A = 2 ∧
      {t : Fin 1 → Fin 1 → Fin 2 → ℝ |
        t ≠ 0 ∧ ∃ i : Fin (min 2 2), tubeOf S i i = t}.ncard ≠ starMRank M A := by
  let M : Matrix (Fin 2) (Fin 2) ℝ := 1; let I₂ := starMId M 2; have hM : IsUnit M := isUnit_one
  have hmode : mode3Prod I₂ M = faceId 2 2 ℝ := mode3Prod_starMId hM
  have hU : IsStarMUnitary M I₂ := (isStarMUnitary_iff_frontalSlice hM I₂).mpr fun k ↦ by
    rw [hmode, frontalSlice_faceId]; exact (1 : Matrix.unitaryGroup (Fin 2) ℝ).property
  have hconj : starMConjTranspose M I₂ = I₂ := by
    rw [starMConjTranspose_real_eq hM]; ext i j k; simp [I₂, starMId_apply, eq_comm]
  have hdiag (k : Fin 2) (i : Fin (min 2 2)) : frontalSlice (mode3Prod I₂ M) k
      (Fin.castLE (min_le_left 2 2) i) (Fin.castLE (min_le_right 2 2) i) = (1 : ℝ) := by
    rw [hmode, frontalSlice_apply, faceId_apply, ite_eq_left (Fin.ext rfl)]
  have hSVD : IsOrderedStarMSVD M I₂ I₂ I₂ I₂ :=
    ⟨hU, hU, fun i j k hij ↦ by simp [I₂, starMId_apply, Fin.ext_iff, hij],
      by rw [hconj, starMProd_starMId_left hM, starMProd_starMId_left hM],
      fun k i ↦ by rw [hdiag k i]; simp, fun k i ↦ by rw [hdiag k i]; norm_num,
      fun k i j _ ↦ by dsimp only; rw [hdiag k i, hdiag k j]⟩
  let e : Fin 1 → Fin 1 → Fin 2 → ℝ := tube (fun _ : Fin 2 ↦ (1 : ℝ))
  have he_ne : e ≠ 0 := fun h0 ↦ by simpa [e] using congrFun (congrFun (congrFun h0 0) 0) 0
  have htube (i : Fin 2) : tubeOf I₂ i i = e := by
    ext a b k; simp only [tubeOf_apply, I₂, starMId_apply, ite_true, vec_tubeId, M, inv_one,
      Matrix.one_mulVec, e, tube_apply]
  have hset : {t : Fin 1 → Fin 1 → Fin 2 → ℝ |
      t ≠ 0 ∧ ∃ i : Fin (min 2 2), tubeOf I₂ i i = t} = {e} := Set.ext fun t ↦ by
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    exact ⟨fun ⟨_, i, hi⟩ ↦ hi ▸ htube i, fun ht ↦ ht ▸ ⟨he_ne, ⟨0, by decide⟩, htube 0⟩⟩
  have hrank2 : starMRank M I₂ = 2 := by
    rw [starMRank_eq_sup_rank]
    simp only [show ∀ k : Fin 2, (frontalSlice (mode3Prod I₂ M) k).rank = 2 from fun k ↦ by
      rw [hmode, frontalSlice_faceId, Matrix.rank_one, Fintype.card_fin]]
    exact Finset.sup_const Finset.univ_nonempty 2
  exact ⟨M, I₂, I₂, I₂, I₂, hM, hSVD, by rw [hset, Set.ncard_singleton], hrank2,
    by rw [hset, Set.ncard_singleton, hrank2]; decide⟩

end StarMRank

/-! ### 4. Symmetric $\star_M$-SVD Counterexample and Repairs -/

section SymmetricSVD

/-- Counterexample to the remark following `\label{eq:facewise_svd}`: for $n = n_3 = 1$,
$M = 1 \in \mathrm{O}_1(\mathbb{R})$, and the $\star_M$-symmetric tensor $\mathcal{A} = -1$,
there is no decomposition $\mathcal{A} = \mathcal{U} \star_M \mathcal{S} \star_M \mathcal{U}^H$
with $\star_M$-orthogonal $\mathcal{U}$ and nonnegative diagonal $\widehat{\mathcal{S}}$. -/
theorem exists_starMHermitian_real_no_same_unitary_svd :
    ∃ (M : Matrix (Fin 1) (Fin 1) ℝ) (A : Fin 1 → Fin 1 → Fin 1 → ℝ),
      M ∈ Matrix.orthogonalGroup (Fin 1) ℝ ∧ IsStarMHermitian M A ∧
      ¬ ∃ (U S : Fin 1 → Fin 1 → Fin 1 → ℝ),
        IsStarMUnitary M U ∧ IsFDiagonal S ∧
        (∀ (k : Fin 1) (i : Fin 1), 0 ≤ frontalSlice (mode3Prod S M) k i i) ∧
        A = starMProd M (starMProd M U S) (starMConjTranspose M U) := by
  let M : Matrix (Fin 1) (Fin 1) ℝ := 1; let A : Fin 1 → Fin 1 → Fin 1 → ℝ := fun _ _ _ ↦ -1
  have hM_unit : IsUnit M := isUnit_one
  refine ⟨M, A, by rw [Matrix.mem_orthogonalGroup_iff]; simp [M],
    (isStarMHermitian_real_iff hM_unit A).mpr fun _ _ _ ↦ rfl, ?_⟩
  rintro ⟨U, S, hU, _, hS_nonneg, hEq⟩
  let u := frontalSlice (mode3Prod U M) 0 0 0; let s := frontalSlice (mode3Prod S M) 0 0 0
  have hu2 : u * u = 1 := by
    simpa [u, Matrix.mul_apply, Matrix.conjTranspose_apply] using congrFun (congrFun
      (Matrix.mem_unitaryGroup_iff.mp ((isStarMUnitary_iff_frontalSlice hM_unit U).mp hU 0)) 0) 0
  have hEq0 := congrFun (congrFun (congrArg (fun T ↦ frontalSlice (mode3Prod T M) 0) hEq) 0) 0
  rw [frontalSlice_mode3Prod_starMProd hM_unit, frontalSlice_mode3Prod_starMProd hM_unit,
    frontalSlice_mode3Prod_starMConjTranspose hM_unit] at hEq0
  have hneg : (-1 : ℝ) = u * s * u :=
    (by simp [A, M] : frontalSlice (mode3Prod A M) 0 0 0 = -1).symm.trans
      (hEq0.trans (by simp [u, s, Matrix.mul_apply]))
  linarith [hS_nonneg 0 0, show u * s * u = s from by rw [mul_right_comm, hu2, one_mul]]

private lemma exists_starM_spectral_core {𝕜 : Type*} [RCLike 𝕜] {n n₃ : ℕ}
    {M : Matrix (Fin n₃) (Fin n₃) 𝕜} (hM : IsUnit M) {A : Fin n → Fin n → Fin n₃ → 𝕜}
    (hHerm : ∀ k : Fin n₃, (frontalSlice (mode3Prod A M) k).IsHermitian) :
    ∃ (U D : Fin n → Fin n → Fin n₃ → 𝕜),
      IsStarMUnitary M U ∧ IsFDiagonal D ∧ IsStarMHermitian M D ∧
      A = starMProd M (starMProd M U D) (starMConjTranspose M U) ∧
      (∀ (k : Fin n₃) (i : Fin n), RCLike.im (frontalSlice (mode3Prod D M) k i i) = 0) ∧
      (∀ k : Fin n₃, Antitone fun i : Fin n ↦ RCLike.re (frontalSlice (mode3Prod D M) k i i)) ∧
      (∀ (k : Fin n₃) (i : Fin n),
        RCLike.re (frontalSlice (mode3Prod D M) k i i) ∈ Set.range (hHerm k).eigenvalues) := by
  let spec (k : Fin n₃) := exists_unitary_spectral_of_isHermitian (hHerm k)
  let Dk : Fin n₃ → Matrix (Fin n) (Fin n) 𝕜 :=
    fun k ↦ Matrix.diagonal fun r ↦ ((spec k).choose_spec.choose r : 𝕜)
  obtain ⟨hU, _, hD_fdiag, hA_eq, hD_sl⟩ := starM_reconstruct_of_slices hM
    (fun k ↦ (spec k).choose) Dk (fun k ↦ (spec k).choose)
    (fun k ↦ (spec k).choose_spec.choose_spec.1) (fun k ↦ (spec k).choose_spec.choose_spec.1)
    (fun k i j hij ↦ Matrix.diagonal_apply_ne _ (Fin.ne_of_val_ne hij))
    (fun k ↦ (spec k).choose_spec.choose_spec.2.2.2)
  refine ⟨_, _, hU, hD_fdiag, (isStarMHermitian_iff_frontalSlice hM _).mpr fun k ↦ by
      rw [hD_sl k, Matrix.isHermitian_diagonal_iff]; exact fun r ↦ RCLike.conj_ofReal _, hA_eq,
    fun k i ↦ by rw [hD_sl k]; simp [Dk],
    fun k i j hij ↦ by
      dsimp only; rw [hD_sl k]; simpa [Dk] using (spec k).choose_spec.choose_spec.2.1 hij,
    fun k i ↦ by rw [hD_sl k]; simpa [Dk] using (spec k).choose_spec.choose_spec.2.2.1 i⟩

/-- Repaired $\star_M$-spectral theorem for any $\star_M$-Hermitian tensor
$\mathcal{A} \in \mathbb{k}_M^{n \times n}$ with invertible $M$: $\mathcal{A} =
\mathcal{U} \star_M \mathcal{D} \star_M \mathcal{U}^H$ for $\star_M$-unitary $\mathcal{U}$
and real-valued (on the transformed diagonal) $\star_M$-Hermitian f-diagonal $\mathcal{D}$. -/
theorem exists_starM_spectral_of_isStarMHermitian {𝕜 : Type*} [RCLike 𝕜] {n n₃ : ℕ}
    {M : Matrix (Fin n₃) (Fin n₃) 𝕜} (hM : IsUnit M)
    {A : Fin n → Fin n → Fin n₃ → 𝕜} (hA : IsStarMHermitian M A) :
    ∃ (U D : Fin n → Fin n → Fin n₃ → 𝕜),
      IsStarMUnitary M U ∧ IsFDiagonal D ∧ IsStarMHermitian M D ∧
      A = starMProd M (starMProd M U D) (starMConjTranspose M U) ∧
      (∀ (k : Fin n₃) (i : Fin n), RCLike.im (frontalSlice (mode3Prod D M) k i i) = 0) ∧
      (∀ k : Fin n₃,
        Antitone fun i : Fin n ↦ RCLike.re (frontalSlice (mode3Prod D M) k i i)) :=
  let ⟨U, D, hU, hD, hDh, hEq, him, hanti, _⟩ :=
    exists_starM_spectral_core hM ((isStarMHermitian_iff_frontalSlice hM A).mp hA)
  ⟨U, D, hU, hD, hDh, hEq, him, hanti⟩

/-- Repaired symmetric $\star_M$-SVD over `[RCLike 𝕜]` for invertible `M` when every transformed
frontal slice of $\mathcal{A}$ is positive semidefinite: one can take $\mathcal{U} = \mathcal{V}$
with nonnegative, ordered transformed singular values. -/
theorem exists_starMSVD_of_slicewise_posSemidef_of_isUnit {𝕜 : Type*} [RCLike 𝕜] {n n₃ : ℕ}
    {M : Matrix (Fin n₃) (Fin n₃) 𝕜} (hM : IsUnit M) {A : Fin n → Fin n → Fin n₃ → 𝕜}
    (hPSD : ∀ k : Fin n₃, (frontalSlice (mode3Prod A M) k).PosSemidef) :
    ∃ (U S : Fin n → Fin n → Fin n₃ → 𝕜),
      IsStarMUnitary M U ∧ IsFDiagonal S ∧ IsOrderedStarMSVD M A U S U ∧
      A = starMProd M (starMProd M U S) (starMConjTranspose M U) ∧
      (∀ (k : Fin n₃) (i : Fin n), frontalSlice (mode3Prod S M) k i i =
        ((Matrix.toEuclideanLin (frontalSlice (mode3Prod A M) k)).singularValues i : 𝕜)) := by
  obtain ⟨U, S, hU, hS, _, hEq, him, hanti, heig⟩ :=
    exists_starM_spectral_core hM (fun k ↦ (hPSD k).isHermitian)
  have hnonneg (k : Fin n₃) (i : Fin n) :
      0 ≤ RCLike.re (frontalSlice (mode3Prod S M) k i i) := by
    obtain ⟨j, hj⟩ := heig k i; rw [← hj]; exact (hPSD k).eigenvalues_nonneg j
  have hOrd : IsOrderedStarMSVD M A U S U :=
    ⟨hU, hU, hS, hEq, fun k i ↦ him k ⟨i.1, lt_of_lt_of_le i.2 (min_le_left n n)⟩,
      fun k i ↦ hnonneg k ⟨i.1, lt_of_lt_of_le i.2 (min_le_left n n)⟩,
      fun k _ _ hij ↦ hanti k hij⟩
  exact ⟨U, S, hU, hS, hOrd, hEq, fun k i ↦ by
    have h := hOrd.singularValues_eq hM k ⟨i.1, lt_min i.2 i.2⟩
    rwa [show Fin.castLE (min_le_left n n) ⟨i.1, lt_min i.2 i.2⟩ = i from Fin.ext rfl] at h⟩

/-- Repaired symmetric $\star_M$-SVD for real orthogonal $M \in \mathrm{O}_{n_3}(\mathbb{R})$
when every transformed frontal slice of $\mathcal{A}$ is positive semidefinite: one can take
$\mathcal{U} = \mathcal{V}$ with nonnegative, ordered singular values. -/
theorem exists_starMSVD_of_slicewise_posSemidef {n n₃ : ℕ}
    {M : Matrix (Fin n₃) (Fin n₃) ℝ} (hM : M ∈ Matrix.orthogonalGroup (Fin n₃) ℝ)
    {A : Fin n → Fin n → Fin n₃ → ℝ}
    (hPSD : ∀ k : Fin n₃, (frontalSlice (mode3Prod A M) k).PosSemidef) :
    ∃ (U S : Fin n → Fin n → Fin n₃ → ℝ),
      IsStarMUnitary M U ∧ IsFDiagonal S ∧ IsOrderedStarMSVD M A U S U ∧
      A = starMProd M (starMProd M U S) (starMConjTranspose M U) ∧
      (∀ (k : Fin n₃) (i : Fin n), frontalSlice (mode3Prod S M) k i i =
        (Matrix.toEuclideanLin (frontalSlice (mode3Prod A M) k)).singularValues i) :=
  exists_starMSVD_of_slicewise_posSemidef_of_isUnit (isUnit_of_mem_orthogonalGroup hM) hPSD

end SymmetricSVD

end Papers.arxiv_2507_12729
