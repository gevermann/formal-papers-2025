module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yang Chen, Xuanrui Hu, "Spectra and
   eigenspaces of non-normal Cayley graphs", arXiv:2504.04134 (v1),
   https://arxiv.org/abs/2504.04134, DOI: https://doi.org/10.1016/j.disc.2025.114666. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import PaperLib.RepresentationTheory.Character.WalkSpectrum
public import Papers.arxiv_2504_04134.CayleyGraphBridge

import Mathlib.LinearAlgebra.Eigenspace.Charpoly
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Unitary Peter–Weyl Decomposition and Spectra and Eigenspaces of Normal Cayley Graphs

Formalizes Section 2 (`lines 94–116`, including Theorem 2.1 `\label{thm21}`, Schur's class-function
homothety formula, and the explicit eigenvalues and eigenspace bases for class-function Cayley color
graphs and normal Cayley graphs) of Yang Chen and Xuanrui Hu, *Spectra and eigenspaces of
non-normal Cayley graphs* (`main.tex`, `arXiv:2504.04134v1`).

## Main declarations

- **Unitary Peter–Weyl decomposition (`\label{thm21}`, `lines 94–101`)**:
  - `irrepMatrixCol`, `peterWeylMatrix`: normalized matrix-coefficient column vectors
    $(\rho_k)_{ij}(g) = \sqrt{d_k / |G|}\,(\rho_k(g))_{ij}$ and stacked Peter–Weyl matrix $P$.
  - `thm21_toMatrix_fourierTransform_leftRegular`, `thm21_enumerated`: coordinate-free and
    explicit $n \times n$ enumerated realizations of
    $\hat{f}(\rho_{\mathrm{reg}}) = \bar{P}\,\mathrm{diag}(I_{d_1} \otimes \hat{f}(\rho_1), \ldots,
    I_{d_r} \otimes \hat{f}(\rho_r))\,\bar{P}^{-1}$.
- **Class-function & normal Cayley graph spectra and eigenspaces (`lines 103–116`)**:
  - `character_one_eq_finrank`, `character_one_ne_zero`,
    `fourierTransform_mem_classFunction_eq_smul_id`, `classEigenvalue`.
  - `charpoly_adjMatrix_cayley_of_mem_classFunction`,
    `spectrum_adjMatrix_cayley_of_mem_classFunction`,
    `hasEigenvalue_adjMatrix_cayley_of_mem_classFunction_iff`.
  - `mulVec_adjMatrix_cayley_irrepMatrixCol`, `basisIrrepMatrixCol`,
    `eigenspace_adjMatrix_cayley_of_mem_classFunction`,
    `finrank_eigenspace_adjMatrix_cayley_of_mem_classFunction`.
  - `normalCayley_spectrum_and_eigenspace`.

## Source correspondence

- `main.tex` (`arXiv:2504.04134v1`):
  - Theorem 2.1 (`\label{thm21}`, `lines 94–101`): `irrepMatrixCol`, `peterWeylMatrix`,
    `thm21_toMatrix_fourierTransform_leftRegular`, `thm21_enumerated`.
  - Section 2 (`lines 103–110`): `fourierTransform_mem_classFunction_eq_smul_id`,
    `classEigenvalue`, `spectrum_adjMatrix_cayley_of_mem_classFunction`,
    `mulVec_adjMatrix_cayley_irrepMatrixCol`,
    `eigenspace_adjMatrix_cayley_of_mem_classFunction`.
  - Section 2 (`lines 111–116`): `normalCayley_spectrum_and_eigenspace`.
-/

public section

namespace Papers.arxiv_2504_04134

open scoped BigOperators InnerProductSpace Matrix

/-! ### 1. Normalized Matrix-Coefficient Columns and Theorem 2.1 (`\label{thm21}`) -/

section Theorem21

variable {G : Type*} [Group G] [Fintype G]
  {ι : Type*} {V : ι → Type*}
  [∀ k, NormedAddCommGroup (V k)] [∀ k, InnerProductSpace ℂ (V k)]
  (ρ : ∀ k, Representation ℂ G (V k))
  {κ : ι → Type*} [∀ k, Fintype (κ k)] [∀ k, DecidableEq (κ k)]
  (b : ∀ k, OrthonormalBasis (κ k) ℂ (V k))

/-- Normalized matrix-coefficient vector
$(\rho_k)_{ij}(g) = \sqrt{d_k / |G|}\,(\rho_k(g))_{i, j}$ on `G` (`main.tex` `line 95`). -/
noncomputable def irrepMatrixCol (k : ι) (i j : κ k) : G → ℂ :=
  fun g ↦
    ((Real.sqrt (Module.finrank ℂ (V k)) / Real.sqrt (Fintype.card G) : ℝ) : ℂ) *
      LinearMap.toMatrix (b k).toBasis (b k).toBasis (ρ k g) i j

/-- Definitional formula for `irrepMatrixCol`. -/
theorem irrepMatrixCol_def (k : ι) (i j : κ k) :
    irrepMatrixCol ρ b k i j = fun g ↦
      ((Real.sqrt (Module.finrank ℂ (V k)) / Real.sqrt (Fintype.card G) : ℝ) : ℂ) *
        LinearMap.toMatrix (b k).toBasis (b k).toBasis (ρ k g) i j :=
  (rfl)

@[simp, grind =]
theorem irrepMatrixCol_apply (k : ι) (i j : κ k) (g : G) :
    irrepMatrixCol ρ b k i j g =
      ((Real.sqrt (Module.finrank ℂ (V k)) / Real.sqrt (Fintype.card G) : ℝ) : ℂ) *
        LinearMap.toMatrix (b k).toBasis (b k).toBasis (ρ k g) i j :=
  (rfl)

/-- Stacked Peter–Weyl matrix $P$ whose column $\langle\langle k, j\rangle, i\rangle$ is
`irrepMatrixCol ρ b k i j` (`main.tex` `line 97`, ordered with outer index $j$ and inner index
$i$ within each representation block $k$). -/
noncomputable def peterWeylMatrix :
    Matrix G (Σ p : (Σ k : ι, κ k), κ p.1) ℂ :=
  Representation.peterWeylRightMatrix ρ b

/-- Definitional equality between `peterWeylMatrix` and `Representation.peterWeylRightMatrix`. -/
theorem peterWeylMatrix_def :
    peterWeylMatrix ρ b = Representation.peterWeylRightMatrix ρ b :=
  (rfl)

@[simp, grind =]
theorem peterWeylMatrix_apply (g : G) (q : Σ p : (Σ k : ι, κ k), κ p.1) :
    peterWeylMatrix ρ b g q = irrepMatrixCol ρ b q.1.1 q.2 q.1.2 g := by
  rw [peterWeylMatrix_def, Representation.peterWeylRightMatrix_apply, irrepMatrixCol_apply]

/-- For unitary representations, the entrywise complex conjugate $\bar{P}$ of `peterWeylMatrix`
equals `Representation.peterWeylLeftMatrix`. -/
theorem map_star_peterWeylMatrix_eq_peterWeylLeftMatrix
    (hunit : ∀ k g (u v : V k), ⟪ρ k g u, ρ k g v⟫_ℂ = ⟪u, v⟫_ℂ) :
    (peterWeylMatrix ρ b).map star = Representation.peterWeylLeftMatrix ρ b := by
  rw [peterWeylMatrix_def, Representation.peterWeylRightMatrix_eq_map_star ρ b hunit]
  ext g q
  simp

variable [Fintype ι] [DecidableEq ι] [∀ k, FiniteDimensional ℂ (V k)]
  [∀ k, (ρ k).IsIrreducible]
  (hind : Pairwise fun k₁ k₂ ↦ IsEmpty ((ρ k₁).Equiv (ρ k₂)))
  (hcard : Nat.card ι = Nat.card (ConjClasses G))

include hind hcard

/-- Unitarity identities $P^\dagger P = I$, $P P^\dagger = I$, $\bar{P}^\dagger \bar{P} = I$, and
$\bar{P} \bar{P}^\dagger = I$ for `peterWeylMatrix`. -/
theorem peterWeylMatrix_unitary [DecidableEq G]
    (hunit : ∀ k g (u v : V k), ⟪ρ k g u, ρ k g v⟫_ℂ = ⟪u, v⟫_ℂ) :
    (peterWeylMatrix ρ b)ᴴ * peterWeylMatrix ρ b = 1 ∧
      peterWeylMatrix ρ b * (peterWeylMatrix ρ b)ᴴ = 1 ∧
      ((peterWeylMatrix ρ b).map star)ᴴ * (peterWeylMatrix ρ b).map star = 1 ∧
      (peterWeylMatrix ρ b).map star * ((peterWeylMatrix ρ b).map star)ᴴ = 1 := by
  rw [map_star_peterWeylMatrix_eq_peterWeylLeftMatrix ρ b hunit]
  exact ⟨Representation.peterWeylRightMatrix_conjTranspose_mul_self ρ b hind hunit,
    Representation.peterWeylRightMatrix_mul_conjTranspose ρ b hind hcard hunit,
    Representation.peterWeylLeftMatrix_conjTranspose_mul_self ρ b hind hunit,
    Representation.peterWeylLeftMatrix_mul_conjTranspose ρ b hind hcard hunit⟩

/-- **Theorem 2.1 (`\label{thm21}`, coordinate-free matrix form)**: in the standard basis
`MonoidAlgebra.basis G ℂ`, the left-regular Fourier transform $\hat{f}(\rho_{\mathrm{reg}})$ factors
as $\bar{P}\,\mathrm{diag}(I_{d_k} \otimes \hat{f}(\rho_k))\,\bar{P}^\dagger$ where
$\bar{P}^\dagger \bar{P} = I$ and $\bar{P} \bar{P}^\dagger = I$. -/
theorem thm21_toMatrix_fourierTransform_leftRegular [DecidableEq G]
    (hunit : ∀ k g (u v : V k), ⟪ρ k g u, ρ k g v⟫_ℂ = ⟪u, v⟫_ℂ) (f : G → ℂ) :
    LinearMap.toMatrix (MonoidAlgebra.basis G ℂ) (MonoidAlgebra.basis G ℂ)
        (TauCeti.fourierTransform f (Representation.leftRegular ℂ G)) =
      (peterWeylMatrix ρ b).map star *
        Matrix.blockDiagonal' (fun p : (Σ k : ι, κ k) ↦
          LinearMap.toMatrix (b p.1).toBasis (b p.1).toBasis
            (TauCeti.fourierTransform f (ρ p.1))) *
        ((peterWeylMatrix ρ b).map star)ᴴ := by
  rw [Representation.toMatrix_fourierTransform_leftRegular,
    map_star_peterWeylMatrix_eq_peterWeylLeftMatrix ρ b hunit,
    ← Representation.peterWeylLeftMatrix_blockDiagonalize ρ b hind hunit f]
  have hmul := Representation.peterWeylLeftMatrix_mul_conjTranspose ρ b hind hcard hunit
  calc
    (TauCeti.rightWalkMatrix f)ᵀ
        = 1 * (TauCeti.rightWalkMatrix f)ᵀ * 1 := by simp
    _ = (Representation.peterWeylLeftMatrix ρ b * (Representation.peterWeylLeftMatrix ρ b)ᴴ) *
          (TauCeti.rightWalkMatrix f)ᵀ *
          (Representation.peterWeylLeftMatrix ρ b *
            (Representation.peterWeylLeftMatrix ρ b)ᴴ) := by rw [hmul]
    _ = Representation.peterWeylLeftMatrix ρ b *
          ((Representation.peterWeylLeftMatrix ρ b)ᴴ * (TauCeti.rightWalkMatrix f)ᵀ *
            Representation.peterWeylLeftMatrix ρ b) *
          (Representation.peterWeylLeftMatrix ρ b)ᴴ := by simp only [Matrix.mul_assoc]

omit [Fintype ι] in
/-- **Theorem 2.1 (`\label{thm21}`, explicit $n \times n$ enumerated form)**: given an enumeration
`eG : Fin n ≃ G` of $G = \{g_1, \ldots, g_n\}$ and a column enumeration
`eCol : Fin n ≃ Σ p : (Σ k : ι, κ k), κ p.1` matching `P` (`main.tex` `lines 94–100`), $\bar{P}$
is an invertible $n \times n$ unitary matrix and
$[\hat{f}(\rho_{\mathrm{reg}})]_{eG} = \bar{P}\,D\,\bar{P}^{-1}$. -/
theorem thm21_enumerated [Finite ι] [DecidableEq G] {n : ℕ}
    (hunit : ∀ k g (u v : V k), ⟪ρ k g u, ρ k g v⟫_ℂ = ⟪u, v⟫_ℂ)
    (eG : Fin n ≃ G) (eCol : Fin n ≃ Σ p : (Σ k : ι, κ k), κ p.1) (f : G → ℂ) :
    let P : Matrix (Fin n) (Fin n) ℂ :=
      Matrix.reindex eG.symm eCol.symm (peterWeylMatrix ρ b)
    let D : Matrix (Fin n) (Fin n) ℂ :=
      Matrix.reindex eCol.symm eCol.symm
        (Matrix.blockDiagonal' (fun p : (Σ k : ι, κ k) ↦
          LinearMap.toMatrix (b p.1).toBasis (b p.1).toBasis
            (TauCeti.fourierTransform f (ρ p.1))))
    let Freg : Matrix (Fin n) (Fin n) ℂ :=
      Matrix.reindex eG.symm eG.symm
        (LinearMap.toMatrix (MonoidAlgebra.basis G ℂ) (MonoidAlgebra.basis G ℂ)
          (TauCeti.fourierTransform f (Representation.leftRegular ℂ G)))
    IsUnit P ∧ IsUnit (P.map star) ∧ Freg = P.map star * D * (P.map star)⁻¹ := by
  cases nonempty_fintype ι
  intro P D Freg
  rcases peterWeylMatrix_unitary ρ b hind hcard hunit with ⟨hPtP, hPPt, hPbPt, hPbtPb⟩
  have hP_mul : Pᴴ * P = 1 := by
    have h1 : Pᴴ * P =
        Matrix.reindex eCol.symm eCol.symm ((peterWeylMatrix ρ b)ᴴ * peterWeylMatrix ρ b) := by
      ext i j
      rw [Matrix.mul_apply, Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.mul_apply]
      refine Fintype.sum_equiv eG _ _ fun k ↦ ?_
      simp [P]
    rw [h1, hPtP]
    ext i j
    simp [Matrix.one_apply]
  have hmul_P : P * Pᴴ = 1 := by
    have h1 : P * Pᴴ =
        Matrix.reindex eG.symm eG.symm (peterWeylMatrix ρ b * (peterWeylMatrix ρ b)ᴴ) := by
      ext i j
      rw [Matrix.mul_apply, Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.mul_apply]
      refine Fintype.sum_equiv eCol _ _ fun k ↦ ?_
      simp [P]
    rw [h1, hPPt]
    ext i j
    simp [Matrix.one_apply]
  set Pbar : Matrix (Fin n) (Fin n) ℂ := P.map star
  have hPbar_apply : ∀ i j, Pbar i j = star (peterWeylMatrix ρ b (eG i) (eCol j)) := by
    intro i j
    simp [Pbar, P]
  have hPbar_mul : Pbarᴴ * Pbar = 1 := by
    have h1 : Pbarᴴ * Pbar = Matrix.reindex eCol.symm eCol.symm
        (((peterWeylMatrix ρ b).map star)ᴴ * (peterWeylMatrix ρ b).map star) := by
      ext i j
      rw [Matrix.mul_apply, Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.mul_apply]
      refine Fintype.sum_equiv eG _ _ fun k ↦ ?_
      simp [hPbar_apply]
    rw [h1, hPbPt]
    ext i j
    simp [Matrix.one_apply]
  have hmul_Pbar : Pbar * Pbarᴴ = 1 := by
    have h1 : Pbar * Pbarᴴ = Matrix.reindex eG.symm eG.symm
        ((peterWeylMatrix ρ b).map star * ((peterWeylMatrix ρ b).map star)ᴴ) := by
      ext i j
      rw [Matrix.mul_apply, Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.mul_apply]
      refine Fintype.sum_equiv eCol _ _ fun k ↦ ?_
      simp [hPbar_apply]
    rw [h1, hPbtPb]
    ext i j
    simp [Matrix.one_apply]
  have huP : IsUnit P := ⟨⟨P, Pᴴ, hmul_P, hP_mul⟩, rfl⟩
  have huPbar : IsUnit Pbar := ⟨⟨Pbar, Pbarᴴ, hmul_Pbar, hPbar_mul⟩, rfl⟩
  have hinv : Pbar⁻¹ = Pbarᴴ := Matrix.inv_eq_right_inv hmul_Pbar
  refine ⟨huP, huPbar, ?_⟩
  rw [hinv]
  have hF := thm21_toMatrix_fourierTransform_leftRegular ρ b hind hcard hunit f
  dsimp only [Freg]
  rw [hF]
  ext i j
  rw [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.mul_apply, Matrix.mul_apply]
  simp only [Equiv.symm_symm]
  refine Fintype.sum_equiv eCol.symm _ _ fun m ↦ ?_
  congr 1
  · rw [Matrix.mul_apply, Matrix.mul_apply]
    refine Fintype.sum_equiv eCol.symm _ _ fun l ↦ ?_
    simp [hPbar_apply, D]
  · simp [hPbar_apply]

end Theorem21

/-! ### 2. Class-Function & Normal Cayley Graph Spectra and Eigenspaces (`lines 103–116`) -/

section ClassFunctionCayley

variable {G : Type*} [Group G]

/-- Character degree identity $\chi_\rho(1) = \dim_{\mathbb{C}} V$. -/
theorem character_one_eq_finrank {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (σ : Representation ℂ G V) :
    σ.character 1 = (Module.finrank ℂ V : ℂ) :=
  Representation.char_one σ

/-- For an irreducible representation $\sigma$, $\chi_\sigma(1) \neq 0$. -/
theorem character_one_ne_zero {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (σ : Representation ℂ G V) [σ.IsIrreducible] :
    σ.character 1 ≠ 0 := by
  rw [character_one_eq_finrank]
  exact Nat.cast_ne_zero.mpr
    (Representation.IsIrreducible.finrank_pos (inferInstance : σ.IsIrreducible)).ne'

variable [Fintype G]

/-- **Schur class-function homothety (`main.tex` `lines 103–104`)**: if `f` is a class function on
`G` and `σ` is irreducible with character `χ`, then $\hat{f}(\sigma) = \lambda\,\mathrm{id}_V$ with
$\lambda = \frac{1}{\chi(1)} \sum_{g \in G} f(g)\,\chi(g)$. -/
theorem fourierTransform_mem_classFunction_eq_smul_id {V : Type*} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (σ : Representation ℂ G V) [σ.IsIrreducible]
    {f : G → ℂ} (hf : f ∈ TauCeti.ClassFunction ℂ G) :
    TauCeti.fourierTransform f σ =
      ((σ.character 1)⁻¹ * ∑ g : G, f g * σ.character g) • LinearMap.id := by
  have hconj : ∀ s t : G, f (t * s * t⁻¹) = f s := fun s t ↦
    TauCeti.ClassFunction.mem_iff.mp hf s t
  rw [TauCeti.fourierTransform_of_isConjInvariant hconj σ, character_one_eq_finrank, div_eq_inv_mul]

/-- The $k$-th irreducible character eigenvalue
$\lambda_k(\alpha) = \frac{1}{\chi_k(1)} \sum_{g \in G} \alpha(g)\,\chi_k(g)$ of a Cayley color
graph (`main.tex` `line 106`). -/
noncomputable def classEigenvalue {ι : Type*} {V : ι → Type*}
    [∀ k, AddCommGroup (V k)] [∀ k, Module ℂ (V k)]
    (ρ : ∀ k, Representation ℂ G (V k)) (k : ι) (α : G → ℂ) : ℂ :=
  ((ρ k).character 1)⁻¹ * ∑ g : G, α g * (ρ k).character g

/-- Definitional formula for `classEigenvalue`. -/
theorem classEigenvalue_def {ι : Type*} {V : ι → Type*}
    [∀ k, AddCommGroup (V k)] [∀ k, Module ℂ (V k)]
    (ρ : ∀ k, Representation ℂ G (V k)) (k : ι) (α : G → ℂ) :
    classEigenvalue ρ k α = ((ρ k).character 1)⁻¹ * ∑ g : G, α g * (ρ k).character g :=
  (rfl)

/-- Rewriting `classEigenvalue` with denominator `Module.finrank ℂ (V k)`. -/
theorem classEigenvalue_eq_div_finrank {ι : Type*} {V : ι → Type*}
    [∀ k, AddCommGroup (V k)] [∀ k, Module ℂ (V k)] [∀ k, FiniteDimensional ℂ (V k)]
    (ρ : ∀ k, Representation ℂ G (V k)) (k : ι) (α : G → ℂ) :
    classEigenvalue ρ k α =
      (∑ g : G, α g * (ρ k).character g) / (Module.finrank ℂ (V k) : ℂ) := by
  rw [classEigenvalue_def, character_one_eq_finrank, div_eq_inv_mul]

section CompleteFamily

variable {ι : Type*} [Fintype ι] {V : ι → Type*}
  [∀ k, AddCommGroup (V k)] [∀ k, Module ℂ (V k)] [∀ k, FiniteDimensional ℂ (V k)]
  (ρ : ∀ k, Representation ℂ G (V k)) [∀ k, (ρ k).IsIrreducible]
  (hind : Pairwise fun k₁ k₂ ↦ IsEmpty ((ρ k₁).Equiv (ρ k₂)))
  (hcard : Nat.card ι = Nat.card (ConjClasses G))

include hind hcard

/-- Characteristic polynomial of `(ColorGraph.cayley G α).adjMatrix` for a class function `α`:
$\prod_{k \in \iota} (X - \lambda_k(\alpha))^{d_k^2}$. -/
theorem charpoly_adjMatrix_cayley_of_mem_classFunction [DecidableEq G] {α : G → ℂ}
    (hα : α ∈ TauCeti.ClassFunction ℂ G) :
    (ColorGraph.cayley G α).adjMatrix.charpoly =
      ∏ k : ι, (Polynomial.X - Polynomial.C (classEigenvalue ρ k α)) ^
        (Module.finrank ℂ (V k) ^ 2) := by
  have hconj : ∀ s t : G, α (t * s * t⁻¹) = α s := fun s t ↦
    TauCeti.ClassFunction.mem_iff.mp hα s t
  rw [ColorGraph.adjMatrix_cayley_eq_rightWalkMatrix,
    Representation.charpoly_rightWalkMatrix_of_isConjInvariant ρ hind hcard hconj]
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  rw [← classEigenvalue_eq_div_finrank]

omit [Fintype ι] in
/-- **Class-function Cayley spectrum (`main.tex` `lines 105–106`)**: for a class function `α`,
`spectrum ℂ (ColorGraph.cayley G α).adjMatrix` is the set of character ratios
`{classEigenvalue ρ k α | k : ι}`. -/
theorem spectrum_adjMatrix_cayley_of_mem_classFunction [Finite ι] [DecidableEq G] {α : G → ℂ}
    (hα : α ∈ TauCeti.ClassFunction ℂ G) :
    spectrum ℂ (ColorGraph.cayley G α).adjMatrix =
      Set.range (fun k : ι ↦ classEigenvalue ρ k α) := by
  have hconj : ∀ s t : G, α (t * s * t⁻¹) = α s := fun s t ↦
    TauCeti.ClassFunction.mem_iff.mp hα s t
  ext μ
  rw [← ColorGraph.hasEigenvalue_toLin'_adjMatrix_iff_mem_spectrum,
    ColorGraph.adjMatrix_cayley_eq_rightWalkMatrix,
    Representation.hasEigenvalue_rightWalkMatrix_iff_of_isConjInvariant ρ hind hcard hconj,
    Set.mem_range]
  refine ⟨fun ⟨k, hk⟩ ↦ ⟨k, (classEigenvalue_eq_div_finrank ρ k α).trans hk.symm⟩,
    fun ⟨k, hk⟩ ↦ ⟨k, hk.symm.trans (classEigenvalue_eq_div_finrank ρ k α)⟩⟩

omit [Fintype ι] in
/-- Eigenvalue characterization for `(ColorGraph.cayley G α).adjMatrix.toLin'` when `α` is a class
function. -/
theorem hasEigenvalue_adjMatrix_cayley_of_mem_classFunction_iff [Finite ι] [DecidableEq G]
    {α : G → ℂ} (hα : α ∈ TauCeti.ClassFunction ℂ G) (μ : ℂ) :
    Module.End.HasEigenvalue (ColorGraph.cayley G α).adjMatrix.toLin' μ ↔
      ∃ k : ι, classEigenvalue ρ k α = μ := by
  rw [ColorGraph.hasEigenvalue_toLin'_adjMatrix_iff_mem_spectrum,
    spectrum_adjMatrix_cayley_of_mem_classFunction ρ hind hcard hα, Set.mem_range]

/-- Geometric multiplicity of `μ` for `(ColorGraph.cayley G α).adjMatrix` when `α` is a class
function: $\sum_{\lambda_k(\alpha) = \mu} d_k^2$. -/
theorem finrank_eigenspace_adjMatrix_cayley_of_mem_classFunction [DecidableEq G] {α : G → ℂ}
    (hα : α ∈ TauCeti.ClassFunction ℂ G) (μ : ℂ) :
    Module.finrank ℂ (Module.End.eigenspace (ColorGraph.cayley G α).adjMatrix.toLin' μ) =
      ∑ k ∈ Finset.univ.filter (fun k : ι ↦ classEigenvalue ρ k α = μ),
        Module.finrank ℂ (V k) ^ 2 := by
  have hconj : ∀ s t : G, α (t * s * t⁻¹) = α s := fun s t ↦
    TauCeti.ClassFunction.mem_iff.mp hα s t
  rw [ColorGraph.adjMatrix_cayley_eq_rightWalkMatrix,
    Representation.finrank_eigenspace_rightWalkMatrix_of_isConjInvariant ρ hind hcard hconj]
  congr 1
  ext k
  simp [classEigenvalue_eq_div_finrank]

end CompleteFamily

section UnitaryEigenspaces

variable {ι : Type*}
  {V : ι → Type*}
  [∀ k, NormedAddCommGroup (V k)] [∀ k, InnerProductSpace ℂ (V k)]
  [∀ k, FiniteDimensional ℂ (V k)]
  (ρ : ∀ k, Representation ℂ G (V k)) [∀ k, (ρ k).IsIrreducible]
  {κ : ι → Type*} [∀ k, Fintype (κ k)] [∀ k, DecidableEq (κ k)]
  (b : ∀ k, OrthonormalBasis (κ k) ℂ (V k))
  (hind : Pairwise fun k₁ k₂ ↦ IsEmpty ((ρ k₁).Equiv (ρ k₂)))
  (hcard : Nat.card ι = Nat.card (ConjClasses G))

include hind

/-- Diagonalization of `(ColorGraph.cayley G α).adjMatrix` by `peterWeylMatrix` for any class
function `α`: $P^\dagger \mathrm{adj}(\Gamma(G; \alpha)) P = \mathrm{diag}(\lambda_k(\alpha))$. -/
theorem peterWeylMatrix_diagonalize_cayley_of_mem_classFunction [Finite ι] [DecidableEq ι]
    (hunit : ∀ k g (u v : V k), ⟪ρ k g u, ρ k g v⟫_ℂ = ⟪u, v⟫_ℂ)
    {α : G → ℂ} (hα : α ∈ TauCeti.ClassFunction ℂ G) :
    (peterWeylMatrix ρ b)ᴴ * (ColorGraph.cayley G α).adjMatrix * peterWeylMatrix ρ b =
      Matrix.diagonal (fun q : (Σ p : (Σ k : ι, κ k), κ p.1) ↦ classEigenvalue ρ q.1.1 α) := by
  have hconj : ∀ s t : G, α (t * s * t⁻¹) = α s := fun s t ↦
    TauCeti.ClassFunction.mem_iff.mp hα s t
  rw [peterWeylMatrix_def, ColorGraph.adjMatrix_cayley_eq_rightWalkMatrix,
    Representation.peterWeylRightMatrix_diagonalize_of_isConjInvariant ρ hind hunit b hconj]
  ext q₁ q₂
  simp only [Matrix.diagonal_apply, classEigenvalue_eq_div_finrank]

include hcard

/-- **Universal eigenvector equation (`main.tex` `lines 107–109`)**: for any class function `α`,
each column `irrepMatrixCol ρ b k i j` (independent of `α`) is an eigenvector of
`(ColorGraph.cayley G α).adjMatrix` with eigenvalue `classEigenvalue ρ k α`. -/
theorem mulVec_adjMatrix_cayley_irrepMatrixCol [Finite ι]
    (hunit : ∀ k g (u v : V k), ⟪ρ k g u, ρ k g v⟫_ℂ = ⟪u, v⟫_ℂ)
    {α : G → ℂ} (hα : α ∈ TauCeti.ClassFunction ℂ G)
    (k : ι) (i j : κ k) :
    (ColorGraph.cayley G α).adjMatrix *ᵥ irrepMatrixCol ρ b k i j =
      classEigenvalue ρ k α • irrepMatrixCol ρ b k i j := by
  classical
  cases nonempty_fintype ι
  have hdiag := peterWeylMatrix_diagonalize_cayley_of_mem_classFunction ρ b hind hunit hα
  have hPPt := (peterWeylMatrix_unitary ρ b hind hcard hunit).2.1
  have hmul : (ColorGraph.cayley G α).adjMatrix * peterWeylMatrix ρ b =
      peterWeylMatrix ρ b *
        Matrix.diagonal (fun q : (Σ p : (Σ k : ι, κ k), κ p.1) ↦ classEigenvalue ρ q.1.1 α) := by
    calc
      (ColorGraph.cayley G α).adjMatrix * peterWeylMatrix ρ b
          = (1 : Matrix G G ℂ) * ((ColorGraph.cayley G α).adjMatrix * peterWeylMatrix ρ b) := by
            simp
      _ = (peterWeylMatrix ρ b * (peterWeylMatrix ρ b)ᴴ) *
            ((ColorGraph.cayley G α).adjMatrix * peterWeylMatrix ρ b) := by rw [hPPt]
      _ = peterWeylMatrix ρ b *
            ((peterWeylMatrix ρ b)ᴴ * (ColorGraph.cayley G α).adjMatrix *
              peterWeylMatrix ρ b) := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hdiag]
  let q₀ : Σ p : (Σ k : ι, κ k), κ p.1 := ⟨⟨k, j⟩, i⟩
  ext g
  have hcol : irrepMatrixCol ρ b k i j = fun s ↦ peterWeylMatrix ρ b s q₀ := by
    funext s
    exact (peterWeylMatrix_apply ρ b s q₀).symm
  have hentry := congrFun₂ hmul g q₀
  rw [Matrix.mul_apply, Matrix.mul_diagonal] at hentry
  simpa [Matrix.mulVec, dotProduct, hcol, Pi.smul_apply, smul_eq_mul, mul_comm] using hentry

/-- Every normalized matrix-coefficient column `irrepMatrixCol ρ b k i j` is nonzero. -/
theorem irrepMatrixCol_ne_zero [Finite ι]
    (hunit : ∀ k g (u v : V k), ⟪ρ k g u, ρ k g v⟫_ℂ = ⟪u, v⟫_ℂ)
    (k : ι) (i j : κ k) :
    irrepMatrixCol ρ b k i j ≠ 0 := by
  classical
  cases nonempty_fintype ι
  intro h0
  have hPtP := (peterWeylMatrix_unitary ρ b hind hcard hunit).1
  let q₀ : Σ p : (Σ k : ι, κ k), κ p.1 := ⟨⟨k, j⟩, i⟩
  have h1 := congrFun₂ hPtP q₀ q₀
  rw [Matrix.mul_apply, Matrix.one_apply_eq] at h1
  have hsum0 : ∑ g : G, (peterWeylMatrix ρ b)ᴴ q₀ g * peterWeylMatrix ρ b g q₀ = 0 := by
    refine Finset.sum_eq_zero fun g _ ↦ ?_
    have hg : irrepMatrixCol ρ b k i j g = 0 := congrFun h0 g
    rw [peterWeylMatrix_apply]
    dsimp only [q₀]
    rw [hg, mul_zero]
  rw [hsum0] at h1
  exact zero_ne_one h1

/-- Linear isomorphism `(Σ p : (Σ k : ι, κ k), κ p.1) → ℂ ≃ₗ[ℂ] (G → ℂ)` given by multiplication by
`peterWeylMatrix ρ b`. -/
noncomputable def peterWeylVecLinearEquiv [Fintype ι]
    (hunit : ∀ k g (u v : V k), ⟪ρ k g u, ρ k g v⟫_ℂ = ⟪u, v⟫_ℂ) :
    ((Σ p : (Σ k : ι, κ k), κ p.1) → ℂ) ≃ₗ[ℂ] (G → ℂ) where
  toFun c := (peterWeylMatrix ρ b).mulVecLin c
  invFun v := (peterWeylMatrix ρ b)ᴴ.mulVecLin v
  left_inv c := by
    classical
    change (peterWeylMatrix ρ b)ᴴ *ᵥ (peterWeylMatrix ρ b *ᵥ c) = c
    rw [Matrix.mulVec_mulVec, (peterWeylMatrix_unitary ρ b hind hcard hunit).1, Matrix.one_mulVec]
  right_inv v := by
    classical
    change peterWeylMatrix ρ b *ᵥ ((peterWeylMatrix ρ b)ᴴ *ᵥ v) = v
    rw [Matrix.mulVec_mulVec, (peterWeylMatrix_unitary ρ b hind hcard hunit).2.1, Matrix.one_mulVec]
  map_add' := (peterWeylMatrix ρ b).mulVecLin.map_add
  map_smul' := (peterWeylMatrix ρ b).mulVecLin.map_smul

/-- The complete family of columns `irrepMatrixCol ρ b` forms a `ℂ`-basis of `G → ℂ`. -/
noncomputable def basisIrrepMatrixCol [Fintype ι]
    (hunit : ∀ k g (u v : V k), ⟪ρ k g u, ρ k g v⟫_ℂ = ⟪u, v⟫_ℂ) :
    Module.Basis (Σ p : (Σ k : ι, κ k), κ p.1) ℂ (G → ℂ) :=
  (Pi.basisFun ℂ (Σ p : (Σ k : ι, κ k), κ p.1)).map (peterWeylVecLinearEquiv ρ b hind hcard hunit)

@[simp]
theorem basisIrrepMatrixCol_apply [Fintype ι]
    (hunit : ∀ k g (u v : V k), ⟪ρ k g u, ρ k g v⟫_ℂ = ⟪u, v⟫_ℂ)
    (q : Σ p : (Σ k : ι, κ k), κ p.1) :
    basisIrrepMatrixCol ρ b hind hcard hunit q = irrepMatrixCol ρ b q.1.1 q.2 q.1.2 := by
  classical
  ext g
  rw [basisIrrepMatrixCol, Module.Basis.map_apply, Pi.basisFun_apply]
  change ((peterWeylMatrix ρ b).mulVecLin (Pi.single q 1)) g =
    irrepMatrixCol ρ b q.1.1 q.2 q.1.2 g
  rw [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Finset.sum_eq_single q]
  · rw [Pi.single_eq_same, mul_one, peterWeylMatrix_apply]
  · intro r _ hr
    rw [Pi.single_eq_of_ne hr, mul_zero]
  · intro hq
    exact absurd (Finset.mem_univ q) hq

/-- **Exact eigenspace decomposition for class-function Cayley color graphs (`main.tex`
`lines 107–109`)**: for any class function `α` and scalar `μ`, the `μ`-eigenspace of
`(ColorGraph.cayley G α).adjMatrix.toLin'` is spanned by the columns `irrepMatrixCol ρ b k i j`
whose character ratio `classEigenvalue ρ k α` equals `μ`. -/
theorem eigenspace_adjMatrix_cayley_of_mem_classFunction [Finite ι] [DecidableEq G]
    (hunit : ∀ k g (u v : V k), ⟪ρ k g u, ρ k g v⟫_ℂ = ⟪u, v⟫_ℂ)
    {α : G → ℂ} (hα : α ∈ TauCeti.ClassFunction ℂ G) (μ : ℂ) :
    Module.End.eigenspace (ColorGraph.cayley G α).adjMatrix.toLin' μ =
      Submodule.span ℂ
        { v : G → ℂ | ∃ (k : ι) (i j : κ k),
            classEigenvalue ρ k α = μ ∧ v = irrepMatrixCol ρ b k i j } := by
  classical
  cases nonempty_fintype ι
  apply le_antisymm
  · intro v hv
    rw [ColorGraph.mem_eigenspace_toLin'_adjMatrix_iff] at hv
    let B := basisIrrepMatrixCol ρ b hind hcard hunit
    rw [← B.sum_repr v]
    refine Submodule.sum_mem _ fun q _ ↦ ?_
    by_cases hq : classEigenvalue ρ q.1.1 α = μ
    · refine Submodule.smul_mem _ (B.repr v q) (Submodule.subset_span ?_)
      exact ⟨q.1.1, q.2, q.1.2, hq, basisIrrepMatrixCol_apply ρ b hind hcard hunit q⟩
    · have hrepr0 : B.repr v q = 0 := by
        have hAv : (ColorGraph.cayley G α).adjMatrix.toLin' v =
            ∑ r, (B.repr v r * classEigenvalue ρ r.1.1 α) • B r := by
          conv_lhs => rw [← B.sum_repr v, map_sum]
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          rw [map_smul, Matrix.toLin'_apply, basisIrrepMatrixCol_apply,
            mulVec_adjMatrix_cayley_irrepMatrixCol ρ b hind hcard hunit hα,
            ← basisIrrepMatrixCol_apply ρ b hind hcard hunit r, smul_smul]
        have hμv : (ColorGraph.cayley G α).adjMatrix.toLin' v =
            ∑ r, (B.repr v r * μ) • B r := by
          rw [Matrix.toLin'_apply, hv]
          conv_lhs => rw [← B.sum_repr v, Finset.smul_sum]
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          rw [smul_smul, mul_comm]
        have heq := congrArg (B.coord q) (hAv.symm.trans hμv)
        simp only [map_sum, map_smul, Module.Basis.coord_apply, B.repr_self, Finsupp.single_apply,
          smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
          ↓reduceIte] at heq
        have hsub : B.repr v q * (classEigenvalue ρ q.1.1 α - μ) = 0 := by
          linear_combination heq
        exact (mul_eq_zero.mp hsub).resolve_right (sub_ne_zero.mpr hq)
      simp [hrepr0]
  · rw [Submodule.span_le]
    rintro v ⟨k, i, j, rfl, rfl⟩
    rw [SetLike.mem_coe, ColorGraph.mem_eigenspace_toLin'_adjMatrix_iff]
    exact mulVec_adjMatrix_cayley_irrepMatrixCol ρ b hind hcard hunit hα k i j

/-- **Normal Cayley graph spectrum and eigenspaces (`main.tex` `lines 111–116`)**: for a
conjugacy-closed subset $S \subseteq G$, the normal Cayley graph $\Gamma(G, S) =
\Gamma(G; \mathbf{1}_S)$ has spectrum $\{\frac{1}{\chi_k(1)} \sum_{g \in S} \chi_k(g)\}$ and
eigenspaces spanned by `irrepMatrixCol ρ b k i j`. -/
theorem normalCayley_spectrum_and_eigenspace [Finite ι] [DecidableEq G]
    (hunit : ∀ k g (u v : V k), ⟪ρ k g u, ρ k g v⟫_ℂ = ⟪u, v⟫_ℂ)
    {S : Set G} [DecidablePred (· ∈ S)] (hNorm : ∀ g x : G, x ∈ S → g * x * g⁻¹ ∈ S) :
    let α : G → ℂ := S.indicator 1
    let lam : ι → ℂ := fun k ↦
      ((ρ k).character 1)⁻¹ * ∑ g ∈ Finset.univ.filter (· ∈ S), (ρ k).character g
    α ∈ TauCeti.ClassFunction ℂ G ∧
      (∀ k : ι, classEigenvalue ρ k α = lam k) ∧
      spectrum ℂ (ColorGraph.cayley G α).adjMatrix = Set.range lam ∧
      ∀ μ : ℂ,
        Module.End.eigenspace (ColorGraph.cayley G α).adjMatrix.toLin' μ =
          Submodule.span ℂ
            { v : G → ℂ | ∃ (k : ι) (i j : κ k), lam k = μ ∧ v = irrepMatrixCol ρ b k i j } := by
  intro α lam
  have hα : α ∈ TauCeti.ClassFunction ℂ G :=
    (ColorGraph.indicator_one_mem_classFunction_iff S).mpr hNorm
  have hlam : ∀ k : ι, classEigenvalue ρ k α = lam k := fun k ↦ by
    simp only [classEigenvalue_def, α, lam, Finset.sum_filter, Set.indicator_apply, Pi.one_apply,
      ite_mul, one_mul, zero_mul]
  refine ⟨hα, hlam, ?_, fun μ ↦ ?_⟩
  · rw [spectrum_adjMatrix_cayley_of_mem_classFunction ρ hind hcard hα]
    ext μ
    simp [hlam]
  · rw [eigenspace_adjMatrix_cayley_of_mem_classFunction ρ b hind hcard hunit hα μ]
    simp_rw [hlam]

end UnitaryEigenspaces

end ClassFunctionCayley

end Papers.arxiv_2504_04134

end
