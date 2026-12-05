module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ksenia Slepova, Ivan Etoku Oiye, Martin B.
   van Gijzen, "Multi-stage PDE-based image processing techniques for noisy MRI scans",
   arXiv:2509.02342, https://arxiv.org/abs/2509.02342v1. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2509_02342.Diffusion
public import PaperLib.NumericalAnalysis.LinearAlgebra.Preconditioning
public import PaperLib.Statistics.Clustering.KMeans
public import Mathlib.LinearAlgebra.Matrix.PosDef

/-!
# Finite-Difference Discretization, Lagged-Diffusion Picard Iteration, and Subdomain Deflation

This module formalizes the spatial finite-difference discretization of stationary Nordström
anisotropic diffusion, the lagged-diffusion Picard iteration, preconditioned linear systems, and
Nicolaides subdomain deflation for MRI denoising under standard Lean axioms.

On the two-dimensional Cartesian pixel grid `PixelGrid2D H W = Fin H × Fin W` with four-neighbor
Manhattan adjacency `AreGridNeighbors`, we define symmetric zero-diagonal nonnegative conductance
matrices (`IsConductanceMatrix`) and the finite-difference conductance operator
`gridConductanceMatrix c h u`, specializing it to `peronaMalikExp`, `peronaMalikRat`, and
`elasticNetRegDiffusivity` from `Diffusion.lean`. Over any finite index type `ι`, we construct
`discreteDivMatrix W`, prove its difference-sum action `(C *ᵥ v) i = ∑ j, W i j * (v j - v i)`,
symmetry, constant annihilation (discrete homogeneous Neumann boundary condition), mass
conservation, negative semidefinite Dirichlet quadratic form, and equivalence of the semi-discrete
stationary Nordström equations.

We then define `picardMatrix η W = 1 - (1 / η) • discreteDivMatrix W`, prove symmetry, positive
definiteness (`PosDef`), and unique solvability for `0 < η`, formalize `picardStep` and
`picardIter`, establish the discrete maximum/minimum principle preserving `Set.Icc a b`, and prove
quantitative Vogel–Oman majorization-minimization energy descent for `discreteElasticNetEnergy`.
Finally, we connect `picardMatrix` to left/split preconditioning and formalize Nicolaides subdomain
deflation via `subdomainDeflationMatrix C K` over a nonempty `ProbabilityTheory.IsClusterPartition`,
proving column orthogonality, full column rank, positive definiteness of `coarseMatrix A Z`,
projection idempotence, exact zero-eigenspace characterization, and the coarse-plus-deflated
solution decomposition, together with `2 × 2` pixel-grid benchmarks.

## Main declarations

* `Papers.arxiv_2509_02342.PixelGrid2D`, `Papers.arxiv_2509_02342.AreGridNeighbors`,
  `Papers.arxiv_2509_02342.IsConductanceMatrix`,
  `Papers.arxiv_2509_02342.gridConductanceMatrix`,
  `Papers.arxiv_2509_02342.isConductanceMatrix_gridConductanceMatrix`: 2D pixel grid, cardinal
  adjacency, conductance predicate, and finite-difference conductance specializations.
* `Papers.arxiv_2509_02342.discreteDivMatrix`,
  `Papers.arxiv_2509_02342.discreteDivMatrix_mulVec_apply`,
  `Papers.arxiv_2509_02342.discreteDivMatrix_mulVec_const`,
  `Papers.arxiv_2509_02342.sum_discreteDivMatrix_mulVec_eq_zero`,
  `Papers.arxiv_2509_02342.dotProduct_discreteDivMatrix_mulVec`,
  `Papers.arxiv_2509_02342.stationarySystem_iff_one_sub_smul_mulVec`: discrete divergence
  operator, discrete Neumann/conservation laws, Dirichlet form, and stationary system equivalence.
* `Papers.arxiv_2509_02342.picardMatrix`, `Papers.arxiv_2509_02342.posDef_picardMatrix`,
  `Papers.arxiv_2509_02342.existsUnique_picardMatrix_mulVec_eq`,
  `Papers.arxiv_2509_02342.picardStep`, `Papers.arxiv_2509_02342.picardIter`,
  `Papers.arxiv_2509_02342.picardStep_eq_self_iff`,
  `Papers.arxiv_2509_02342.picardStep_mem_Icc`,
  `Papers.arxiv_2509_02342.picardIter_mem_Icc`: SPD Picard matrix, unique solvability, lagged
  Picard operator/iterates, fixed-point equivalence, and discrete maximum/minimum principle.
* `Papers.arxiv_2509_02342.discreteElasticNetEnergy`,
  `Papers.arxiv_2509_02342.discreteElasticNetEnergy_picardStep_add_quad_le`,
  `Papers.arxiv_2509_02342.discreteElasticNetEnergy_picardStep_le`,
  `Papers.arxiv_2509_02342.discreteElasticNetEnergy_picardStep_lt_of_ne`: discrete regularized
  elastic net energy and Vogel–Oman majorization-minimization monotone/strict descent.
* `Papers.arxiv_2509_02342.subdomainDeflationMatrix`,
  `Papers.arxiv_2509_02342.transpose_subdomainDeflationMatrix_mul_self`,
  `Papers.arxiv_2509_02342.mulVec_subdomainDeflationMatrix_injective`,
  `Papers.arxiv_2509_02342.coarseMatrix`, `Papers.arxiv_2509_02342.posDef_coarseMatrix`,
  `Papers.arxiv_2509_02342.deflationProj`, `Papers.arxiv_2509_02342.deflationProj_mul_self`,
  `Papers.arxiv_2509_02342.deflationProj_mul_mul_eq_zero`,
  `Papers.arxiv_2509_02342.eq_coarse_add_transpose_deflationProj_mulVec`: Nicolaides subdomain
  deflation matrix, SPD Galerkin coarse operator, deflation projector, subspace eigenvalue
  annihilation, and exact deflated solution decomposition.

## Source correspondence

* `slepova_jcam.tex`, Section 2.1.1 (line 339) and Section 2.2
  (, lines 349–375):
  - Lines 349–353 — `PixelGrid2D`, `AreGridNeighbors`, `IsConductanceMatrix`,
    `gridConductanceMatrix`, `discreteDivMatrix`
  - Lines 355–358 — `stationarySystem_iff_one_sub_smul_mulVec`,
    `stationarySystem_iff_picardMatrix_mulVec`
  - Lines 360–368 — `picardMatrix`,
    `picardStep`, `picardIter`, `picardMatrix_mulVec_picardStep`,
    `picardMatrix_mulVec_picardIter_succ`, `picardStep_eq_self_iff`, `picardStep_mem_Icc`,
    `discreteElasticNetEnergy_picardStep_le`, `discreteElasticNetEnergy_picardStep_lt_of_ne`
  - Line 370 — `isSymm_picardMatrix`, `posDef_picardMatrix`, `isUnit_picardMatrix`,
    `existsUnique_picardMatrix_mulVec_eq`
  - Lines 370–373 — `leftPrecond_mulVec_apply_eq_iff`, `leftPrecond_picardMatrix_mulVec_eq_iff`,
    `posDef_symmPrecond_picardMatrix`
  - Lines 374–375 — `subdomainDeflationMatrix`, `coarseMatrix`, `posDef_coarseMatrix`,
    `deflationProj`, `deflationProj_mul_self`, `deflationProj_mul_mul_eq_zero`,
    `deflationProj_mul_mulVec_eq_zero_iff`, `eq_coarse_add_transpose_deflationProj_mulVec`

## Formalization Notes

None.
-/

@[expose] public section

open scoped Matrix

namespace Papers.arxiv_2509_02342

/-! ### Concrete 2D Cartesian pixel grid and conductance matrices -/

section PixelGridAndConductance

/-- Two-dimensional `H × W` Cartesian pixel grid `Fin H × Fin W`. -/
abbrev PixelGrid2D (H W : ℕ) : Type := Fin H × Fin W

/-- Four-neighbor cardinal (`ℓ¹` Manhattan distance `1`) adjacency on `PixelGrid2D H W`. -/
def AreGridNeighbors {H W : ℕ} (p q : PixelGrid2D H W) : Prop :=
  |(p.1 : ℤ) - (q.1 : ℤ)| + |(p.2 : ℤ) - (q.2 : ℤ)| = 1

/-- Decidability of four-neighbor adjacency `AreGridNeighbors` on `PixelGrid2D H W`. -/
instance instDecidableAreGridNeighbors {H W : ℕ} (p q : PixelGrid2D H W) :
    Decidable (AreGridNeighbors p q) :=
  inferInstanceAs (Decidable (|(p.1 : ℤ) - (q.1 : ℤ)| + |(p.2 : ℤ) - (q.2 : ℤ)| = 1))

/-- Relation-level unfolding of `AreGridNeighbors`. -/
theorem areGridNeighbors_def {H W : ℕ} : (@AreGridNeighbors H W) =
    fun p q ↦ |(p.1 : ℤ) - (q.1 : ℤ)| + |(p.2 : ℤ) - (q.2 : ℤ)| = 1 := rfl

@[simp, grind =]
theorem areGridNeighbors_iff {H W : ℕ} {p q : PixelGrid2D H W} :
    AreGridNeighbors p q ↔ |(p.1 : ℤ) - (q.1 : ℤ)| + |(p.2 : ℤ) - (q.2 : ℤ)| = 1 := Iff.rfl

/-- Symmetry of four-neighbor pixel adjacency `AreGridNeighbors`. -/
theorem areGridNeighbors_symm {H W : ℕ} {p q : PixelGrid2D H W} (h : AreGridNeighbors p q) :
    AreGridNeighbors q p := by
  rw [areGridNeighbors_iff] at h ⊢
  rwa [abs_sub_comm (q.1 : ℤ) (p.1 : ℤ), abs_sub_comm (q.2 : ℤ) (p.2 : ℤ)]

/-- Symmetric equivalence `AreGridNeighbors p q ↔ AreGridNeighbors q p`. -/
theorem areGridNeighbors_comm {H W : ℕ} {p q : PixelGrid2D H W} :
    AreGridNeighbors p q ↔ AreGridNeighbors q p := ⟨areGridNeighbors_symm, areGridNeighbors_symm⟩

/-- Irreflexivity of `AreGridNeighbors`: no pixel is a cardinal neighbor of itself. -/
theorem areGridNeighbors_irrefl {H W : ℕ} (p : PixelGrid2D H W) : ¬ AreGridNeighbors p p := by simp

/-- Cardinal-stencil decomposition of `AreGridNeighbors` into row-adjacent or column-adjacent pairs.
-/
theorem areGridNeighbors_iff_cardinal {H W : ℕ} {p q : PixelGrid2D H W} :
    AreGridNeighbors p q ↔
      (|(p.1 : ℤ) - (q.1 : ℤ)| = 1 ∧ p.2 = q.2) ∨
        (p.1 = q.1 ∧ |(p.2 : ℤ) - (q.2 : ℤ)| = 1) := by
  rw [areGridNeighbors_iff]
  have ha : 0 ≤ |(p.1 : ℤ) - (q.1 : ℤ)| := abs_nonneg _
  have hb : 0 ≤ |(p.2 : ℤ) - (q.2 : ℤ)| := abs_nonneg _
  refine ⟨fun hsum ↦ ?_, fun h ↦ by rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [h1, h2]⟩
  rcases eq_or_lt_of_le ha with ha0 | ha_pos
  · exact Or.inr ⟨Fin.ext (Int.ofNat.inj (sub_eq_zero.mp (abs_eq_zero.mp ha0.symm))), by omega⟩
  · have hb0 : |(p.2 : ℤ) - (q.2 : ℤ)| = 0 := by omega
    exact Or.inl ⟨by omega, Fin.ext (Int.ofNat.inj (sub_eq_zero.mp (abs_eq_zero.mp hb0)))⟩

/-- Structural predicate for a symmetric, entrywise nonnegative, zero-diagonal discrete conductance
matrix `W : Matrix ι ι ℝ`. -/
def IsConductanceMatrix {ι : Type*} (W : Matrix ι ι ℝ) : Prop :=
  W.IsSymm ∧ (∀ i j, 0 ≤ W i j) ∧ (∀ i, W i i = 0)

/-- Predicate-level unfolding of `IsConductanceMatrix`. -/
theorem isConductanceMatrix_def {ι : Type*} :
    (@IsConductanceMatrix ι) = fun W ↦ W.IsSymm ∧ (∀ i j, 0 ≤ W i j) ∧ (∀ i, W i i = 0) := rfl

@[simp, grind =]
theorem isConductanceMatrix_iff {ι : Type*} {W : Matrix ι ι ℝ} :
    IsConductanceMatrix W ↔ W.IsSymm ∧ (∀ i j, 0 ≤ W i j) ∧ (∀ i, W i i = 0) := Iff.rfl

/-- Symmetry projection of `IsConductanceMatrix`. -/
theorem IsConductanceMatrix.isSymm {ι : Type*} {W : Matrix ι ι ℝ} (hW : IsConductanceMatrix W) :
    W.IsSymm := hW.1

/-- Entrywise nonnegativity projection of `IsConductanceMatrix`. -/
theorem IsConductanceMatrix.nonneg {ι : Type*} {W : Matrix ι ι ℝ} (hW : IsConductanceMatrix W)
    (i j : ι) : 0 ≤ W i j := hW.2.1 i j

/-- Zero-diagonal projection of `IsConductanceMatrix`. -/
theorem IsConductanceMatrix.diag_zero {ι : Type*} {W : Matrix ι ι ℝ} (hW : IsConductanceMatrix W)
    (i : ι) : W i i = 0 := hW.2.2 i

/-- Concrete two-dimensional finite-difference conductance matrix on `PixelGrid2D H W` with grid
spacing `h` and diffusivity `c`: `(1 / h²) * c (|u p - u q| / h)` on cardinal neighbors and `0`
otherwise. -/
noncomputable def gridConductanceMatrix {H W : ℕ} (c : ℝ → ℝ) (h : ℝ)
    (u : PixelGrid2D H W → ℝ) : Matrix (PixelGrid2D H W) (PixelGrid2D H W) ℝ :=
  Matrix.of fun p q ↦ if AreGridNeighbors p q then (1 / h ^ 2) * c (|u p - u q| / h) else 0

/-- Unfolding of `gridConductanceMatrix`. -/
theorem gridConductanceMatrix_def {H W : ℕ} (c : ℝ → ℝ) (h : ℝ) (u : PixelGrid2D H W → ℝ) :
    gridConductanceMatrix c h u = Matrix.of fun p q ↦
      if AreGridNeighbors p q then (1 / h ^ 2) * c (|u p - u q| / h) else 0 := rfl

@[simp, grind =]
theorem gridConductanceMatrix_apply {H W : ℕ} (c : ℝ → ℝ) (h : ℝ) (u : PixelGrid2D H W → ℝ)
    (p q : PixelGrid2D H W) : gridConductanceMatrix c h u p q =
      if AreGridNeighbors p q then (1 / h ^ 2) * c (|u p - u q| / h) else 0 := rfl

/-- `gridConductanceMatrix c h u` is symmetric for every `c`, `h`, and `u`. -/
theorem isSymm_gridConductanceMatrix {H W : ℕ} (c : ℝ → ℝ) (h : ℝ) (u : PixelGrid2D H W → ℝ) :
    (gridConductanceMatrix c h u).IsSymm := by
  ext p q
  simp only [Matrix.transpose_apply, gridConductanceMatrix_apply, areGridNeighbors_iff,
    abs_sub_comm (q.1 : ℤ) (p.1 : ℤ), abs_sub_comm (q.2 : ℤ) (p.2 : ℤ), abs_sub_comm (u q) (u p)]

/-- Diagonal entries of `gridConductanceMatrix c h u` vanish identically. -/
theorem gridConductanceMatrix_diag_zero {H W : ℕ} (c : ℝ → ℝ) (h : ℝ) (u : PixelGrid2D H W → ℝ)
    (p : PixelGrid2D H W) : gridConductanceMatrix c h u p p = 0 := by simp

/-- Whenever `0 < h` and `c` is nonnegative on `[0, ∞)`, `gridConductanceMatrix c h u` satisfies
`IsConductanceMatrix`. -/
theorem isConductanceMatrix_gridConductanceMatrix {H W : ℕ} {c : ℝ → ℝ} {h : ℝ} (hh : 0 < h)
    (hc : ∀ g ≥ 0, 0 ≤ c g) (u : PixelGrid2D H W → ℝ) :
    IsConductanceMatrix (gridConductanceMatrix c h u) := by
  refine ⟨isSymm_gridConductanceMatrix c h u, fun p q ↦ ?_, gridConductanceMatrix_diag_zero c h u⟩
  rw [gridConductanceMatrix_apply]; split_ifs with hpq
  · exact mul_nonneg (by positivity) (hc (|u p - u q| / h) (div_nonneg (abs_nonneg _) hh.le))
  · exact le_rfl

/-- Any `IsPeronaMalikDiffusivity c` induces a conductance matrix for `0 < h`. -/
theorem isConductanceMatrix_gridConductanceMatrix_of_isPeronaMalik {H W : ℕ} {c : ℝ → ℝ} {h : ℝ}
    (hh : 0 < h) (hc : IsPeronaMalikDiffusivity c) (u : PixelGrid2D H W → ℝ) :
    IsConductanceMatrix (gridConductanceMatrix c h u) :=
  isConductanceMatrix_gridConductanceMatrix hh (isPeronaMalikDiffusivity_iff.mp hc).1 u

/-- Specialization of `isConductanceMatrix_gridConductanceMatrix` to `peronaMalikExp K`. -/
theorem isConductanceMatrix_gridConductanceMatrix_peronaMalikExp {H W : ℕ} (K : ℝ) {h : ℝ}
    (hh : 0 < h) (u : PixelGrid2D H W → ℝ) :
    IsConductanceMatrix (gridConductanceMatrix (peronaMalikExp K) h u) :=
  isConductanceMatrix_gridConductanceMatrix hh (fun g _ ↦ peronaMalikExp_nonneg K g) u

/-- Specialization of `isConductanceMatrix_gridConductanceMatrix` to `peronaMalikRat K`. -/
theorem isConductanceMatrix_gridConductanceMatrix_peronaMalikRat {H W : ℕ} (K : ℝ) {h : ℝ}
    (hh : 0 < h) (u : PixelGrid2D H W → ℝ) :
    IsConductanceMatrix (gridConductanceMatrix (peronaMalikRat K) h u) :=
  isConductanceMatrix_gridConductanceMatrix hh (fun g _ ↦ peronaMalikRat_nonneg K g) u

/-- Specialization of `isConductanceMatrix_gridConductanceMatrix` to `elasticNetRegDiffusivity`
for `0 < h`, `0 ≤ dp`, `0 ≤ K`, and `0 < ε`. -/
theorem isConductanceMatrix_gridConductanceMatrix_elasticNetReg {H W : ℕ} {dp K ε h : ℝ}
    (hh : 0 < h) (hdp : 0 ≤ dp) (hK : 0 ≤ K) (hε : 0 < ε) (u : PixelGrid2D H W → ℝ) :
    IsConductanceMatrix (gridConductanceMatrix (elasticNetRegDiffusivity dp K ε) h u) :=
  isConductanceMatrix_gridConductanceMatrix hh
    (fun g _ ↦ elasticNetRegDiffusivity_nonneg hε hdp hK g) u

end PixelGridAndConductance

/-! ### Discrete divergence operator and semi-discrete stationary system -/

section DiscreteDivergence

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Discrete divergence (negative graph Laplacian) matrix `C` associated with conductance weights
`W`, with diagonal `-∑ k, W i k` and off-diagonal entries `W i j`. -/
def discreteDivMatrix (W : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  Matrix.of fun i j ↦ if i = j then -∑ k, W i k else W i j

/-- Unfolding of `discreteDivMatrix`. -/
theorem discreteDivMatrix_def (W : Matrix ι ι ℝ) :
    discreteDivMatrix W = Matrix.of fun i j ↦ if i = j then -∑ k, W i k else W i j := rfl

@[simp, grind =]
theorem discreteDivMatrix_apply (W : Matrix ι ι ℝ) (i j : ι) :
    discreteDivMatrix W i j = if i = j then -∑ k, W i k else W i j := rfl

/-- When `∀ i, W i i = 0`, `discreteDivMatrix W = W - Matrix.diagonal (fun i ↦ ∑ k, W i k)`. -/
theorem discreteDivMatrix_eq_sub_diagonal {W : Matrix ι ι ℝ} (hdiag : ∀ i, W i i = 0) :
    discreteDivMatrix W = W - Matrix.diagonal fun i ↦ ∑ k, W i k := by
  ext i j; by_cases hij : i = j
  · subst hij; simp [hdiag i]
  · simp [hij]

/-- Pointwise difference-sum formula `(discreteDivMatrix W *ᵥ v) i = ∑ j, W i j * (v j - v i)` for
any zero-diagonal matrix `W`. -/
theorem discreteDivMatrix_mulVec_apply {W : Matrix ι ι ℝ} (hdiag : ∀ i, W i i = 0)
    (v : ι → ℝ) (i : ι) : (discreteDivMatrix W *ᵥ v) i = ∑ j, W i j * (v j - v i) := by
  rw [discreteDivMatrix_eq_sub_diagonal hdiag, Matrix.sub_mulVec, Pi.sub_apply,
    Matrix.mulVec_diagonal, Matrix.mulVec, dotProduct, Finset.sum_mul, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- Pointwise difference-sum formula for `discreteDivMatrix W` when `IsConductanceMatrix W`. -/
theorem IsConductanceMatrix.discreteDivMatrix_mulVec_apply {W : Matrix ι ι ℝ}
    (hW : IsConductanceMatrix W) (v : ι → ℝ) (i : ι) :
    (discreteDivMatrix W *ᵥ v) i = ∑ j, W i j * (v j - v i) :=
  Papers.arxiv_2509_02342.discreteDivMatrix_mulVec_apply hW.diag_zero v i

/-- Symmetry of `discreteDivMatrix W` whenever `W` is symmetric. -/
theorem isSymm_discreteDivMatrix {W : Matrix ι ι ℝ} (hSymm : W.IsSymm) :
    (discreteDivMatrix W).IsSymm := by
  ext i j; by_cases hij : i = j
  · subst hij; simp
  · simp [hij, Ne.symm hij, hSymm.apply i j]

/-- Zero row-sum / constant-annihilation property `discreteDivMatrix W *ᵥ (fun _ ↦ c) = 0`,
encoding discrete homogeneous Neumann boundary conditions for zero-diagonal `W`. -/
theorem discreteDivMatrix_mulVec_const {W : Matrix ι ι ℝ} (hdiag : ∀ i, W i i = 0) (c : ℝ) :
    discreteDivMatrix W *ᵥ (fun _ ↦ c) = 0 := by
  ext i; rw [discreteDivMatrix_mulVec_apply hdiag]; simp

/-- Sharpness witness for the zero-diagonal hypothesis in `discreteDivMatrix_mulVec_const`: on
`Fin 1`, the unit diagonal matrix `1` has nonzero self-conductance and fails to annihilate `(1)`. -/
theorem exists_discreteDivMatrix_mulVec_const_ne_zero :
    ∃ W : Matrix (Fin 1) (Fin 1) ℝ, W.IsSymm ∧ (∀ i j, 0 ≤ W i j) ∧
      discreteDivMatrix W *ᵥ (fun _ ↦ (1 : ℝ)) ≠ 0 := by
  refine ⟨1, Matrix.isSymm_one, fun i j ↦ by fin_cases i; fin_cases j; simp, fun h0 ↦ ?_⟩
  have h00 := congr_fun h0 0; simp [Matrix.mulVec, dotProduct] at h00

omit [DecidableEq ι] in
private lemma dotProduct_mulVec_comm {M : Matrix ι ι ℝ} (hM : M.IsSymm) (x y : ι → ℝ) :
    dotProduct x (M *ᵥ y) = dotProduct y (M *ᵥ x) := by
  have hvx : x ᵥ* M = M *ᵥ x := by
    ext j; simp [Matrix.vecMul, Matrix.mulVec, dotProduct, mul_comm, hM.apply]
  rw [Matrix.dotProduct_mulVec, hvx, dotProduct_comm]

/-- Discrete mass conservation `∑ i, (discreteDivMatrix W *ᵥ v) i = 0` for symmetric zero-diagonal
weights `W`. -/
theorem sum_discreteDivMatrix_mulVec_eq_zero {W : Matrix ι ι ℝ} (hSymm : W.IsSymm)
    (hdiag : ∀ i, W i i = 0) (v : ι → ℝ) : ∑ i, (discreteDivMatrix W *ᵥ v) i = 0 := by
  have h1 : ∑ i, (discreteDivMatrix W *ᵥ v) i =
      dotProduct (fun _ : ι ↦ (1 : ℝ)) (discreteDivMatrix W *ᵥ v) := by simp [dotProduct]
  rw [h1, dotProduct_mulVec_comm (isSymm_discreteDivMatrix hSymm),
    discreteDivMatrix_mulVec_const hdiag 1, dotProduct_zero]

/-- Exact Dirichlet quadratic-form identity for symmetric zero-diagonal `W`:
`dotProduct v (discreteDivMatrix W *ᵥ v) = -(1 / 2) * ∑ i, ∑ j, W i j * (v i - v j) ^ 2`. -/
theorem dotProduct_discreteDivMatrix_mulVec {W : Matrix ι ι ℝ} (hSymm : W.IsSymm)
    (hdiag : ∀ i, W i i = 0) (v : ι → ℝ) :
    dotProduct v (discreteDivMatrix W *ᵥ v) = -(1 / 2) * ∑ i, ∑ j, W i j * (v i - v j) ^ 2 := by
  have hexp : dotProduct v (discreteDivMatrix W *ᵥ v) =
      ∑ i, ∑ j, W i j * (v i * v j - v i ^ 2) := by
    simp only [dotProduct, discreteDivMatrix_mulVec_apply hdiag, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  have hswap : ∑ i, ∑ j, W i j * (v i * v j - v i ^ 2) =
      ∑ i, ∑ j, W i j * (v j * v i - v j ^ 2) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by rw [hSymm.apply i j]
  have hdouble : 2 * dotProduct v (discreteDivMatrix W *ᵥ v) =
      -∑ i, ∑ j, W i j * (v i - v j) ^ 2 := by
    calc 2 * dotProduct v (discreteDivMatrix W *ᵥ v)
        = (∑ i, ∑ j, W i j * (v i * v j - v i ^ 2)) +
            (∑ i, ∑ j, W i j * (v j * v i - v j ^ 2)) := by rw [two_mul, hexp, ← hswap]
      _ = ∑ i, ∑ j, (W i j * (v i * v j - v i ^ 2) + W i j * (v j * v i - v j ^ 2)) := by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun i _ ↦ (Finset.sum_add_distrib).symm
      _ = -∑ i, ∑ j, W i j * (v i - v j) ^ 2 := by
          rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun j _ ↦ by ring
  linarith

/-- Negative semidefiniteness of `discreteDivMatrix W` for any conductance matrix `W`. -/
theorem dotProduct_discreteDivMatrix_mulVec_nonpos {W : Matrix ι ι ℝ}
    (hW : IsConductanceMatrix W) (v : ι → ℝ) :
    dotProduct v (discreteDivMatrix W *ᵥ v) ≤ 0 := by
  rw [dotProduct_discreteDivMatrix_mulVec hW.isSymm hW.diag_zero]
  have hsum : 0 ≤ ∑ i, ∑ j, W i j * (v i - v j) ^ 2 :=
    Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦
      mul_nonneg (hW.nonneg i j) (sq_nonneg _)
  linarith

/-- Equivalence of the two forms of the semi-discrete stationary Nordström system for `η ≠ 0`:
`discreteDivMatrix (W u) *ᵥ u + η • (f - u) = 0 ↔
(1 - (1 / η) • discreteDivMatrix (W u)) *ᵥ u = f`. -/
theorem stationarySystem_iff_one_sub_smul_mulVec {η : ℝ} (hη : η ≠ 0)
    (W : (ι → ℝ) → Matrix ι ι ℝ) (f u : ι → ℝ) :
    discreteDivMatrix (W u) *ᵥ u + η • (f - u) = 0 ↔
      (1 - (1 / η) • discreteDivMatrix (W u)) *ᵥ u = f := by
  constructor
  · intro h; ext i; have hi := congr_fun h i
    simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, Pi.zero_apply, smul_eq_mul,
      Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec] at hi ⊢
    have hmul : η * (u i - 1 / η * (discreteDivMatrix (W u) *ᵥ u) i - f i) = 0 := by
      calc η * (u i - 1 / η * (discreteDivMatrix (W u) *ᵥ u) i - f i)
          = -(discreteDivMatrix (W u) *ᵥ u) i - η * (f i - u i) +
              (1 - η * (1 / η)) * (discreteDivMatrix (W u) *ᵥ u) i := by ring
        _ = 0 := by rw [mul_one_div_cancel hη, sub_self, zero_mul, add_zero]; linarith
    exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hη)
  · intro h; ext i; have hi := congr_fun h i
    simp only [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, Pi.sub_apply,
      Pi.smul_apply, Pi.add_apply, Pi.zero_apply, smul_eq_mul] at hi ⊢
    have hmul := congr_arg (η * ·) hi
    have hcancel : η * (1 / η * (discreteDivMatrix (W u) *ᵥ u) i) =
        (discreteDivMatrix (W u) *ᵥ u) i := by rw [← mul_assoc, mul_one_div_cancel hη, one_mul]
    linarith

end DiscreteDivergence

/-! ### Picard matrix, positive definiteness, maximum principle, and energy descent -/

section PicardIteration

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Picard system matrix `A(W) = 1 - (1 / η) • discreteDivMatrix W`. -/
noncomputable def picardMatrix (η : ℝ) (W : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  1 - (1 / η) • discreteDivMatrix W

/-- Unfolding of `picardMatrix`. -/
theorem picardMatrix_def (η : ℝ) (W : Matrix ι ι ℝ) :
    picardMatrix η W = 1 - (1 / η) • discreteDivMatrix W := rfl

@[simp, grind =]
theorem picardMatrix_apply (η : ℝ) (W : Matrix ι ι ℝ) (i j : ι) :
    picardMatrix η W i j = (if i = j then 1 else 0) - (1 / η) * discreteDivMatrix W i j := by
  simp [picardMatrix_def, Matrix.one_apply]

/-- Vector action `picardMatrix η W *ᵥ v = v - (1 / η) • (discreteDivMatrix W *ᵥ v)`. -/
theorem picardMatrix_mulVec (η : ℝ) (W : Matrix ι ι ℝ) (v : ι → ℝ) :
    picardMatrix η W *ᵥ v = v - (1 / η) • (discreteDivMatrix W *ᵥ v) := by
  rw [picardMatrix_def, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec]

/-- Equivalence of the semi-discrete stationary system with `picardMatrix η (W u) *ᵥ u = f` for
`η ≠ 0`. -/
theorem stationarySystem_iff_picardMatrix_mulVec {η : ℝ} (hη : η ≠ 0)
    (W : (ι → ℝ) → Matrix ι ι ℝ) (f u : ι → ℝ) :
    discreteDivMatrix (W u) *ᵥ u + η • (f - u) = 0 ↔ picardMatrix η (W u) *ᵥ u = f := by
  rw [picardMatrix_def]; exact stationarySystem_iff_one_sub_smul_mulVec hη W f u

/-- `picardMatrix η W` is symmetric whenever `W` is a conductance matrix. -/
theorem isSymm_picardMatrix (η : ℝ) {W : Matrix ι ι ℝ} (hW : IsConductanceMatrix W) :
    (picardMatrix η W).IsSymm := by
  rw [picardMatrix_def, Matrix.IsSymm, Matrix.transpose_sub, Matrix.transpose_one,
    Matrix.transpose_smul, (isSymm_discreteDivMatrix hW.isSymm).eq]

/-- Exact quadratic-form decomposition of `picardMatrix η W` into Euclidean norm squared plus the
scaled Dirichlet form. -/
theorem dotProduct_picardMatrix_mulVec (η : ℝ) {W : Matrix ι ι ℝ} (hW : IsConductanceMatrix W)
    (v : ι → ℝ) : dotProduct v (picardMatrix η W *ᵥ v) =
      dotProduct v v + (1 / (2 * η)) * ∑ i, ∑ j, W i j * (v i - v j) ^ 2 := by
  rw [picardMatrix_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul,
    dotProduct_discreteDivMatrix_mulVec hW.isSymm hW.diag_zero]
  ring

/-- Coercivity lower bound `dotProduct v v ≤ dotProduct v (picardMatrix η W *ᵥ v)` for `0 < η` and
`IsConductanceMatrix W`. -/
theorem le_dotProduct_picardMatrix_mulVec {η : ℝ} (hη : 0 < η) {W : Matrix ι ι ℝ}
    (hW : IsConductanceMatrix W) (v : ι → ℝ) :
    dotProduct v v ≤ dotProduct v (picardMatrix η W *ᵥ v) := by
  rw [dotProduct_picardMatrix_mulVec η hW v]
  have hsum : 0 ≤ ∑ i, ∑ j, W i j * (v i - v j) ^ 2 :=
    Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦
      mul_nonneg (hW.nonneg i j) (sq_nonneg _)
  linarith [mul_nonneg (by positivity : 0 ≤ 1 / (2 * η)) hsum]

omit [DecidableEq ι] in
private lemma dotProduct_self_pos_of_ne_zero {v : ι → ℝ} (hv : v ≠ 0) : 0 < dotProduct v v := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hv
  change 0 < ∑ j, v j * v j
  exact Finset.sum_pos' (fun j _ ↦ mul_self_nonneg (v j))
    ⟨i, Finset.mem_univ i, mul_self_pos.mpr hi⟩

/-- For `0 < η` and any conductance matrix `W`, `picardMatrix η W` is symmetric positive definite.
-/
theorem posDef_picardMatrix {η : ℝ} (hη : 0 < η) {W : Matrix ι ι ℝ}
    (hW : IsConductanceMatrix W) : (picardMatrix η W).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (Matrix.isHermitian_iff_isSymm.mpr (isSymm_picardMatrix η hW)) fun x hx ↦ ?_
  rw [star_trivial]
  exact (dotProduct_self_pos_of_ne_zero hx).trans_le (le_dotProduct_picardMatrix_mulVec hη hW x)

/-- Invertibility (`IsUnit`) of `picardMatrix η W` for `0 < η` and `IsConductanceMatrix W`. -/
theorem isUnit_picardMatrix {η : ℝ} (hη : 0 < η) {W : Matrix ι ι ℝ}
    (hW : IsConductanceMatrix W) : IsUnit (picardMatrix η W) :=
  (posDef_picardMatrix hη hW).isUnit

/-- Unique solvability of `picardMatrix η W *ᵥ u = b` for every `b : ι → ℝ` when `0 < η` and
`IsConductanceMatrix W`. -/
theorem existsUnique_picardMatrix_mulVec_eq {η : ℝ} (hη : 0 < η) {W : Matrix ι ι ℝ}
    (hW : IsConductanceMatrix W) (b : ι → ℝ) : ∃! u, picardMatrix η W *ᵥ u = b := by
  have hdet := (picardMatrix η W).isUnit_iff_isUnit_det.mp (isUnit_picardMatrix hη hW)
  refine ⟨(picardMatrix η W)⁻¹ *ᵥ b, ?_, fun u hu ↦ ?_⟩
  · dsimp only; rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]
  · exact (posDef_picardMatrix hη hW).mulVec_injective
      (hu.trans (by rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]))

/-- Single lagged-diffusion Picard step `u ↦ (picardMatrix η (W u))⁻¹ *ᵥ f`. -/
noncomputable def picardStep (η : ℝ) (W : (ι → ℝ) → Matrix ι ι ℝ) (f u : ι → ℝ) : ι → ℝ :=
  (picardMatrix η (W u))⁻¹ *ᵥ f

/-- Vector-level unfolding of `picardStep`. -/
theorem picardStep_def (η : ℝ) (W : (ι → ℝ) → Matrix ι ι ℝ) (f u : ι → ℝ) :
    picardStep η W f u = (picardMatrix η (W u))⁻¹ *ᵥ f := rfl

@[simp, grind =]
theorem picardStep_apply (η : ℝ) (W : (ι → ℝ) → Matrix ι ι ℝ) (f u : ι → ℝ) (i : ι) :
    picardStep η W f u i = ((picardMatrix η (W u))⁻¹ *ᵥ f) i := rfl

/-- Sequence of lagged-diffusion Picard iterates `u^n = (picardStep η W f)^[n] u₀`. -/
noncomputable def picardIter (η : ℝ) (W : (ι → ℝ) → Matrix ι ι ℝ) (f u₀ : ι → ℝ) : ℕ → ι → ℝ :=
  fun n ↦ (picardStep η W f)^[n] u₀

/-- Unfolding of `picardIter`. -/
theorem picardIter_def (η : ℝ) (W : (ι → ℝ) → Matrix ι ι ℝ) (f u₀ : ι → ℝ) (n : ℕ) :
    picardIter η W f u₀ n = (picardStep η W f)^[n] u₀ := rfl

@[simp, grind =]
theorem picardIter_zero (η : ℝ) (W : (ι → ℝ) → Matrix ι ι ℝ) (f u₀ : ι → ℝ) :
    picardIter η W f u₀ 0 = u₀ := rfl

@[simp, grind =]
theorem picardIter_succ (η : ℝ) (W : (ι → ℝ) → Matrix ι ι ℝ) (f u₀ : ι → ℝ) (n : ℕ) :
    picardIter η W f u₀ (n + 1) = picardStep η W f (picardIter η W f u₀ n) :=
  Function.iterate_succ_apply' (picardStep η W f) n u₀

/-- `picardStep η W f u` solves the frozen linear system `picardMatrix η (W u) *ᵥ v = f`. -/
theorem picardMatrix_mulVec_picardStep {η : ℝ} (hη : 0 < η) {W : (ι → ℝ) → Matrix ι ι ℝ}
    {u : ι → ℝ} (hW : IsConductanceMatrix (W u)) (f : ι → ℝ) :
    picardMatrix η (W u) *ᵥ picardStep η W f u = f := by
  have hdet := (picardMatrix η (W u)).isUnit_iff_isUnit_det.mp (isUnit_picardMatrix hη hW)
  rw [picardStep_def, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]

/-- Characterization of `picardStep η W f u = v` by `picardMatrix η (W u) *ᵥ v = f`. -/
theorem picardStep_eq_iff {η : ℝ} (hη : 0 < η) {W : (ι → ℝ) → Matrix ι ι ℝ} {u : ι → ℝ}
    (hW : IsConductanceMatrix (W u)) (f v : ι → ℝ) :
    picardStep η W f u = v ↔ picardMatrix η (W u) *ᵥ v = f :=
  ⟨fun h ↦ h ▸ picardMatrix_mulVec_picardStep hη hW f, fun hv ↦
    (posDef_picardMatrix hη hW).mulVec_injective
      ((picardMatrix_mulVec_picardStep hη hW f).trans hv.symm)⟩

/-- Consecutive iterates of `picardIter` satisfy `picardMatrix η (W (u^n)) *ᵥ u^{n+1} = f`. -/
theorem picardMatrix_mulVec_picardIter_succ {η : ℝ} (hη : 0 < η) {W : (ι → ℝ) → Matrix ι ι ℝ}
    (f u₀ : ι → ℝ) (n : ℕ) (hW : IsConductanceMatrix (W (picardIter η W f u₀ n))) :
    picardMatrix η (W (picardIter η W f u₀ n)) *ᵥ picardIter η W f u₀ (n + 1) = f := by
  rw [picardIter_succ]; exact picardMatrix_mulVec_picardStep hη hW f

/-- Fixed-point characterization: `picardStep η W f u = u` iff `u` solves the nonlinear
semi-discrete stationary Nordström system `discreteDivMatrix (W u) *ᵥ u + η • (f - u) = 0`. -/
theorem picardStep_eq_self_iff {η : ℝ} (hη : 0 < η) {W : (ι → ℝ) → Matrix ι ι ℝ} {u : ι → ℝ}
    (hW : IsConductanceMatrix (W u)) (f : ι → ℝ) :
    picardStep η W f u = u ↔ discreteDivMatrix (W u) *ᵥ u + η • (f - u) = 0 := by
  rw [picardStep_eq_iff hη hW f u, ← stationarySystem_iff_picardMatrix_mulVec hη.ne' W f u]

/-- Preservation of spatially constant images by `picardStep`. -/
theorem picardStep_const {η : ℝ} (hη : 0 < η) {W : (ι → ℝ) → Matrix ι ι ℝ} {u : ι → ℝ}
    (hW : IsConductanceMatrix (W u)) (c : ℝ) : picardStep η W (fun _ ↦ c) u = fun _ ↦ c := by
  rw [picardStep_eq_iff hη hW, picardMatrix_mulVec, discreteDivMatrix_mulVec_const hW.diag_zero c,
    smul_zero, sub_zero]

/-- Discrete maximum principle for `picardStep`: if `f j ≤ b` for all `j`, then
`picardStep η W f u i ≤ b` for all `i`. -/
theorem picardStep_le_of_le {η : ℝ} (hη : 0 < η) {W : (ι → ℝ) → Matrix ι ι ℝ} {u f : ι → ℝ}
    (hW : IsConductanceMatrix (W u)) {b : ℝ} (hf : ∀ j, f j ≤ b) (i : ι) :
    picardStep η W f u i ≤ b := by
  set v := picardStep η W f u
  obtain ⟨m, _, hm⟩ := Finset.exists_max_image Finset.univ v ⟨i, Finset.mem_univ i⟩
  have hsys := congr_fun (picardMatrix_mulVec_picardStep hη hW f) m
  rw [picardMatrix_mulVec, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
    hW.discreteDivMatrix_mulVec_apply] at hsys
  have hsum : ∑ j, W u m j * (v j - v m) ≤ 0 := Finset.sum_nonpos fun j _ ↦
    mul_nonpos_of_nonneg_of_nonpos (hW.nonneg m j) (sub_nonpos.mpr (hm j (Finset.mem_univ j)))
  have hterm : (1 / η) * ∑ j, W u m j * (v j - v m) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by positivity) hsum
  exact (hm i (Finset.mem_univ i)).trans ((by linarith : v m ≤ f m).trans (hf m))

/-- Discrete minimum principle for `picardStep`: if `a ≤ f j` for all `j`, then
`a ≤ picardStep η W f u i` for all `i`. -/
theorem le_picardStep_of_le {η : ℝ} (hη : 0 < η) {W : (ι → ℝ) → Matrix ι ι ℝ} {u f : ι → ℝ}
    (hW : IsConductanceMatrix (W u)) {a : ℝ} (hf : ∀ j, a ≤ f j) (i : ι) :
    a ≤ picardStep η W f u i := by
  set v := picardStep η W f u
  obtain ⟨m, _, hm⟩ := Finset.exists_min_image Finset.univ v ⟨i, Finset.mem_univ i⟩
  have hsys := congr_fun (picardMatrix_mulVec_picardStep hη hW f) m
  rw [picardMatrix_mulVec, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
    hW.discreteDivMatrix_mulVec_apply] at hsys
  have hsum : 0 ≤ ∑ j, W u m j * (v j - v m) := Finset.sum_nonneg fun j _ ↦
    mul_nonneg (hW.nonneg m j) (sub_nonneg.mpr (hm j (Finset.mem_univ j)))
  have hterm : 0 ≤ (1 / η) * ∑ j, W u m j * (v j - v m) := mul_nonneg (by positivity) hsum
  exact (hf m).trans ((by linarith : f m ≤ v m).trans (hm i (Finset.mem_univ i)))

/-- Sharp supremum bound `picardStep η W f u i ≤ sup_j f j` on a nonempty index set. -/
theorem picardStep_le_sup' [Nonempty ι] {η : ℝ} (hη : 0 < η) {W : (ι → ℝ) → Matrix ι ι ℝ}
    {u : ι → ℝ} (hW : IsConductanceMatrix (W u)) (f : ι → ℝ) (i : ι) :
    picardStep η W f u i ≤ Finset.univ.sup' Finset.univ_nonempty f :=
  picardStep_le_of_le hη hW (fun j ↦ Finset.le_sup' f (Finset.mem_univ j)) i

/-- Sharp infimum bound `inf_j f j ≤ picardStep η W f u i` on a nonempty index set. -/
theorem inf'_le_picardStep [Nonempty ι] {η : ℝ} (hη : 0 < η) {W : (ι → ℝ) → Matrix ι ι ℝ}
    {u : ι → ℝ} (hW : IsConductanceMatrix (W u)) (f : ι → ℝ) (i : ι) :
    Finset.univ.inf' Finset.univ_nonempty f ≤ picardStep η W f u i :=
  le_picardStep_of_le hη hW (fun j ↦ Finset.inf'_le f (Finset.mem_univ j)) i

/-- Discrete `[a, b]`-interval preservation for `picardStep`. -/
theorem picardStep_mem_Icc {η : ℝ} (hη : 0 < η) {W : (ι → ℝ) → Matrix ι ι ℝ} {u f : ι → ℝ}
    (hW : IsConductanceMatrix (W u)) {a b : ℝ} (hf : ∀ j, f j ∈ Set.Icc a b) (i : ι) :
    picardStep η W f u i ∈ Set.Icc a b :=
  ⟨le_picardStep_of_le hη hW (fun j ↦ (hf j).1) i, picardStep_le_of_le hη hW (fun j ↦ (hf j).2) i⟩

/-- For all `n ≥ 1`, `picardIter η W f u₀ n` lies entrywise in `Set.Icc a b` whenever `f` lies in
`Set.Icc a b` (independent of `u₀`). -/
theorem picardIter_mem_Icc_of_pos {η : ℝ} (hη : 0 < η) {W : (ι → ℝ) → Matrix ι ι ℝ}
    (hW : ∀ v, IsConductanceMatrix (W v)) {f : ι → ℝ} (u₀ : ι → ℝ) {a b : ℝ}
    (hf : ∀ j, f j ∈ Set.Icc a b) {n : ℕ} (hn : 1 ≤ n) (i : ι) :
    picardIter η W f u₀ n i ∈ Set.Icc a b := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [picardIter_succ]; exact picardStep_mem_Icc hη (hW _) hf i

/-- If both `f` and `u₀` take values in `Set.Icc a b` (such as `[0, 1]`-scaled MRI scans), then
every iterate `picardIter η W f u₀ n` takes values in `Set.Icc a b` for all `n : ℕ`. -/
theorem picardIter_mem_Icc {η : ℝ} (hη : 0 < η) {W : (ι → ℝ) → Matrix ι ι ℝ}
    (hW : ∀ v, IsConductanceMatrix (W v)) {f u₀ : ι → ℝ} {a b : ℝ}
    (hf : ∀ j, f j ∈ Set.Icc a b) (hu₀ : ∀ j, u₀ j ∈ Set.Icc a b) (n : ℕ) (i : ι) :
    picardIter η W f u₀ n i ∈ Set.Icc a b := by
  cases n with
  | zero => exact hu₀ i
  | succ k => exact picardIter_mem_Icc_of_pos hη hW u₀ hf (Nat.succ_pos k) i

end PicardIteration

/-! ### Vogel–Oman majorization-minimization energy descent on 2D pixel grids -/

section VogelOmanEnergy

/-- Discrete variational denoising energy on `PixelGrid2D H W` for fidelity weight `η`, spacing
`h`, and `elasticNetRegRegularizer dp K ε`. Because each undirected neighbor edge `{p, q}` appears
twice in the ordered sum over `(p, q)`, the factor `1 / 4` assigns weight `1 / 2` per undirected
edge, matching `picardMatrix η (gridConductanceMatrix c_ε h u) *ᵥ u = f`. -/
noncomputable def discreteElasticNetEnergy {H W : ℕ} (η dp K ε h : ℝ)
    (f u : PixelGrid2D H W → ℝ) : ℝ :=
  (η / 2) * (∑ p, (f p - u p) ^ 2) + (1 / 4) * ∑ p, ∑ q,
    if AreGridNeighbors p q then elasticNetRegRegularizer dp K ε (((u p - u q) / h) ^ 2) else 0

/-- Function-level unfolding of `discreteElasticNetEnergy`. -/
theorem discreteElasticNetEnergy_def {H W : ℕ} (η dp K ε h : ℝ) (f : PixelGrid2D H W → ℝ) :
    discreteElasticNetEnergy η dp K ε h f = fun u ↦ (η / 2) * (∑ p, (f p - u p) ^ 2) +
      (1 / 4) * ∑ p, ∑ q, if AreGridNeighbors p q then
        elasticNetRegRegularizer dp K ε (((u p - u q) / h) ^ 2) else 0 := rfl

@[simp, grind =]
theorem discreteElasticNetEnergy_apply {H W : ℕ} (η dp K ε h : ℝ)
    (f u : PixelGrid2D H W → ℝ) : discreteElasticNetEnergy η dp K ε h f u =
      (η / 2) * (∑ p, (f p - u p) ^ 2) + (1 / 4) * ∑ p, ∑ q,
        if AreGridNeighbors p q then
          elasticNetRegRegularizer dp K ε (((u p - u q) / h) ^ 2) else 0 := rfl

/-- Nonnegativity of `discreteElasticNetEnergy` for `0 ≤ η`, `0 ≤ K`, and `0 ≤ ε`. -/
theorem discreteElasticNetEnergy_nonneg {H W : ℕ} {η dp K ε h : ℝ} (hη : 0 ≤ η) (hK : 0 ≤ K)
    (hε : 0 ≤ ε) (f u : PixelGrid2D H W → ℝ) : 0 ≤ discreteElasticNetEnergy η dp K ε h f u := by
  rw [discreteElasticNetEnergy_apply]
  refine add_nonneg (mul_nonneg (by linarith) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
    (mul_nonneg (by norm_num) (Finset.sum_nonneg fun p _ ↦ Finset.sum_nonneg fun q _ ↦ ?_))
  split_ifs
  · rw [elasticNetRegRegularizer_apply]
    have hs : 0 ≤ ((u p - u q) / h) ^ 2 := sq_nonneg _
    exact add_nonneg (Real.rpow_nonneg (add_nonneg hs hε) _) (mul_nonneg hK hs)
  · exact le_rfl

private lemma regSum_sub_le_dirichlet_diff {H W : ℕ} {dp K ε h : ℝ} (hh : 0 < h) (hε : 0 < ε)
    (hdp₀ : 0 < dp) (hdp₂ : dp < 2) (u v : PixelGrid2D H W → ℝ) :
    let Wu := gridConductanceMatrix (elasticNetRegDiffusivity dp K ε) h u
    (1 / 4) * (∑ p, ∑ q, if AreGridNeighbors p q then
        elasticNetRegRegularizer dp K ε (((v p - v q) / h) ^ 2) else 0) -
      (1 / 4) * (∑ p, ∑ q, if AreGridNeighbors p q then
        elasticNetRegRegularizer dp K ε (((u p - u q) / h) ^ 2) else 0) ≤
      -(1 / 2) * dotProduct v (discreteDivMatrix Wu *ᵥ v) +
        (1 / 2) * dotProduct u (discreteDivMatrix Wu *ᵥ u) := by
  intro Wu
  have hWu_symm : Wu.IsSymm := isSymm_gridConductanceMatrix _ h u
  have hWu_diag : ∀ p, Wu p p = 0 := gridConductanceMatrix_diag_zero _ h u
  have hterm : ∀ p q : PixelGrid2D H W,
      (if AreGridNeighbors p q then
        elasticNetRegRegularizer dp K ε (((v p - v q) / h) ^ 2) else 0) -
      (if AreGridNeighbors p q then
        elasticNetRegRegularizer dp K ε (((u p - u q) / h) ^ 2) else 0) ≤
      Wu p q * ((v p - v q) ^ 2 - (u p - u q) ^ 2) := by
    intro p q; simp only [Wu, gridConductanceMatrix_apply]; split_ifs with hpq
    · have htan := elasticNetRegRegularizer_le_tangent K hε hdp₀ hdp₂
        (s := ((v p - v q) / h) ^ 2) (s₀ := ((u p - u q) / h) ^ 2) (sq_nonneg _) (sq_nonneg _)
      rw [deriv_elasticNetRegRegularizer_sq_eq_abs dp K hε ((u p - u q) / h),
        abs_div, abs_of_pos hh] at htan
      have hsq : ((v p - v q) / h) ^ 2 - ((u p - u q) / h) ^ 2 =
          (1 / h ^ 2) * ((v p - v q) ^ 2 - (u p - u q) ^ 2) := by ring
      have hprod : elasticNetRegDiffusivity dp K ε (|u p - u q| / h) *
          (((v p - v q) / h) ^ 2 - ((u p - u q) / h) ^ 2) =
          1 / h ^ 2 * elasticNetRegDiffusivity dp K ε (|u p - u q| / h) *
            ((v p - v q) ^ 2 - (u p - u q) ^ 2) := by rw [hsq]; ring
      linarith
    · simp
  have hsum_le :
      (∑ p, ∑ q, if AreGridNeighbors p q then
        elasticNetRegRegularizer dp K ε (((v p - v q) / h) ^ 2) else 0) -
      (∑ p, ∑ q, if AreGridNeighbors p q then
        elasticNetRegRegularizer dp K ε (((u p - u q) / h) ^ 2) else 0) ≤
      (∑ p, ∑ q, Wu p q * (v p - v q) ^ 2) - (∑ p, ∑ q, Wu p q * (u p - u q) ^ 2) := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]; refine Finset.sum_le_sum fun p _ ↦ ?_
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_le_sum fun q _ ↦ by simpa [mul_sub] using hterm p q
  rw [dotProduct_discreteDivMatrix_mulVec hWu_symm hWu_diag v,
    dotProduct_discreteDivMatrix_mulVec hWu_symm hWu_diag u]
  linarith

private lemma discreteElasticNetEnergy_add_quad_le_of_mulVec_eq {H W : ℕ} {η dp K ε h : ℝ}
    (hη : 0 < η) (hh : 0 < h) (hε : 0 < ε) (hdp₀ : 0 < dp) (hdp₂ : dp < 2) (hK : 0 ≤ K)
    (f u v : PixelGrid2D H W → ℝ)
    (hv_sys : picardMatrix η
      (gridConductanceMatrix (elasticNetRegDiffusivity dp K ε) h u) *ᵥ v = f) :
    discreteElasticNetEnergy η dp K ε h f v + (η / 2) * dotProduct (u - v)
      (picardMatrix η (gridConductanceMatrix (elasticNetRegDiffusivity dp K ε) h u) *ᵥ (u - v)) ≤
      discreteElasticNetEnergy η dp K ε h f u := by
  have hWu : IsConductanceMatrix (gridConductanceMatrix (elasticNetRegDiffusivity dp K ε) h u) :=
    isConductanceMatrix_gridConductanceMatrix_elasticNetReg hh hdp₀.le hK hε u
  have hreg := regSum_sub_le_dirichlet_diff (K := K) hh hε hdp₀ hdp₂ u v
  dsimp only at hreg
  generalize gridConductanceMatrix (elasticNetRegDiffusivity dp K ε) h u = Wu
    at hv_sys hWu hreg ⊢
  have hCu_symm : (discreteDivMatrix Wu).IsSymm := isSymm_discreteDivMatrix hWu.isSymm
  have hfid_point : ∀ p : PixelGrid2D H W, (η / 2) * ((f p - v p) ^ 2 - (f p - u p) ^ 2) =
      -(discreteDivMatrix Wu *ᵥ v) p * (u - v) p - (η / 2) * ((u - v) p * (u - v) p) := by
    intro p; have hvp := congr_fun hv_sys p
    rw [picardMatrix_mulVec, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hvp
    have hfv : η * (f p - v p) = -(discreteDivMatrix Wu *ᵥ v) p := by
      have hmul := congr_arg (η * ·) hvp
      have hcancel : η * (1 / η * (discreteDivMatrix Wu *ᵥ v) p) =
          (discreteDivMatrix Wu *ᵥ v) p := by rw [← mul_assoc, mul_one_div_cancel hη.ne', one_mul]
      linarith
    calc (η / 2) * ((f p - v p) ^ 2 - (f p - u p) ^ 2)
        = (η * (f p - v p)) * (u p - v p) - (η / 2) * ((u p - v p) * (u p - v p)) := by ring
      _ = -(discreteDivMatrix Wu *ᵥ v) p * (u - v) p - (η / 2) * ((u - v) p * (u - v) p) := by
          rw [hfv]; rfl
  have hfid : (η / 2) * (∑ p, (f p - v p) ^ 2) - (η / 2) * (∑ p, (f p - u p) ^ 2) =
      -dotProduct (u - v) (discreteDivMatrix Wu *ᵥ v) - (η / 2) * dotProduct (u - v) (u - v) := by
    rw [← mul_sub, ← Finset.sum_sub_distrib, Finset.mul_sum,
      Finset.sum_congr rfl fun p _ ↦ hfid_point p, Finset.sum_sub_distrib, ← Finset.mul_sum]
    simp [dotProduct, mul_comm]
  have hu_eq : u = v + (u - v) := by ext p; simp
  have hdir : -(1 / 2) * dotProduct v (discreteDivMatrix Wu *ᵥ v) +
      (1 / 2) * dotProduct u (discreteDivMatrix Wu *ᵥ u) =
      dotProduct (u - v) (discreteDivMatrix Wu *ᵥ v) +
        (1 / 2) * dotProduct (u - v) (discreteDivMatrix Wu *ᵥ (u - v)) := by
    have hcomm := dotProduct_mulVec_comm hCu_symm v (u - v)
    conv_lhs => rw [hu_eq]
    rw [Matrix.mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add, hcomm]; ring
  have hquad : (η / 2) * dotProduct (u - v) (picardMatrix η Wu *ᵥ (u - v)) =
      (η / 2) * dotProduct (u - v) (u - v) -
        (1 / 2) * dotProduct (u - v) (discreteDivMatrix Wu *ᵥ (u - v)) := by
    rw [picardMatrix_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul, mul_sub]
    have hcancel : (η / 2) * ((1 / η) * dotProduct (u - v) (discreteDivMatrix Wu *ᵥ (u - v))) =
        (1 / 2) * dotProduct (u - v) (discreteDivMatrix Wu *ᵥ (u - v)) := by field_simp [hη.ne']
    rw [hcancel]
  rw [discreteElasticNetEnergy_apply, discreteElasticNetEnergy_apply]; linarith

/-- Quantitative Vogel–Oman majorization-minimization sufficient-decrease inequality: one step of
`picardStep` decreases `discreteElasticNetEnergy` by at least the SPD quadratic energy
`(η / 2) * dotProduct (u - v) (picardMatrix η Wu *ᵥ (u - v))`. -/
theorem discreteElasticNetEnergy_picardStep_add_quad_le {H W : ℕ} {η dp K ε h : ℝ}
    (hη : 0 < η) (hh : 0 < h) (hε : 0 < ε) (hdp₀ : 0 < dp) (hdp₂ : dp < 2) (hK : 0 ≤ K)
    (f u : PixelGrid2D H W → ℝ) :
    let Wop := gridConductanceMatrix (elasticNetRegDiffusivity dp K ε) h
    let v := picardStep η Wop f u
    discreteElasticNetEnergy η dp K ε h f v +
        (η / 2) * dotProduct (u - v) (picardMatrix η (Wop u) *ᵥ (u - v)) ≤
      discreteElasticNetEnergy η dp K ε h f u := by
  dsimp only
  exact discreteElasticNetEnergy_add_quad_le_of_mulVec_eq hη hh hε hdp₀ hdp₂ hK f u _
    (picardMatrix_mulVec_picardStep hη
      (isConductanceMatrix_gridConductanceMatrix_elasticNetReg hh hdp₀.le hK hε u) f)

/-- Euclidean squared-step sufficient decrease `E(v) + (η / 2) * ‖u - v‖₂² ≤ E(u)`. -/
theorem discreteElasticNetEnergy_picardStep_add_norm_sq_le {H W : ℕ} {η dp K ε h : ℝ}
    (hη : 0 < η) (hh : 0 < h) (hε : 0 < ε) (hdp₀ : 0 < dp) (hdp₂ : dp < 2) (hK : 0 ≤ K)
    (f u : PixelGrid2D H W → ℝ) :
    let v := picardStep η (gridConductanceMatrix (elasticNetRegDiffusivity dp K ε) h) f u
    discreteElasticNetEnergy η dp K ε h f v + (η / 2) * dotProduct (u - v) (u - v) ≤
      discreteElasticNetEnergy η dp K ε h f u := by
  dsimp only
  have hWu := isConductanceMatrix_gridConductanceMatrix_elasticNetReg
    (dp := dp) (K := K) hh hdp₀.le hK hε u
  have hquad := discreteElasticNetEnergy_picardStep_add_quad_le hη hh hε hdp₀ hdp₂ hK f u
  dsimp only at hquad
  generalize picardStep η (gridConductanceMatrix (elasticNetRegDiffusivity dp K ε) h) f u = v
    at hquad ⊢
  generalize gridConductanceMatrix (elasticNetRegDiffusivity dp K ε) h u = Wu at hWu hquad
  linarith [mul_le_mul_of_nonneg_left
    (le_dotProduct_picardMatrix_mulVec hη hWu (u - v)) (by linarith : 0 ≤ η / 2)]

/-- Monotone energy descent of Vogel–Oman lagged-diffusion Picard iteration for the discrete
regularized elastic net energy: `E(picardStep u) ≤ E(u)`. -/
theorem discreteElasticNetEnergy_picardStep_le {H W : ℕ} {η dp K ε h : ℝ}
    (hη : 0 < η) (hh : 0 < h) (hε : 0 < ε) (hdp₀ : 0 < dp) (hdp₂ : dp < 2) (hK : 0 ≤ K)
    (f u : PixelGrid2D H W → ℝ) :
    discreteElasticNetEnergy η dp K ε h f
        (picardStep η (gridConductanceMatrix (elasticNetRegDiffusivity dp K ε) h) f u) ≤
      discreteElasticNetEnergy η dp K ε h f u := by
  have hstep := discreteElasticNetEnergy_picardStep_add_norm_sq_le hη hh hε hdp₀ hdp₂ hK f u
  dsimp only at hstep
  generalize picardStep η (gridConductanceMatrix (elasticNetRegDiffusivity dp K ε) h) f u = v
    at hstep ⊢
  have hnn : 0 ≤ (η / 2) * dotProduct (u - v) (u - v) :=
    mul_nonneg (by linarith) (Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _)
  linarith

/-- Strict Vogel–Oman energy descent whenever `picardStep ... u ≠ u`. -/
theorem discreteElasticNetEnergy_picardStep_lt_of_ne {H W : ℕ} {η dp K ε h : ℝ}
    (hη : 0 < η) (hh : 0 < h) (hε : 0 < ε) (hdp₀ : 0 < dp) (hdp₂ : dp < 2) (hK : 0 ≤ K)
    (f u : PixelGrid2D H W → ℝ)
    (hne : picardStep η (gridConductanceMatrix (elasticNetRegDiffusivity dp K ε) h) f u ≠ u) :
    discreteElasticNetEnergy η dp K ε h f
        (picardStep η (gridConductanceMatrix (elasticNetRegDiffusivity dp K ε) h) f u) <
      discreteElasticNetEnergy η dp K ε h f u := by
  have hstep := discreteElasticNetEnergy_picardStep_add_norm_sq_le hη hh hε hdp₀ hdp₂ hK f u
  dsimp only at hstep
  generalize picardStep η (gridConductanceMatrix (elasticNetRegDiffusivity dp K ε) h) f u = v
    at hstep hne ⊢
  linarith [mul_pos (by linarith : 0 < η / 2)
    (dotProduct_self_pos_of_ne_zero (sub_ne_zero.mpr hne.symm))]

/-- Equality holds in `discreteElasticNetEnergy_picardStep_le` iff `u` is a fixed point of
`picardStep`. -/
theorem discreteElasticNetEnergy_picardStep_eq_iff {H W : ℕ} {η dp K ε h : ℝ}
    (hη : 0 < η) (hh : 0 < h) (hε : 0 < ε) (hdp₀ : 0 < dp) (hdp₂ : dp < 2) (hK : 0 ≤ K)
    (f u : PixelGrid2D H W → ℝ) :
    discreteElasticNetEnergy η dp K ε h f
        (picardStep η (gridConductanceMatrix (elasticNetRegDiffusivity dp K ε) h) f u) =
      discreteElasticNetEnergy η dp K ε h f u ↔
      picardStep η (gridConductanceMatrix (elasticNetRegDiffusivity dp K ε) h) f u = u :=
  ⟨fun heq ↦ by
    by_contra hne
    exact (discreteElasticNetEnergy_picardStep_lt_of_ne hη hh hε hdp₀ hdp₂ hK f u hne).ne heq,
    fun hfp ↦ by rw [hfp]⟩

/-- The sequence of energies along `picardIter` is monotonically nonincreasing (`Antitone`). -/
theorem antitone_discreteElasticNetEnergy_picardIter {H W : ℕ} {η dp K ε h : ℝ}
    (hη : 0 < η) (hh : 0 < h) (hε : 0 < ε) (hdp₀ : 0 < dp) (hdp₂ : dp < 2) (hK : 0 ≤ K)
    (f u₀ : PixelGrid2D H W → ℝ) :
    Antitone (fun n ↦ discreteElasticNetEnergy η dp K ε h f
      (picardIter η (gridConductanceMatrix (elasticNetRegDiffusivity dp K ε) h) f u₀ n)) :=
  antitone_nat_of_succ_le fun n ↦ by
    rw [picardIter_succ]; exact discreteElasticNetEnergy_picardStep_le hη hh hε hdp₀ hdp₂ hK f _

/-- Finite-horizon telescoping bound on cumulative squared step norms along `picardIter`:
`∑ k ∈ Finset.range N, ‖u^k - u^{k+1}‖₂² ≤ (2 / η) * E(u₀)`. -/
theorem sum_dotProduct_picardIter_sub_le {H W : ℕ} {η dp K ε h : ℝ}
    (hη : 0 < η) (hh : 0 < h) (hε : 0 < ε) (hdp₀ : 0 < dp) (hdp₂ : dp < 2) (hK : 0 ≤ K)
    (f u₀ : PixelGrid2D H W → ℝ) (N : ℕ) :
    let u := picardIter η (gridConductanceMatrix (elasticNetRegDiffusivity dp K ε) h) f u₀
    ∑ k ∈ Finset.range N, dotProduct (u k - u (k + 1)) (u k - u (k + 1)) ≤
      (2 / η) * discreteElasticNetEnergy η dp K ε h f u₀ := by
  intro u
  have htel : (η / 2) * ∑ k ∈ Finset.range N, dotProduct (u k - u (k + 1)) (u k - u (k + 1)) ≤
      discreteElasticNetEnergy η dp K ε h f u₀ -
        discreteElasticNetEnergy η dp K ε h f (u N) := by
    induction N with
    | zero => simp [u]
    | succ n ih =>
      rw [Finset.sum_range_succ, mul_add]
      have hstep : discreteElasticNetEnergy η dp K ε h f (u (n + 1)) +
          (η / 2) * dotProduct (u n - u (n + 1)) (u n - u (n + 1)) ≤
          discreteElasticNetEnergy η dp K ε h f (u n) := by
        simpa only [u, picardIter_succ] using
          discreteElasticNetEnergy_picardStep_add_norm_sq_le hη hh hε hdp₀ hdp₂ hK f (u n)
      linarith
  have hEN : 0 ≤ discreteElasticNetEnergy η dp K ε h f (u N) :=
    discreteElasticNetEnergy_nonneg hη.le hK hε.le f (u N)
  have hmul := mul_le_mul_of_nonneg_left (by linarith :
    (η / 2) * ∑ k ∈ Finset.range N, dotProduct (u k - u (k + 1)) (u k - u (k + 1)) ≤
      discreteElasticNetEnergy η dp K ε h f u₀) (by positivity : 0 ≤ 2 / η)
  have hcancel : (2 / η) * ((η / 2) *
      ∑ k ∈ Finset.range N, dotProduct (u k - u (k + 1)) (u k - u (k + 1))) =
      ∑ k ∈ Finset.range N, dotProduct (u k - u (k + 1)) (u k - u (k + 1)) := by
    field_simp [hη.ne']
  rwa [hcancel] at hmul

end VogelOmanEnergy

/-! ### Preconditioned Picard system and Nicolaides subdomain deflation -/

section PreconditioningAndDeflation

section LeftAndSplitPreconditioning

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Left-preconditioned linear system equivalence `M⁻¹ *ᵥ (A *ᵥ u) = M⁻¹ *ᵥ b ↔ A *ᵥ u = b` for
invertible `M`. -/
theorem leftPrecond_mulVec_apply_eq_iff {A M : Matrix ι ι ℝ} (hM : IsUnit M) (b u : ι → ℝ) :
    M⁻¹ *ᵥ (A *ᵥ u) = M⁻¹ *ᵥ b ↔ A *ᵥ u = b := by
  rw [Matrix.mulVec_mulVec]; exact Matrix.leftPrecond_mulVec_eq_iff hM b u

/-- Left-preconditioned solution equivalence for `picardMatrix η W` under invertible `M`. -/
theorem leftPrecond_picardMatrix_mulVec_eq_iff {M : Matrix ι ι ℝ} (hM : IsUnit M)
    (η : ℝ) (W : Matrix ι ι ℝ) (b u : ι → ℝ) :
    M⁻¹ *ᵥ (picardMatrix η W *ᵥ u) = M⁻¹ *ᵥ b ↔ picardMatrix η W *ᵥ u = b :=
  leftPrecond_mulVec_apply_eq_iff hM b u

/-- Specialization of `leftPrecond_picardMatrix_mulVec_eq_iff` when `M.PosDef`. -/
theorem posDef_leftPrecond_picardMatrix_mulVec_eq_iff {M : Matrix ι ι ℝ} (hM : M.PosDef)
    (η : ℝ) (W : Matrix ι ι ℝ) (b u : ι → ℝ) :
    M⁻¹ *ᵥ (picardMatrix η W *ᵥ u) = M⁻¹ *ᵥ b ↔ picardMatrix η W *ᵥ u = b :=
  leftPrecond_mulVec_apply_eq_iff hM.isUnit b u

/-- Symmetric positive-definiteness preservation of `picardMatrix η W` under split preconditioning
`L⁻¹ * picardMatrix η W * (L⁻¹)ᵀ` for any invertible factor `L`. -/
theorem posDef_symmPrecond_picardMatrix {η : ℝ} (hη : 0 < η) {W : Matrix ι ι ℝ}
    (hW : IsConductanceMatrix W) {L : Matrix ι ι ℝ} (hL : IsUnit L) :
    (L⁻¹ * picardMatrix η W * (L⁻¹)ᵀ).PosDef := by
  have htr : (L⁻¹)ᵀ = (L⁻¹)ᴴ := (Matrix.conjTranspose_eq_transpose_of_trivial L⁻¹).symm
  rw [htr]; exact Matrix.posDef_symmPrecond (posDef_picardMatrix hη hW) hL

/-- Split-preconditioned linear system equivalence for `picardMatrix η W`. -/
theorem symmPrecond_picardMatrix_mulVec_eq_iff {L : Matrix ι ι ℝ} (hL : IsUnit L)
    (η : ℝ) (W : Matrix ι ι ℝ) (b u : ι → ℝ) :
    (L⁻¹ * picardMatrix η W * (L⁻¹)ᵀ) *ᵥ (Lᵀ *ᵥ u) = L⁻¹ *ᵥ b ↔ picardMatrix η W *ᵥ u = b :=
  Matrix.symmPrecond_transpose_mulVec_eq_iff hL b u

end LeftAndSplitPreconditioning

section NicolaidesDeflation

/-- Nicolaides subdomain indicator deflation matrix `Z : Matrix ι C ℝ` associated with subdomain
labels `C : Finset α` and subdomain family `K : α → Finset ι`. -/
def subdomainDeflationMatrix {ι α : Type*} [DecidableEq ι] (C : Finset α)
    (K : α → Finset ι) : Matrix ι C ℝ := Matrix.of fun i c ↦ if i ∈ K c.1 then 1 else 0

/-- Unfolding of `subdomainDeflationMatrix`. -/
theorem subdomainDeflationMatrix_def {ι α : Type*} [DecidableEq ι] (C : Finset α)
    (K : α → Finset ι) :
    subdomainDeflationMatrix C K = Matrix.of fun i c ↦ if i ∈ K c.1 then 1 else 0 := rfl

@[simp, grind =]
theorem subdomainDeflationMatrix_apply {ι α : Type*} [DecidableEq ι] (C : Finset α)
    (K : α → Finset ι) (i : ι) (c : C) :
    subdomainDeflationMatrix C K i c = if i ∈ K c.1 then 1 else 0 := rfl

/-- Partition-of-unity identity for `subdomainDeflationMatrix`: when `(C, K)` partitions
`Finset.univ`, summing the subdomain indicator columns yields the all-ones vector. -/
theorem subdomainDeflationMatrix_mulVec_ones {ι α : Type*} [Fintype ι] [DecidableEq ι]
    {C : Finset α} {K : α → Finset ι}
    (hpart : ProbabilityTheory.IsClusterPartition Finset.univ C K) :
    subdomainDeflationMatrix C K *ᵥ (fun _ ↦ (1 : ℝ)) = fun _ ↦ 1 := by
  classical
  ext i; obtain ⟨c₀, ⟨hc₀C, hic₀⟩, huniq⟩ := hpart.existsUnique_mem_of_mem (Finset.mem_univ i)
  change ∑ c : C, subdomainDeflationMatrix C K i c * 1 = 1
  rw [Finset.sum_eq_single ⟨c₀, hc₀C⟩]
  · simp [hic₀]
  · intro c _ hne
    simp [show i ∉ K c.1 from fun hic ↦ hne (Subtype.ext (huniq c.1 ⟨c.2, hic⟩))]
  · intro hmem; exact False.elim (hmem (Finset.mem_univ _))

/-- Column orthogonality of `subdomainDeflationMatrix C K` for any cluster partition `(C, K)` of
`Finset.univ`: `Zᵀ * Z = Matrix.diagonal (fun c : C ↦ ((K c.1).card : ℝ))`. -/
theorem transpose_subdomainDeflationMatrix_mul_self {ι α : Type*} [Fintype ι] [DecidableEq ι]
    [DecidableEq α] {C : Finset α} {K : α → Finset ι}
    (hpart : ProbabilityTheory.IsClusterPartition Finset.univ C K) :
    (subdomainDeflationMatrix C K)ᵀ * subdomainDeflationMatrix C K =
      Matrix.diagonal fun c : C ↦ ((K c.1).card : ℝ) := by
  ext c₁ c₂; rw [Matrix.mul_apply]; by_cases hcc : c₁ = c₂
  · subst hcc; rw [Matrix.diagonal_apply_eq]
    have hsq : ∀ i : ι, (subdomainDeflationMatrix C K)ᵀ c₁ i * subdomainDeflationMatrix C K i c₁ =
        if i ∈ K c₁.1 then 1 else 0 := fun i ↦ by by_cases hi : i ∈ K c₁.1 <;> simp [hi]
    rw [Finset.sum_congr rfl fun i _ ↦ hsq i, ← Finset.sum_filter]
    have hfilt : (Finset.univ : Finset ι).filter (· ∈ K c₁.1) = K c₁.1 := by ext i; simp
    rw [hfilt]; simp
  · rw [Matrix.diagonal_apply_ne _ hcc]
    have hdisj := hpart.disjoint c₁.2 c₂.2 (Subtype.coe_ne_coe.mpr hcc)
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    simp only [Matrix.transpose_apply, subdomainDeflationMatrix_apply]
    by_cases hi₁ : i ∈ K c₁.1
    · simp [hi₁, Finset.disjoint_left.mp hdisj hi₁]
    · simp [hi₁]

/-- Full column rank (`Function.Injective Z.mulVec`) of `subdomainDeflationMatrix C K` whenever
`(C, K)` partitions `Finset.univ` into nonempty subdomains. -/
theorem mulVec_subdomainDeflationMatrix_injective {ι α : Type*} [Fintype ι] [DecidableEq ι]
    {C : Finset α} {K : α → Finset ι}
    (hpart : ProbabilityTheory.IsClusterPartition Finset.univ C K)
    (hnonempty : ∀ c ∈ C, (K c).Nonempty) :
    Function.Injective (subdomainDeflationMatrix C K).mulVec := by
  classical
  intro v w hvw
  have hmul := congr_arg ((subdomainDeflationMatrix C K)ᵀ *ᵥ ·) hvw
  rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
    transpose_subdomainDeflationMatrix_mul_self hpart] at hmul
  ext c; have hc := congr_fun hmul c; rw [Matrix.mulVec_diagonal, Matrix.mulVec_diagonal] at hc
  exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr (hnonempty c.1 c.2).card_ne_zero) hc

/-- Galerkin coarse-space matrix `E = Zᵀ * A * Z` associated with fine matrix `A` and deflation
basis matrix `Z`. -/
def coarseMatrix {ι κ : Type*} [Fintype ι] (A : Matrix ι ι ℝ) (Z : Matrix ι κ ℝ) :
    Matrix κ κ ℝ := Zᵀ * A * Z

/-- Unfolding of `coarseMatrix`. -/
theorem coarseMatrix_def {ι κ : Type*} [Fintype ι] (A : Matrix ι ι ℝ) (Z : Matrix ι κ ℝ) :
    coarseMatrix A Z = Zᵀ * A * Z := rfl

@[simp, grind =]
theorem coarseMatrix_apply {ι κ : Type*} [Fintype ι] (A : Matrix ι ι ℝ) (Z : Matrix ι κ ℝ)
    (c₁ c₂ : κ) : coarseMatrix A Z c₁ c₂ = (Zᵀ * A * Z) c₁ c₂ := rfl

/-- Bridge identifying `coarseMatrix A Z` with `Matrix.amgCoarseMatrix Zᵀ A Z`. -/
theorem coarseMatrix_eq_amgCoarseMatrix {ι κ : Type*} [Fintype ι] (A : Matrix ι ι ℝ)
    (Z : Matrix ι κ ℝ) : coarseMatrix A Z = Matrix.amgCoarseMatrix Zᵀ A Z :=
  (Matrix.amgCoarseMatrix_def Zᵀ A Z).symm

/-- Symmetry inheritance of `coarseMatrix A Z`: if `A.IsSymm`, then `(coarseMatrix A Z).IsSymm`. -/
theorem isSymm_coarseMatrix {ι κ : Type*} [Fintype ι] {A : Matrix ι ι ℝ}
    (hA : A.IsSymm) (Z : Matrix ι κ ℝ) : (coarseMatrix A Z).IsSymm := by
  rw [coarseMatrix_def, Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul,
    Matrix.transpose_transpose, hA.eq, Matrix.mul_assoc]

/-- Positive-definiteness inheritance of `coarseMatrix A Z`: if `A.PosDef` and `Z.mulVec` is
injective, then `(coarseMatrix A Z).PosDef`. -/
theorem posDef_coarseMatrix {ι κ : Type*} [Fintype ι] [Fintype κ] {A : Matrix ι ι ℝ}
    (hA : A.PosDef) {Z : Matrix ι κ ℝ} (hZ : Function.Injective Z.mulVec) :
    (coarseMatrix A Z).PosDef := by
  have htr : Zᵀ = Zᴴ := (Matrix.conjTranspose_eq_transpose_of_trivial Z).symm
  rw [coarseMatrix_def, htr]; exact hA.conjTranspose_mul_mul_same hZ

/-- Invertibility (`IsUnit`) of `coarseMatrix A Z` when `A.PosDef` and `Z.mulVec` is injective. -/
theorem isUnit_coarseMatrix {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    {A : Matrix ι ι ℝ} (hA : A.PosDef) {Z : Matrix ι κ ℝ} (hZ : Function.Injective Z.mulVec) :
    IsUnit (coarseMatrix A Z) := (posDef_coarseMatrix hA hZ).isUnit

/-- Positive definiteness of `coarseMatrix A (subdomainDeflationMatrix C K)` for `A.PosDef` and
any nonempty cluster partition `(C, K)` of `Finset.univ`. -/
theorem posDef_coarseMatrix_subdomainDeflation {ι α : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.PosDef) {C : Finset α} {K : α → Finset ι}
    (hpart : ProbabilityTheory.IsClusterPartition Finset.univ C K)
    (hnonempty : ∀ c ∈ C, (K c).Nonempty) :
    (coarseMatrix A (subdomainDeflationMatrix C K)).PosDef :=
  posDef_coarseMatrix hA (mulVec_subdomainDeflationMatrix_injective hpart hnonempty)

/-- Invertibility of `coarseMatrix A (subdomainDeflationMatrix C K)` for `A.PosDef` and any
nonempty cluster partition `(C, K)` of `Finset.univ`. -/
theorem isUnit_coarseMatrix_subdomainDeflation {ι α : Type*} [Fintype ι] [DecidableEq ι]
    [DecidableEq α] {A : Matrix ι ι ℝ} (hA : A.PosDef) {C : Finset α} {K : α → Finset ι}
    (hpart : ProbabilityTheory.IsClusterPartition Finset.univ C K)
    (hnonempty : ∀ c ∈ C, (K c).Nonempty) :
    IsUnit (coarseMatrix A (subdomainDeflationMatrix C K)) :=
  (posDef_coarseMatrix_subdomainDeflation hA hpart hnonempty).isUnit

/-- Nicolaides left deflation oblique projector `P = 1 - A * Z * (coarseMatrix A Z)⁻¹ * Zᵀ`. -/
noncomputable def deflationProj {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    [DecidableEq κ] (A : Matrix ι ι ℝ) (Z : Matrix ι κ ℝ) : Matrix ι ι ℝ :=
  1 - A * Z * (coarseMatrix A Z)⁻¹ * Zᵀ

/-- Unfolding of `deflationProj`. -/
theorem deflationProj_def {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (A : Matrix ι ι ℝ) (Z : Matrix ι κ ℝ) :
    deflationProj A Z = 1 - A * Z * (coarseMatrix A Z)⁻¹ * Zᵀ := rfl

@[simp, grind =]
theorem deflationProj_apply {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (A : Matrix ι ι ℝ) (Z : Matrix ι κ ℝ) (i j : ι) :
    deflationProj A Z i j =
      (if i = j then 1 else 0) - (A * Z * (coarseMatrix A Z)⁻¹ * Zᵀ) i j := by
  simp [deflationProj_def, Matrix.one_apply]

/-- Left annihilation `Zᵀ * deflationProj A Z = 0` when `coarseMatrix A Z` is invertible. -/
theorem transpose_mul_deflationProj {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    [DecidableEq κ] {A : Matrix ι ι ℝ} {Z : Matrix ι κ ℝ}
    (hAc : IsUnit (coarseMatrix A Z)) : Zᵀ * deflationProj A Z = 0 := by
  have hdet := (coarseMatrix A Z).isUnit_iff_isUnit_det.mp hAc
  rw [deflationProj_def, Matrix.mul_sub, Matrix.mul_one]
  have hprod : Zᵀ * (A * Z * (coarseMatrix A Z)⁻¹ * Zᵀ) = Zᵀ := by
    calc Zᵀ * (A * Z * (coarseMatrix A Z)⁻¹ * Zᵀ)
        = (coarseMatrix A Z * (coarseMatrix A Z)⁻¹) * Zᵀ := by
          rw [coarseMatrix_def]; simp only [Matrix.mul_assoc]
      _ = Zᵀ := by rw [Matrix.mul_nonsing_inv _ hdet, Matrix.one_mul]
  rw [hprod, sub_self]

/-- Deflation-subspace annihilation `(deflationProj A Z * A) * Z = 0`: the deflated operator
`deflationProj A Z * A` maps every column of `Z` to zero. -/
theorem deflationProj_mul_mul_eq_zero {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    [DecidableEq κ] {A : Matrix ι ι ℝ} {Z : Matrix ι κ ℝ}
    (hAc : IsUnit (coarseMatrix A Z)) : (deflationProj A Z * A) * Z = 0 := by
  have hdet := (coarseMatrix A Z).isUnit_iff_isUnit_det.mp hAc
  rw [Matrix.mul_assoc, deflationProj_def, Matrix.sub_mul, Matrix.one_mul]
  have hprod : A * Z * (coarseMatrix A Z)⁻¹ * Zᵀ * (A * Z) = A * Z := by
    calc A * Z * (coarseMatrix A Z)⁻¹ * Zᵀ * (A * Z)
        = (A * Z) * ((coarseMatrix A Z)⁻¹ * coarseMatrix A Z) := by
          rw [coarseMatrix_def]; simp only [Matrix.mul_assoc]
      _ = A * Z := by rw [Matrix.nonsing_inv_mul _ hdet, Matrix.mul_one]
  rw [hprod, sub_self]

/-- Vector form of deflation-subspace zero-eigenvalue mapping: every vector `Z *ᵥ w` lies in the
kernel of `deflationProj A Z * A`. -/
theorem deflationProj_mul_mulVec_eq_zero {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    [DecidableEq κ] {A : Matrix ι ι ℝ} {Z : Matrix ι κ ℝ}
    (hAc : IsUnit (coarseMatrix A Z)) (w : κ → ℝ) :
    (deflationProj A Z * A) *ᵥ (Z *ᵥ w) = 0 := by
  rw [Matrix.mulVec_mulVec, deflationProj_mul_mul_eq_zero hAc, Matrix.zero_mulVec]

/-- Projection idempotence `deflationProj A Z * deflationProj A Z = deflationProj A Z` whenever
`coarseMatrix A Z` is invertible. -/
theorem deflationProj_mul_self {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    [DecidableEq κ] {A : Matrix ι ι ℝ} {Z : Matrix ι κ ℝ}
    (hAc : IsUnit (coarseMatrix A Z)) :
    deflationProj A Z * deflationProj A Z = deflationProj A Z := by
  have hPZ := deflationProj_mul_mul_eq_zero hAc
  nth_rw 2 [deflationProj_def]
  rw [Matrix.mul_sub, Matrix.mul_one,
    show deflationProj A Z * (A * Z * (coarseMatrix A Z)⁻¹ * Zᵀ) =
      ((deflationProj A Z * A) * Z) * ((coarseMatrix A Z)⁻¹ * Zᵀ) by simp only [Matrix.mul_assoc],
    hPZ, Matrix.zero_mul, sub_zero]

private lemma isSymm_nonsing_inv {κ : Type*} [Fintype κ] [DecidableEq κ] {E : Matrix κ κ ℝ}
    (hSymm : E.IsSymm) (hUnit : IsUnit E) : E⁻¹.IsSymm := by
  have hdet := E.isUnit_iff_isUnit_det.mp hUnit
  have hmul : E * (E⁻¹)ᵀ = 1 := by
    nth_rw 1 [← hSymm.eq]
    rw [← Matrix.transpose_mul, Matrix.nonsing_inv_mul E hdet, Matrix.transpose_one]
  exact (Matrix.inv_eq_right_inv hmul).symm

/-- Explicit transpose formula `(deflationProj A Z)ᵀ = 1 - Z * (coarseMatrix A Z)⁻¹ * Zᵀ * A` for
symmetric `A` and invertible `coarseMatrix A Z`. -/
theorem transpose_deflationProj {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    [DecidableEq κ] {A : Matrix ι ι ℝ} (hSymm : A.IsSymm) {Z : Matrix ι κ ℝ}
    (hAc : IsUnit (coarseMatrix A Z)) :
    (deflationProj A Z)ᵀ = 1 - Z * (coarseMatrix A Z)⁻¹ * Zᵀ * A := by
  have hEinv_symm := isSymm_nonsing_inv (isSymm_coarseMatrix hSymm Z) hAc
  rw [deflationProj_def, Matrix.transpose_sub, Matrix.transpose_one]; congr 1
  simp only [Matrix.transpose_mul, Matrix.transpose_transpose, hSymm.eq, hEinv_symm.eq,
    Matrix.mul_assoc]

/-- Intertwining identity `deflationProj A Z * A = A * (deflationProj A Z)ᵀ` for symmetric `A`. -/
theorem deflationProj_mul_eq_mul_transpose {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    [DecidableEq κ] {A : Matrix ι ι ℝ} (hSymm : A.IsSymm) {Z : Matrix ι κ ℝ}
    (hAc : IsUnit (coarseMatrix A Z)) : deflationProj A Z * A = A * (deflationProj A Z)ᵀ := by
  rw [transpose_deflationProj hSymm hAc, deflationProj_def, Matrix.sub_mul, Matrix.one_mul,
    Matrix.mul_sub, Matrix.mul_one]
  simp only [Matrix.mul_assoc]

/-- For symmetric positive definite `A` and full-column-rank `Z`, the deflated operator
`deflationProj A Z * A` is symmetric positive semidefinite (`PosSemidef`). -/
theorem posSemidef_deflationProj_mul {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    [DecidableEq κ] {A : Matrix ι ι ℝ} (hA : A.PosDef) {Z : Matrix ι κ ℝ}
    (hZ : Function.Injective Z.mulVec) : (deflationProj A Z * A).PosSemidef := by
  have hSymm : A.IsSymm := Matrix.isHermitian_iff_isSymm.mp hA.isHermitian
  have hAc : IsUnit (coarseMatrix A Z) := isUnit_coarseMatrix hA hZ
  have hPA : deflationProj A Z * A = deflationProj A Z * A * (deflationProj A Z)ᴴ := by
    rw [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.mul_assoc,
      ← deflationProj_mul_eq_mul_transpose hSymm hAc, ← Matrix.mul_assoc,
      deflationProj_mul_self hAc]
  rw [hPA]; exact hA.posSemidef.mul_mul_conjTranspose_same (deflationProj A Z)

/-- Exact kernel (zero-eigenspace) characterization of the deflated operator: for `A.PosDef` and
full-column-rank `Z`, `(deflationProj A Z * A) *ᵥ v = 0` iff `v` lies in the column space of `Z`. -/
theorem deflationProj_mul_mulVec_eq_zero_iff {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] {A : Matrix ι ι ℝ} (hA : A.PosDef) {Z : Matrix ι κ ℝ}
    (hZ : Function.Injective Z.mulVec) (v : ι → ℝ) :
    (deflationProj A Z * A) *ᵥ v = 0 ↔ ∃ w : κ → ℝ, v = Z *ᵥ w := by
  have hAc : IsUnit (coarseMatrix A Z) := isUnit_coarseMatrix hA hZ
  refine ⟨fun hv ↦ ⟨(coarseMatrix A Z)⁻¹ *ᵥ (Zᵀ *ᵥ (A *ᵥ v)), ?_⟩,
    fun ⟨w, hw⟩ ↦ hw ▸ deflationProj_mul_mulVec_eq_zero hAc w⟩
  rw [deflationProj_def, Matrix.sub_mul, Matrix.one_mul, Matrix.sub_mulVec] at hv
  have heq : A *ᵥ v = A *ᵥ (Z *ᵥ ((coarseMatrix A Z)⁻¹ *ᵥ (Zᵀ *ᵥ (A *ᵥ v)))) := by
    conv_lhs => rw [sub_eq_zero.mp hv]
    simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
  exact hA.mulVec_injective heq

/-- Deflated linear system equation: if `A *ᵥ u = b`, then
`deflationProj A Z *ᵥ (A *ᵥ u) = deflationProj A Z *ᵥ b`. -/
theorem deflationProj_mulVec_eq_of_mulVec_eq {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (A : Matrix ι ι ℝ) (Z : Matrix ι κ ℝ) {u b : ι → ℝ}
    (hu : A *ᵥ u = b) : deflationProj A Z *ᵥ (A *ᵥ u) = deflationProj A Z *ᵥ b := by rw [hu]

/-- Exact Nicolaides coarse-plus-deflated solution decomposition: for symmetric `A` with invertible
`coarseMatrix A Z`, any solution of `A *ᵥ u = b` decomposes as
`u = Z *ᵥ ((coarseMatrix A Z)⁻¹ *ᵥ (Zᵀ *ᵥ b)) + (deflationProj A Z)ᵀ *ᵥ u`. -/
theorem eq_coarse_add_transpose_deflationProj_mulVec {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] {A : Matrix ι ι ℝ} (hSymm : A.IsSymm) {Z : Matrix ι κ ℝ}
    (hAc : IsUnit (coarseMatrix A Z)) {u b : ι → ℝ} (hu : A *ᵥ u = b) :
    u = Z *ᵥ ((coarseMatrix A Z)⁻¹ *ᵥ (Zᵀ *ᵥ b)) + (deflationProj A Z)ᵀ *ᵥ u := by
  rw [transpose_deflationProj hSymm hAc, Matrix.sub_mulVec, Matrix.one_mulVec]
  have hproj : (Z * (coarseMatrix A Z)⁻¹ * Zᵀ * A) *ᵥ u =
      Z *ᵥ ((coarseMatrix A Z)⁻¹ *ᵥ (Zᵀ *ᵥ b)) := by
    rw [← hu]; simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
  rw [hproj, add_sub_cancel]

/-- Complete Nicolaides subdomain-deflated decomposition for `picardMatrix η W *ᵥ u = b` over any
nonempty cluster partition `(C, K)` of `Finset.univ`. -/
theorem picardMatrix_subdomainDeflation_decomposition {ι α : Type*} [Fintype ι] [DecidableEq ι]
    [DecidableEq α] {η : ℝ} (hη : 0 < η) {W : Matrix ι ι ℝ} (hW : IsConductanceMatrix W)
    {C : Finset α} {K : α → Finset ι}
    (hpart : ProbabilityTheory.IsClusterPartition Finset.univ C K)
    (hnonempty : ∀ c ∈ C, (K c).Nonempty) {u b : ι → ℝ}
    (hu : picardMatrix η W *ᵥ u = b) :
    let A := picardMatrix η W
    let Z := subdomainDeflationMatrix C K
    deflationProj A Z *ᵥ (A *ᵥ u) = deflationProj A Z *ᵥ b ∧
      u = Z *ᵥ ((coarseMatrix A Z)⁻¹ *ᵥ (Zᵀ *ᵥ b)) + (deflationProj A Z)ᵀ *ᵥ u := by
  intro A Z
  have hAc := isUnit_coarseMatrix_subdomainDeflation (posDef_picardMatrix hη hW) hpart hnonempty
  exact ⟨deflationProj_mulVec_eq_of_mulVec_eq A Z hu,
    eq_coarse_add_transpose_deflationProj_mulVec (isSymm_picardMatrix η hW) hAc hu⟩

end NicolaidesDeflation

end PreconditioningAndDeflation

/-! ### Concrete 2D pixel-grid benchmarks -/

section GridBenchmarks

/-- Concrete neighbor and non-neighbor benchmark on `PixelGrid2D 2 2`: `(0, 0)` is adjacent to
`(0, 1)` and `(1, 0)`, but not to `(1, 1)`. -/
theorem pixelGrid2D_two_by_two_neighbors :
    AreGridNeighbors ((0, 0) : PixelGrid2D 2 2) (0, 1) ∧
      AreGridNeighbors ((0, 0) : PixelGrid2D 2 2) (1, 0) ∧
      ¬ AreGridNeighbors ((0, 0) : PixelGrid2D 2 2) (1, 1) := by
  refine ⟨?_, ?_, ?_⟩ <;> decide

/-- Joint intended-domain benchmark on `PixelGrid2D 2 2` with `dp = 1`, `K = 1 / 10`, `ε = 10⁻⁴`,
`η = 1`, `h = 1`, non-constant `[0, 1]`-valued noisy image `f`, and zero initial iterate `u₀`: the
conductance matrix is valid, the Picard matrix is SPD, and the first Picard iterate is nontrivial,
stays inside `[0, 1]`, and strictly decreases `discreteElasticNetEnergy`. -/
theorem exists_pixelGrid2D_strict_picardStep_descent :
    ∃ (f u₀ : PixelGrid2D 2 2 → ℝ),
      (∀ p, f p ∈ Set.Icc (0 : ℝ) 1) ∧ (∀ p, u₀ p ∈ Set.Icc (0 : ℝ) 1) ∧
      let Wop := gridConductanceMatrix (elasticNetRegDiffusivity 1 (1 / 10) (1 / 10000)) 1
      IsConductanceMatrix (Wop u₀) ∧ (picardMatrix 1 (Wop u₀)).PosDef ∧
      picardStep 1 Wop f u₀ ≠ u₀ ∧ (∀ p, picardStep 1 Wop f u₀ p ∈ Set.Icc (0 : ℝ) 1) ∧
      discreteElasticNetEnergy 1 1 (1 / 10) (1 / 10000) 1 f (picardStep 1 Wop f u₀) <
        discreteElasticNetEnergy 1 1 (1 / 10) (1 / 10000) 1 f u₀ := by
  let f : PixelGrid2D 2 2 → ℝ := fun p ↦ if p = (0, 0) then 1 else 0
  let u₀ : PixelGrid2D 2 2 → ℝ := fun _ ↦ 0
  let Wop : (PixelGrid2D 2 2 → ℝ) → Matrix (PixelGrid2D 2 2) (PixelGrid2D 2 2) ℝ :=
    gridConductanceMatrix (elasticNetRegDiffusivity 1 (1 / 10) (1 / 10000)) 1
  have hf : ∀ p, f p ∈ Set.Icc (0 : ℝ) 1 := fun p ↦ by
    dsimp only [f]; split_ifs <;> constructor <;> norm_num
  have hu₀ : ∀ p, u₀ p ∈ Set.Icc (0 : ℝ) 1 := fun _ ↦ ⟨le_rfl, zero_le_one⟩
  have hWu₀ : IsConductanceMatrix (Wop u₀) :=
    isConductanceMatrix_gridConductanceMatrix_elasticNetReg
      zero_lt_one zero_le_one (by norm_num) (by norm_num) u₀
  have hne : picardStep 1 Wop f u₀ ≠ u₀ := by
    intro heq
    have hsys := picardMatrix_mulVec_picardStep zero_lt_one hWu₀ f
    have hzero : u₀ = (0 : PixelGrid2D 2 2 → ℝ) := rfl
    rw [heq, hzero, Matrix.mulVec_zero] at hsys
    have h00 := congr_fun hsys (0, 0); simp [f] at h00
  exact ⟨f, u₀, hf, hu₀, hWu₀, posDef_picardMatrix zero_lt_one hWu₀, hne,
    picardStep_mem_Icc zero_lt_one hWu₀ hf,
    discreteElasticNetEnergy_picardStep_lt_of_ne zero_lt_one zero_lt_one (by norm_num)
      zero_lt_one one_lt_two (by norm_num) f u₀ hne⟩

/-- Concrete two-row subdomain partition benchmark on `PixelGrid2D 2 2` certifying joint
satisfiability of `ProbabilityTheory.IsClusterPartition`, subdomain nonemptiness, positive
definiteness of `coarseMatrix`, projection idempotence, and deflation-subspace zero-eigenvalue
annihilation for `picardMatrix`. -/
theorem exists_pixelGrid2D_subdomainDeflation_benchmark :
    ∃ (C : Finset (Fin 2)) (K : Fin 2 → Finset (PixelGrid2D 2 2)),
      ProbabilityTheory.IsClusterPartition Finset.univ C K ∧ (∀ r ∈ C, (K r).Nonempty) ∧
      ∀ (u : PixelGrid2D 2 2 → ℝ),
        let A := picardMatrix 1
          (gridConductanceMatrix (elasticNetRegDiffusivity 1 (1 / 10) (1 / 10000)) 1 u)
        let Z := subdomainDeflationMatrix C K
        (coarseMatrix A Z).PosDef ∧ deflationProj A Z * deflationProj A Z = deflationProj A Z ∧
          (deflationProj A Z * A) * Z = 0 := by
  let K : Fin 2 → Finset (PixelGrid2D 2 2) :=
    ProbabilityTheory.voronoiCluster Finset.univ Prod.fst
  have hpart : ProbabilityTheory.IsClusterPartition Finset.univ Finset.univ K :=
    ProbabilityTheory.isClusterPartition_voronoiCluster fun _ _ ↦ Finset.mem_univ _
  have hne : ∀ r ∈ (Finset.univ : Finset (Fin 2)), (K r).Nonempty := fun r _ ↦
    ⟨(r, 0), (ProbabilityTheory.mem_voronoiCluster_iff Finset.univ Prod.fst r (r, 0)).mpr
      ⟨Finset.mem_univ _, rfl⟩⟩
  refine ⟨Finset.univ, K, hpart, hne, fun u ↦ ?_⟩
  have hWu : IsConductanceMatrix
      (gridConductanceMatrix (elasticNetRegDiffusivity 1 (1 / 10) (1 / 10000)) 1 u) :=
    isConductanceMatrix_gridConductanceMatrix_elasticNetReg
      zero_lt_one zero_le_one (by norm_num) (by norm_num) u
  have hcoarse := posDef_coarseMatrix_subdomainDeflation (posDef_picardMatrix zero_lt_one hWu)
    hpart hne
  exact ⟨hcoarse, deflationProj_mul_self hcoarse.isUnit,
    deflationProj_mul_mul_eq_zero hcoarse.isUnit⟩

end GridBenchmarks

end Papers.arxiv_2509_02342
