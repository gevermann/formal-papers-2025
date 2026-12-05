module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Julius Herb, Felix Fritzen, "Accelerating
   Conjugate Gradient Solvers for Homogenization Problems with Unitary Neural Operators",
   arXiv:2508.02681, https://arxiv.org/abs/2508.02681v2. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Fourier.CircularConvolution2D
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Regular Grids, Parametric Linear PDEs, and Fourier Neural Operators

Formalization of regular-grid discretizations and vectorization equivalences, parametric linear
partial differential equations and matrix-valued Green's integral operators, continuous neural
operator architectures, discrete two-dimensional Fourier Neural Operator (FNO) layers, and
frequency-mode conjugate-symmetry parameterization from Sections 1.5, 1.6, 2, and 3.1 of
Julius Herb and Felix Fritzen, *Accelerating Conjugate Gradient Solvers for Homogenization Problems
with Unitary Neural Operators* (`arXiv:2508.02681v2`, 2026-02-04), under standard Lean axioms.

## Main declarations

* **Grids, DOF counts, vectorization, Hadamard product, symmetric part**: `RegularGrid`,
  `card_regularGrid`, `gridElemCount`, `gridNodeCount`, `periodicFreeNodeCount`,
  `dirichletFreeNodeCount`, `dirichletFreeNodeCount_pos`, `totalDofCount`, `DiscreteField`,
  `nodeMajorVecEquiv`, `compMajorVecEquiv`, `DiscreteEuclideanField`, `nodeMajorEuclideanEquiv`,
  `compMajorEuclideanEquiv`, `prodCommEuclideanEquiv`, `hadamardProd`,
  `dotProduct_hadamardProd_assoc`, `diagonal_mulVec_eq_hadamardProd`, `symmPart`,
  `isSymm_symmPart`, `symmPart_eq_self_of_isSymm`, `symmPart_idem`, `dotProduct_symmPart_mulVec`.
* **Parametric linear PDEs and Green's operators**: `IsParametricPDESolution`,
  `parametricSolutionOp`, `apply_eq_iff_eq_parametricSolutionOp`,
  `existsUnique_parametricPDESolution`, `greensIntegralOp`, `greensIntegralOp_smul`,
  `greensIntegralOp_add_apply`, `greensConvOp`, `greensIntegralOp_eq_greensConvOp_of_sub`,
  `mulVec_sum_greens_eq`.
* **Continuous and discrete 2D Neural Operators**: `neuralOpLift`, `neuralOpLayer`,
  `neuralOpLayer_zero_bypass_id_eq_greensIntegralOp`, `neuralOpLayer_id_smul`,
  `neuralOpLayer_id_add_apply`, `fnoContinuousLayer`, `fno_integral_eq_conv_of_sub`,
  `neuralOpLayer_eq_fnoContinuousLayer_of_sub`, `neuralOpProj`, `neuralOpMultiLayer`,
  `neuralOpArchitecture`, `multiChannelCircConv2D`, `fnoSpectralConv2D`,
  `fnoSpectralConv2D_eq_multiChannelCircConv2D`, `fnoLayer2D`,
  `fnoLayer2D_eq_multiChannelCircConv2D`.
* **Mode sets, conjugate symmetry, and 2D real-valuedness**: `modeInterval`,
  `natCast_card_modeInterval`, `card_modeInterval`, `paperModeConj`, `trueModeConj`, `conjModeSet`,
  `fnoParamKernel`, `fnoParamKernel_conjSymm`, `unitaryDFT2D_multiplier_real_iff`,
  `erratumModeKernel`, `erratumModeKernel_paper_conjSymm`, `erratumModeKernel_impulse_im_eq`,
  `erratumModeKernel_impulse_im_ne_zero`.

## Source correspondence

* `main.tex` (`arXiv:2508.02681v2`, 2026-02-04):
  * Sections 1.5 & 3.1: `RegularGrid`
    through `symmPart`.
  * Sections 1.6 & 2.2:
    `IsParametricPDESolution` through `mulVec_sum_greens_eq`.
  * Section 2.2.1:
    `neuralOpLift` through `neuralOpArchitecture`.
  * Section 2.2.2: `multiChannelCircConv2D` through
    `erratumModeKernel_impulse_im_ne_zero`.

## Formalization Notes

* **2D+ mode conjugation in `\eqref{eq:fno-complex-conjugate}` and `\eqref{eq:fno-def-param}`
  (`arXiv:2508.02681v2`, 2026-02-04, Section 2.2.2, lines 886–906)**:
  Equation `\eqref{eq:fno-complex-conjugate}` defines $\mathrm{conj}(k_1, \dots, k_{d-1}, k_d) =
  (k_1, \dots, k_{d-1}, -k_d)$ (negating only the last coordinate, as in half-spectrum `rfftn`
  layouts) and `\eqref{eq:fno-def-param}` extends weights from $\mathcal{K}$ to
  $\mathcal{K}_{\mathrm{c}}$ via this map. On a full $d$-dimensional DFT grid with $d \ge 2$,
  however, a Fourier multiplier preserves real signals if and only if
  $\overline{\widehat{K}(\xi)} = \widehat{K}(-\xi)$ (`unitaryDFT2D_multiplier_real_iff`). On
  `Fin 3 × Fin 3` ($n = 9$, $M = 1$, $c = 1$), `erratumModeKernel` satisfies
  `\eqref{eq:fno-complex-conjugate}` identically (`erratumModeKernel_paper_conjSymm`), yet maps
  the real unit impulse at $(0, 0)$ to imaginary part $\sqrt{3}/9 \ne 0$ at $(1, 0)$
  (`erratumModeKernel_impulse_im_eq`, `erratumModeKernel_impulse_im_ne_zero`).
-/

public section

namespace Papers.arxiv_2508_02681

open scoped BigOperators Matrix

/-! ### Section 1.5 & 3.1: Regular Grids, DOF Counts, Vectorization, Hadamard Product, Symmetry -/

section RegularGrids

/-- A $d$-dimensional zero-indexed regular grid $\prod_{i : \mathrm{Fin}\,d} \mathrm{Fin}(N_i)$. -/
abbrev RegularGrid (d : ℕ) (N : Fin d → ℕ) : Type := ∀ i : Fin d, Fin (N i)
/-- The cardinality of `RegularGrid d N` equals $\prod_{i=0}^{d-1} N_i$. -/
theorem card_regularGrid {d : ℕ} (N : Fin d → ℕ) :
    Fintype.card (RegularGrid d N) = ∏ i : Fin d, N i := by simp [RegularGrid]
/-- Number of elements $N_{\mathrm{elem}} = \prod_{i=0}^{d-1} N_i$ in a regular grid. -/
def gridElemCount {d : ℕ} (N : Fin d → ℕ) : ℕ := ∏ i : Fin d, N i
theorem gridElemCount_def {d : ℕ} : gridElemCount (d := d) = fun N ↦ ∏ i : Fin d, N i := by rfl
@[simp, grind =] theorem gridElemCount_apply {d : ℕ} (N : Fin d → ℕ) :
    gridElemCount N = ∏ i : Fin d, N i := by rfl
/-- Total number of grid vertices $N_{\mathrm{nodes}} = \prod_{i=0}^{d-1} (N_i + 1)$. -/
def gridNodeCount {d : ℕ} (N : Fin d → ℕ) : ℕ := ∏ i : Fin d, (N i + 1)
theorem gridNodeCount_def {d : ℕ} :
    gridNodeCount (d := d) = fun N ↦ ∏ i : Fin d, (N i + 1) := by rfl
@[simp, grind =] theorem gridNodeCount_apply {d : ℕ} (N : Fin d → ℕ) :
    gridNodeCount N = ∏ i : Fin d, (N i + 1) := by rfl
/-- The total vertex count of any regular mesh is strictly positive. -/
theorem gridNodeCount_pos {d : ℕ} (N : Fin d → ℕ) : 0 < gridNodeCount N := by
  exact Finset.prod_pos fun i _ ↦ Nat.succ_pos (N i)
/-- Number of free nodes $n_{\mathrm{per}} = \prod_{i=0}^{d-1} N_i$ under periodic BCs. -/
def periodicFreeNodeCount {d : ℕ} (N : Fin d → ℕ) : ℕ := ∏ i : Fin d, N i
theorem periodicFreeNodeCount_def {d : ℕ} :
    periodicFreeNodeCount (d := d) = fun N ↦ ∏ i : Fin d, N i := by rfl
@[simp, grind =] theorem periodicFreeNodeCount_apply {d : ℕ} (N : Fin d → ℕ) :
    periodicFreeNodeCount N = ∏ i : Fin d, N i := by rfl
/-- Number of interior free nodes $n_{\mathrm{Dir}} = \prod_{i=0}^{d-1} (N_i - 1)$ under
homogeneous Dirichlet boundary conditions on all axes. -/
def dirichletFreeNodeCount {d : ℕ} (N : Fin d → ℕ) : ℕ := ∏ i : Fin d, (N i - 1)
theorem dirichletFreeNodeCount_def {d : ℕ} :
    dirichletFreeNodeCount (d := d) = fun N ↦ ∏ i : Fin d, (N i - 1) := by rfl
@[simp, grind =] theorem dirichletFreeNodeCount_apply {d : ℕ} (N : Fin d → ℕ) :
    dirichletFreeNodeCount N = ∏ i : Fin d, (N i - 1) := by rfl
/-- When $N_i \ge 2$ on every axis, `dirichletFreeNodeCount N` is strictly positive. -/
theorem dirichletFreeNodeCount_pos {d : ℕ} {N : Fin d → ℕ} (hN : ∀ i : Fin d, 2 ≤ N i) :
    0 < dirichletFreeNodeCount N := by exact Finset.prod_pos fun i _ ↦ by have := hN i; omega
/-- Total degrees of freedom $N_{\mathrm{dof}} = c \cdot n$ for $c$ components across $n$ nodes. -/
def totalDofCount (c n : ℕ) : ℕ := c * n
theorem totalDofCount_def : totalDofCount = fun c n ↦ c * n := by rfl
@[simp, grind =] theorem totalDofCount_apply (c n : ℕ) : totalDofCount c n = c * n := by rfl

end RegularGrids

section Vectorization

/-- Discrete $c$-component real vector field on `RegularGrid d N`. -/
abbrev DiscreteField (d : ℕ) (N : Fin d → ℕ) (c : ℕ) : Type := RegularGrid d N → Fin c → ℝ
/-- Node-major vectorization equivalence grouping $c$ components contiguously at each node. -/
def nodeMajorVecEquiv (d : ℕ) (N : Fin d → ℕ) (c : ℕ) :
    DiscreteField d N c ≃ₗ[ℝ] (RegularGrid d N × Fin c → ℝ) where
  toFun r p := r p.1 p.2
  invFun v k j := v (k, j)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv v := by ext ⟨k, j⟩; rfl
@[simp, grind =] theorem nodeMajorVecEquiv_apply {d : ℕ} {N : Fin d → ℕ} {c : ℕ}
    (r : DiscreteField d N c) (p : RegularGrid d N × Fin c) :
    nodeMajorVecEquiv d N c r p = r p.1 p.2 := by rfl
@[simp, grind =] theorem nodeMajorVecEquiv_symm_apply {d : ℕ} {N : Fin d → ℕ} {c : ℕ}
    (v : RegularGrid d N × Fin c → ℝ) (k : RegularGrid d N) (j : Fin c) :
    (nodeMajorVecEquiv d N c).symm v k j = v (k, j) := by rfl
/-- Component-major vectorization equivalence grouping all grid values of each component. -/
def compMajorVecEquiv (d : ℕ) (N : Fin d → ℕ) (c : ℕ) :
    DiscreteField d N c ≃ₗ[ℝ] (Fin c × RegularGrid d N → ℝ) where
  toFun r p := r p.2 p.1
  invFun v k j := v (j, k)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv v := by ext ⟨j, k⟩; rfl
@[simp, grind =] theorem compMajorVecEquiv_apply {d : ℕ} {N : Fin d → ℕ} {c : ℕ}
    (r : DiscreteField d N c) (p : Fin c × RegularGrid d N) :
    compMajorVecEquiv d N c r p = r p.2 p.1 := by rfl
@[simp, grind =] theorem compMajorVecEquiv_symm_apply {d : ℕ} {N : Fin d → ℕ} {c : ℕ}
    (v : Fin c × RegularGrid d N → ℝ) (k : RegularGrid d N) (j : Fin c) :
    (compMajorVecEquiv d N c).symm v k j = v (j, k) := by rfl
/-- `compMajorVecEquiv` equals `nodeMajorVecEquiv` precomposed with `Equiv.prodComm`. -/
theorem compMajorVecEquiv_eq_comp_prodComm {d : ℕ} {N : Fin d → ℕ} {c : ℕ}
    (r : DiscreteField d N c) : compMajorVecEquiv d N c r =
      nodeMajorVecEquiv d N c r ∘ Equiv.prodComm (Fin c) (RegularGrid d N) := by ext ⟨j, k⟩; rfl

/-- $\ell^2$-normed discrete vector field on `RegularGrid d N` with `EuclideanSpace ℝ (Fin c)`
nodal values. -/
abbrev DiscreteEuclideanField (d : ℕ) (N : Fin d → ℕ) (c : ℕ) : Type :=
  PiLp 2 fun _ : RegularGrid d N ↦ EuclideanSpace ℝ (Fin c)
/-- Node-major linear isometry equivalence onto `EuclideanSpace ℝ (RegularGrid d N × Fin c)`. -/
noncomputable def nodeMajorEuclideanEquiv (d : ℕ) (N : Fin d → ℕ) (c : ℕ) :
    DiscreteEuclideanField d N c ≃ₗᵢ[ℝ] EuclideanSpace ℝ (RegularGrid d N × Fin c) where
  toFun r := WithLp.toLp 2 fun p ↦ (WithLp.ofLp (r p.1)) p.2
  invFun v := WithLp.toLp 2 fun k ↦ WithLp.toLp 2 fun j ↦ (WithLp.ofLp v) (k, j)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv v := by ext ⟨k, j⟩; rfl
  norm_map' r := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]; simp_rw [PiLp.norm_sq_eq_of_L2]
    exact Fintype.sum_prod_type fun p ↦ ‖(WithLp.ofLp (r p.1)) p.2‖ ^ 2
/-- Coordinate permutation linear isometry on `EuclideanSpace ℝ` via `Equiv.prodComm`. -/
noncomputable def prodCommEuclideanEquiv (d : ℕ) (N : Fin d → ℕ) (c : ℕ) :
    EuclideanSpace ℝ (RegularGrid d N × Fin c) ≃ₗᵢ[ℝ]
      EuclideanSpace ℝ (Fin c × RegularGrid d N) where
  toFun v := WithLp.toLp 2 fun p ↦ (WithLp.ofLp v) (Equiv.prodComm (Fin c) (RegularGrid d N) p)
  invFun w := WithLp.toLp 2 fun p ↦ (WithLp.ofLp w) (Equiv.prodComm (RegularGrid d N) (Fin c) p)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv v := by ext ⟨k, j⟩; rfl
  right_inv w := by ext ⟨j, k⟩; rfl
  norm_map' v := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
    exact Fintype.sum_equiv (Equiv.prodComm (Fin c) (RegularGrid d N)) _ _ fun ⟨j, k⟩ ↦ rfl
/-- Component-major linear isometry onto `EuclideanSpace ℝ (Fin c × RegularGrid d N)`. -/
noncomputable def compMajorEuclideanEquiv (d : ℕ) (N : Fin d → ℕ) (c : ℕ) :
    DiscreteEuclideanField d N c ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin c × RegularGrid d N) :=
  (nodeMajorEuclideanEquiv d N c).trans (prodCommEuclideanEquiv d N c)
@[simp, grind =] theorem nodeMajorEuclideanEquiv_apply {d : ℕ} {N : Fin d → ℕ} {c : ℕ}
    (r : DiscreteEuclideanField d N c) (p : RegularGrid d N × Fin c) :
    (WithLp.ofLp (nodeMajorEuclideanEquiv d N c r)) p = (WithLp.ofLp (r p.1)) p.2 := by rfl
@[simp, grind =] theorem compMajorEuclideanEquiv_apply {d : ℕ} {N : Fin d → ℕ} {c : ℕ}
    (r : DiscreteEuclideanField d N c) (p : Fin c × RegularGrid d N) :
    (WithLp.ofLp (compMajorEuclideanEquiv d N c r)) p = (WithLp.ofLp (r p.2)) p.1 := by rfl

end Vectorization

section HadamardAndSymmPart

/-- Pointwise (Hadamard) product $(a \odot b)_i = a_i b_i$ of two indexed families. -/
def hadamardProd {ι R : Type*} [Mul R] (a b : ι → R) : ι → R := fun i ↦ a i * b i
theorem hadamardProd_def {ι R : Type*} [Mul R] (a b : ι → R) :
    hadamardProd a b = fun i ↦ a i * b i := by rfl
@[simp, grind =] theorem hadamardProd_apply {ι R : Type*} [Mul R] (a b : ι → R) (i : ι) :
    hadamardProd a b i = a i * b i := by rfl
/-- Commutativity of the Hadamard product over a commutative magma. -/
theorem hadamardProd_comm {ι R : Type*} [CommMagma R] (a b : ι → R) :
    hadamardProd a b = hadamardProd b a := by ext i; exact mul_comm (a i) (b i)
/-- Associativity of the Hadamard product over a semigroup. -/
theorem hadamardProd_assoc {ι R : Type*} [Semigroup R] (a b c : ι → R) :
    hadamardProd (hadamardProd a b) c = hadamardProd a (hadamardProd b c) := by
  ext i; exact mul_assoc (a i) (b i) (c i)
/-- Left distributivity of the Hadamard product over addition. -/
theorem hadamardProd_add_left {ι R : Type*} [Distrib R] (a b c : ι → R) :
    hadamardProd (a + b) c = hadamardProd a c + hadamardProd b c := by
  ext i; exact right_distrib (a i) (b i) (c i)
/-- Right distributivity of the Hadamard product over addition. -/
theorem hadamardProd_add_right {ι R : Type*} [Distrib R] (a b c : ι → R) :
    hadamardProd a (b + c) = hadamardProd a b + hadamardProd a c := by
  ext i; exact left_distrib (a i) (b i) (c i)
/-- Dot-product associativity $(a \odot b) \cdot c = a \cdot (b \odot c)$. -/
theorem dotProduct_hadamardProd_assoc {ι R : Type*} [Fintype ι] [NonUnitalSemiring R]
    (a b c : ι → R) : hadamardProd a b ⬝ᵥ c = a ⬝ᵥ hadamardProd b c := by
  simp only [dotProduct, hadamardProd_apply, mul_assoc]
/-- Multiplying `Matrix.diagonal a` by a vector `b` yields `hadamardProd a b`. -/
theorem diagonal_mulVec_eq_hadamardProd {ι R : Type*} [Fintype ι] [DecidableEq ι]
    [NonUnitalNonAssocSemiring R] (a b : ι → R) : Matrix.diagonal a *ᵥ b = hadamardProd a b := by
  ext i; exact Matrix.mulVec_diagonal a b i

/-- Symmetric part $\mathrm{sym}(A) = \frac{1}{2}(A + A^\top)$ of a real square matrix. -/
noncomputable def symmPart {ι : Type*} (A : Matrix ι ι ℝ) : Matrix ι ι ℝ := (2 : ℝ)⁻¹ • (A + Aᵀ)
theorem symmPart_def {ι : Type*} (A : Matrix ι ι ℝ) : symmPart A = (2 : ℝ)⁻¹ • (A + Aᵀ) := by rfl
@[simp, grind =] theorem symmPart_apply {ι : Type*} (A : Matrix ι ι ℝ) (i j : ι) :
    symmPart A i j = (2 : ℝ)⁻¹ * (A i j + A j i) := by rfl
/-- The symmetric part `symmPart A` of every real matrix is symmetric. -/
theorem isSymm_symmPart {ι : Type*} (A : Matrix ι ι ℝ) : (symmPart A).IsSymm := by
  ext i j; simp only [Matrix.transpose_apply, symmPart_apply]; ring
/-- If $A$ is symmetric, then `symmPart A = A`. -/
theorem symmPart_eq_self_of_isSymm {ι : Type*} {A : Matrix ι ι ℝ} (hA : A.IsSymm) :
    symmPart A = A := by
  ext i j
  have hij : A j i = A i j := by simpa [Matrix.transpose_apply] using congrFun (congrFun hA i) j
  simp only [symmPart_apply, hij]; ring
/-- Idempotence of `symmPart`: $\mathrm{sym}(\mathrm{sym}(A)) = \mathrm{sym}(A)$. -/
@[simp] theorem symmPart_idem {ι : Type*} (A : Matrix ι ι ℝ) :
    symmPart (symmPart A) = symmPart A := symmPart_eq_self_of_isSymm (isSymm_symmPart A)
/-- Quadratic-form invariance $v \cdot (\mathrm{sym}(A) v) = v \cdot (A v)$ for all $v$. -/
theorem dotProduct_symmPart_mulVec {ι : Type*} [Fintype ι] (A : Matrix ι ι ℝ) (v : ι → ℝ) :
    v ⬝ᵥ (symmPart A *ᵥ v) = v ⬝ᵥ (A *ᵥ v) := by
  rw [symmPart_def, Matrix.smul_mulVec, Matrix.add_mulVec, dotProduct_smul, dotProduct_add,
    Matrix.dotProduct_transpose_mulVec, smul_eq_mul]; ring

end HadamardAndSymmPart

/-! ### Section 1.6 & 2.2: Parametric Linear PDEs and Green's Integral Operators -/

section ParametricPDE

variable {P U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]

/-- Operator equation $\mathsf{L}_\mu u = f_\mu$ in `StrongDual ℝ U` for a linear parametric PDE. -/
def IsParametricPDESolution (L : P → U →L[ℝ] StrongDual ℝ U) (f : P → StrongDual ℝ U)
    (μ : P) (u : U) : Prop := L μ u = f μ
theorem isParametricPDESolution_def (L : P → U →L[ℝ] StrongDual ℝ U) (f : P → StrongDual ℝ U)
    (μ : P) (u : U) : IsParametricPDESolution L f μ u = (L μ u = f μ) := by rfl
@[simp, grind =] theorem isParametricPDESolution_iff (L : P → U →L[ℝ] StrongDual ℝ U)
    (f : P → StrongDual ℝ U) (μ : P) (u : U) :
    IsParametricPDESolution L f μ u ↔ L μ u = f μ := by rfl
/-- Parametric solution operator $\mathsf{G}(\mu) = \mathsf{L}_\mu^{-1} f_\mu$ for invertible
continuous linear PDE operators `L : P → U ≃L[ℝ] StrongDual ℝ U`. -/
noncomputable def parametricSolutionOp (L : P → U ≃L[ℝ] StrongDual ℝ U)
    (f : P → StrongDual ℝ U) (μ : P) : U := (L μ).symm (f μ)
theorem parametricSolutionOp_def (L : P → U ≃L[ℝ] StrongDual ℝ U) (f : P → StrongDual ℝ U)
    (μ : P) : parametricSolutionOp L f μ = (L μ).symm (f μ) := by rfl
@[simp, grind =] theorem parametricSolutionOp_apply (L : P → U ≃L[ℝ] StrongDual ℝ U)
    (f : P → StrongDual ℝ U) (μ : P) : parametricSolutionOp L f μ = (L μ).symm (f μ) := by rfl
/-- `L μ u = f μ` holds if and only if `u = parametricSolutionOp L f μ`. -/
theorem apply_eq_iff_eq_parametricSolutionOp (L : P → U ≃L[ℝ] StrongDual ℝ U)
    (f : P → StrongDual ℝ U) (μ : P) (u : U) :
    L μ u = f μ ↔ u = parametricSolutionOp L f μ := by
  exact ⟨fun h ↦ by rw [parametricSolutionOp_apply, ← h, ContinuousLinearEquiv.symm_apply_apply],
    fun h ↦ by rw [h, parametricSolutionOp_apply, ContinuousLinearEquiv.apply_symm_apply]⟩
/-- Existence and uniqueness of $u \in U$ solving `L μ u = f μ`. -/
theorem existsUnique_parametricPDESolution (L : P → U ≃L[ℝ] StrongDual ℝ U)
    (f : P → StrongDual ℝ U) (μ : P) : ∃! u : U, L μ u = f μ :=
  ⟨parametricSolutionOp L f μ, (apply_eq_iff_eq_parametricSolutionOp L f μ _).mpr rfl,
    fun _ hu ↦ (apply_eq_iff_eq_parametricSolutionOp L f μ _).mp hu⟩
/-- Additivity of `parametricSolutionOp` in the right-hand side `f`. -/
theorem parametricSolutionOp_add (L : P → U ≃L[ℝ] StrongDual ℝ U)
    (f₁ f₂ : P → StrongDual ℝ U) (μ : P) :
    parametricSolutionOp L (f₁ + f₂) μ =
      parametricSolutionOp L f₁ μ + parametricSolutionOp L f₂ μ := by
  exact map_add (L μ).symm (f₁ μ) (f₂ μ)
/-- Scalar homogeneity of `parametricSolutionOp` in the right-hand side `f`. -/
theorem parametricSolutionOp_smul (L : P → U ≃L[ℝ] StrongDual ℝ U)
    (α : ℝ) (f : P → StrongDual ℝ U) (μ : P) :
    parametricSolutionOp L (α • f) μ = α • parametricSolutionOp L f μ := by
  exact map_smul (L μ).symm α (f μ)

end ParametricPDE

section GreensOperators

variable {X : Type*} [MeasurableSpace X] {c : ℕ} (ν : MeasureTheory.Measure X) (Ω : Set X)

/-- Continuous matrix-valued Green's integral operator
$(\mathcal{G}_G f)(x)_i = \int_\Omega (G(x, y) f(y))_i \,\mathrm{d}\nu(y)$. -/
noncomputable def greensIntegralOp (G : X → X → Matrix (Fin c) (Fin c) ℝ)
    (f : X → Fin c → ℝ) (x : X) : Fin c → ℝ := fun i ↦ ∫ y in Ω, (G x y *ᵥ f y) i ∂ν
theorem greensIntegralOp_def (G : X → X → Matrix (Fin c) (Fin c) ℝ) (f : X → Fin c → ℝ) (x : X) :
    greensIntegralOp ν Ω G f x = fun i ↦ ∫ y in Ω, (G x y *ᵥ f y) i ∂ν := by rfl
@[simp, grind =] theorem greensIntegralOp_apply (G : X → X → Matrix (Fin c) (Fin c) ℝ)
    (f : X → Fin c → ℝ) (x : X) (i : Fin c) :
    greensIntegralOp ν Ω G f x i = ∫ y in Ω, (G x y *ᵥ f y) i ∂ν := by rfl
/-- Real scalar homogeneity of `greensIntegralOp` in the forcing field `f`. -/
theorem greensIntegralOp_smul (G : X → X → Matrix (Fin c) (Fin c) ℝ) (α : ℝ) (f : X → Fin c → ℝ) :
    greensIntegralOp ν Ω G (α • f) = α • greensIntegralOp ν Ω G f := by
  ext x i; simp only [greensIntegralOp_apply, Pi.smul_apply, Matrix.mulVec_smul, smul_eq_mul,
    MeasureTheory.integral_const_mul]
/-- Pointwise additivity of `greensIntegralOp` at $x$ under `IntegrableOn` hypotheses. -/
theorem greensIntegralOp_add_apply (G : X → X → Matrix (Fin c) (Fin c) ℝ)
    {f₁ f₂ : X → Fin c → ℝ} {x : X}
    (hf₁ : ∀ i : Fin c, MeasureTheory.IntegrableOn (fun y ↦ (G x y *ᵥ f₁ y) i) Ω ν)
    (hf₂ : ∀ i : Fin c, MeasureTheory.IntegrableOn (fun y ↦ (G x y *ᵥ f₂ y) i) Ω ν) :
    greensIntegralOp ν Ω G (f₁ + f₂) x =
      greensIntegralOp ν Ω G f₁ x + greensIntegralOp ν Ω G f₂ x := by
  ext i; simp only [greensIntegralOp_apply, Pi.add_apply, Matrix.mulVec_add]
  exact MeasureTheory.integral_add (hf₁ i) (hf₂ i)
/-- Global additivity of `greensIntegralOp` in `f` under `IntegrableOn` for every $x \in X$. -/
theorem greensIntegralOp_add (G : X → X → Matrix (Fin c) (Fin c) ℝ) {f₁ f₂ : X → Fin c → ℝ}
    (hf₁ : ∀ (x : X) (i : Fin c), MeasureTheory.IntegrableOn (fun y ↦ (G x y *ᵥ f₁ y) i) Ω ν)
    (hf₂ : ∀ (x : X) (i : Fin c), MeasureTheory.IntegrableOn (fun y ↦ (G x y *ᵥ f₂ y) i) Ω ν) :
    greensIntegralOp ν Ω G (f₁ + f₂) =
      greensIntegralOp ν Ω G f₁ + greensIntegralOp ν Ω G f₂ := by
  ext x i; exact congrFun (greensIntegralOp_add_apply ν Ω G (hf₁ x) (hf₂ x)) i

end GreensOperators

section GreensConv

variable {X : Type*} [MeasurableSpace X] [Sub X] {c : ℕ} (ν : MeasureTheory.Measure X) (Ω : Set X)

/-- Translation-invariant Green's convolution operator
$(\overline{G} \ast f)(x)_i = \int_\Omega (\overline{G}(x - y) f(y))_i \,\mathrm{d}\nu(y)$. -/
noncomputable def greensConvOp (Gbar : X → Matrix (Fin c) (Fin c) ℝ)
    (f : X → Fin c → ℝ) (x : X) : Fin c → ℝ := fun i ↦ ∫ y in Ω, (Gbar (x - y) *ᵥ f y) i ∂ν
theorem greensConvOp_def (Gbar : X → Matrix (Fin c) (Fin c) ℝ)
    (f : X → Fin c → ℝ) (x : X) :
    greensConvOp ν Ω Gbar f x = fun i ↦ ∫ y in Ω, (Gbar (x - y) *ᵥ f y) i ∂ν := by rfl
@[simp, grind =] theorem greensConvOp_apply (Gbar : X → Matrix (Fin c) (Fin c) ℝ)
    (f : X → Fin c → ℝ) (x : X) (i : Fin c) :
    greensConvOp ν Ω Gbar f x i = ∫ y in Ω, (Gbar (x - y) *ᵥ f y) i ∂ν := by rfl
/-- When $G(x, y) = \overline{G}(x - y)$ for all $x, y$, `greensIntegralOp` equals
`greensConvOp`. -/
theorem greensIntegralOp_eq_greensConvOp_of_sub
    {G : X → X → Matrix (Fin c) (Fin c) ℝ} {Gbar : X → Matrix (Fin c) (Fin c) ℝ}
    (hG : ∀ x y : X, G x y = Gbar (x - y)) (f : X → Fin c → ℝ) :
    greensIntegralOp ν Ω G f = greensConvOp ν Ω Gbar f := by
  ext x i; simp only [greensIntegralOp_apply, greensConvOp_apply, hG]

end GreensConv

section DiscreteGreens

/-- **Discrete Fundamental-Solution Inversion Identity**: if every column $z \mapsto G(z, y)$
satisfies $L G(\bullet, y) = \delta_y$, then $u(x) = \sum_y G(x, y) f(y)$ solves $L u = f$. -/
theorem mulVec_sum_greens_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (L : Matrix ι ι ℝ) (G : ι → ι → ℝ)
    (hG : ∀ y : ι, L *ᵥ (fun z ↦ G z y) = Pi.single y 1) (f : ι → ℝ) :
    L *ᵥ (fun x ↦ ∑ y : ι, G x y * f y) = f := by
  have hdecomp : (fun x ↦ ∑ y : ι, G x y * f y) = ∑ y : ι, f y • (fun z ↦ G z y) := by
    ext x; simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_comm]
  rw [hdecomp, Matrix.mulVec_sum]; ext x
  simp only [Finset.sum_apply, Matrix.mulVec_smul, hG, Pi.smul_apply, Pi.single_apply,
    smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

end DiscreteGreens

/-! ### Section 2.2.1: Continuous Neural Operator Layers and Multi-Layer Architecture -/

section LiftAndProj

/-- Pointwise neural-operator lifting $(\mathsf{V}_{\mathrm{lift}} a)(x) =
v_{\mathrm{lift}}(a(x))$. -/
def neuralOpLift {X α : Type*} {c₀ : ℕ} (vLift : α → Fin c₀ → ℝ) (a : X → α) (x : X) :
    Fin c₀ → ℝ := vLift (a x)
theorem neuralOpLift_def {X α : Type*} {c₀ : ℕ} (vLift : α → Fin c₀ → ℝ) (a : X → α) (x : X) :
    neuralOpLift vLift a x = vLift (a x) := by rfl
@[simp, grind =] theorem neuralOpLift_apply {X α : Type*} {c₀ : ℕ}
    (vLift : α → Fin c₀ → ℝ) (a : X → α) (x : X) : neuralOpLift vLift a x = vLift (a x) := by rfl
/-- Pointwise neural-operator projection $(\mathsf{V}_{\mathrm{proj}} w)(x) =
v_{\mathrm{proj}}(w(x))$. -/
def neuralOpProj {X : Type*} {c_L c : ℕ}
    (vProj : (Fin c_L → ℝ) → (Fin c → ℝ)) (w : X → Fin c_L → ℝ) (x : X) : Fin c → ℝ := vProj (w x)
theorem neuralOpProj_def {X : Type*} {c_L c : ℕ}
    (vProj : (Fin c_L → ℝ) → (Fin c → ℝ)) (w : X → Fin c_L → ℝ) (x : X) :
    neuralOpProj vProj w x = vProj (w x) := by rfl
@[simp, grind =] theorem neuralOpProj_apply {X : Type*} {c_L c : ℕ}
    (vProj : (Fin c_L → ℝ) → (Fin c → ℝ)) (w : X → Fin c_L → ℝ) (x : X) :
    neuralOpProj vProj w x = vProj (w x) := by rfl

end LiftAndProj

section ContinuousNeuralOperators

variable {X : Type*} [MeasurableSpace X] (ν : MeasureTheory.Measure X) (Ω : Set X)

/-- Continuous Neural Operator integral layer $w^{\{l\}}_i(x) = \sigma\bigl((W w(x))_i +
\int_\Omega (K(x, y) w(y))_i \,\mathrm{d}\nu(y)\bigr)$. -/
noncomputable def neuralOpLayer {c_in c_out : ℕ} (σ : ℝ → ℝ) (W : Matrix (Fin c_out) (Fin c_in) ℝ)
    (K : X → X → Matrix (Fin c_out) (Fin c_in) ℝ) (w : X → Fin c_in → ℝ) (x : X) : Fin c_out → ℝ :=
  fun i ↦ σ ((W *ᵥ w x) i + ∫ y in Ω, (K x y *ᵥ w y) i ∂ν)
theorem neuralOpLayer_def {c_in c_out : ℕ} (σ : ℝ → ℝ) (W : Matrix (Fin c_out) (Fin c_in) ℝ)
    (K : X → X → Matrix (Fin c_out) (Fin c_in) ℝ) (w : X → Fin c_in → ℝ) (x : X) :
    neuralOpLayer ν Ω σ W K w x =
      fun i ↦ σ ((W *ᵥ w x) i + ∫ y in Ω, (K x y *ᵥ w y) i ∂ν) := by rfl
@[simp, grind =] theorem neuralOpLayer_apply {c_in c_out : ℕ} (σ : ℝ → ℝ)
    (W : Matrix (Fin c_out) (Fin c_in) ℝ) (K : X → X → Matrix (Fin c_out) (Fin c_in) ℝ)
    (w : X → Fin c_in → ℝ) (x : X) (i : Fin c_out) :
    neuralOpLayer ν Ω σ W K w x i = σ ((W *ᵥ w x) i + ∫ y in Ω, (K x y *ᵥ w y) i ∂ν) := by rfl
/-- With $c_{\mathrm{in}} = c_{\mathrm{out}} = c$, $W = 0$, and $\sigma = \mathrm{id}$,
`neuralOpLayer` coincides with `greensIntegralOp`. -/
theorem neuralOpLayer_zero_bypass_id_eq_greensIntegralOp {c : ℕ}
    (K : X → X → Matrix (Fin c) (Fin c) ℝ) (w : X → Fin c → ℝ) :
    neuralOpLayer ν Ω id (0 : Matrix (Fin c) (Fin c) ℝ) K w = greensIntegralOp ν Ω K w := by
  ext x i; simp
/-- With $\sigma = \mathrm{id}$, `neuralOpLayer` is homogeneous under real scalar multiplication. -/
theorem neuralOpLayer_id_smul {c_in c_out : ℕ} (W : Matrix (Fin c_out) (Fin c_in) ℝ)
    (K : X → X → Matrix (Fin c_out) (Fin c_in) ℝ) (α : ℝ) (w : X → Fin c_in → ℝ) :
    neuralOpLayer ν Ω id W K (α • w) = α • neuralOpLayer ν Ω id W K w := by
  ext x i; simp only [neuralOpLayer_apply, id_eq, Pi.smul_apply, Matrix.mulVec_smul, smul_eq_mul,
    MeasureTheory.integral_const_mul, mul_add]
/-- With $\sigma = \mathrm{id}$, `neuralOpLayer` is additive at $x$ under `IntegrableOn`. -/
theorem neuralOpLayer_id_add_apply {c_in c_out : ℕ} (W : Matrix (Fin c_out) (Fin c_in) ℝ)
    (K : X → X → Matrix (Fin c_out) (Fin c_in) ℝ) {w₁ w₂ : X → Fin c_in → ℝ} {x : X}
    (hw₁ : ∀ i : Fin c_out, MeasureTheory.IntegrableOn (fun y ↦ (K x y *ᵥ w₁ y) i) Ω ν)
    (hw₂ : ∀ i : Fin c_out, MeasureTheory.IntegrableOn (fun y ↦ (K x y *ᵥ w₂ y) i) Ω ν) :
    neuralOpLayer ν Ω id W K (w₁ + w₂) x =
      neuralOpLayer ν Ω id W K w₁ x + neuralOpLayer ν Ω id W K w₂ x := by
  ext i; simp only [neuralOpLayer_apply, id_eq, Pi.add_apply, Matrix.mulVec_add,
    MeasureTheory.integral_add (hw₁ i) (hw₂ i)]; ring
/-- Global additivity of `neuralOpLayer` with $\sigma = \mathrm{id}$ under `IntegrableOn`. -/
theorem neuralOpLayer_id_add {c_in c_out : ℕ} (W : Matrix (Fin c_out) (Fin c_in) ℝ)
    (K : X → X → Matrix (Fin c_out) (Fin c_in) ℝ) {w₁ w₂ : X → Fin c_in → ℝ}
    (hw₁ : ∀ (x : X) (i : Fin c_out),
      MeasureTheory.IntegrableOn (fun y ↦ (K x y *ᵥ w₁ y) i) Ω ν)
    (hw₂ : ∀ (x : X) (i : Fin c_out),
      MeasureTheory.IntegrableOn (fun y ↦ (K x y *ᵥ w₂ y) i) Ω ν) :
    neuralOpLayer ν Ω id W K (w₁ + w₂) =
      neuralOpLayer ν Ω id W K w₁ + neuralOpLayer ν Ω id W K w₂ := by
  ext x i; exact congrFun (neuralOpLayer_id_add_apply ν Ω W K (hw₁ x) (hw₂ x)) i

/-- Composition of $L$ sequential continuous neural-operator layers with channel profile `ch`. -/
noncomputable def neuralOpMultiLayer :
    (L : ℕ) → (ch : Fin (L + 1) → ℕ) → (Fin L → ℝ → ℝ) →
    (∀ l : Fin L, Matrix (Fin (ch l.succ)) (Fin (ch l.castSucc)) ℝ) →
    (∀ l : Fin L, X → X → Matrix (Fin (ch l.succ)) (Fin (ch l.castSucc)) ℝ) →
    (X → Fin (ch 0) → ℝ) → (X → Fin (ch (Fin.last L)) → ℝ)
  | 0, _, _, _, _, w₀ => w₀
  | L + 1, ch, σ, W, K, w₀ =>
      neuralOpLayer ν Ω (σ (Fin.last L)) (W (Fin.last L)) (K (Fin.last L))
        (neuralOpMultiLayer L (fun i ↦ ch i.castSucc)
          (fun l ↦ σ l.castSucc) (fun l ↦ W l.castSucc) (fun l ↦ K l.castSucc) w₀)
@[simp] theorem neuralOpMultiLayer_zero (ch : Fin 1 → ℕ) (σ : Fin 0 → ℝ → ℝ)
    (W : ∀ l : Fin 0, Matrix (Fin (ch l.succ)) (Fin (ch l.castSucc)) ℝ)
    (K : ∀ l : Fin 0, X → X → Matrix (Fin (ch l.succ)) (Fin (ch l.castSucc)) ℝ)
    (w₀ : X → Fin (ch 0) → ℝ) : neuralOpMultiLayer ν Ω 0 ch σ W K w₀ = w₀ := by rfl
@[simp] theorem neuralOpMultiLayer_succ (L : ℕ) (ch : Fin (L + 2) → ℕ) (σ : Fin (L + 1) → ℝ → ℝ)
    (W : ∀ l : Fin (L + 1), Matrix (Fin (ch l.succ)) (Fin (ch l.castSucc)) ℝ)
    (K : ∀ l : Fin (L + 1), X → X → Matrix (Fin (ch l.succ)) (Fin (ch l.castSucc)) ℝ)
    (w₀ : X → Fin (ch 0) → ℝ) :
    neuralOpMultiLayer ν Ω (L + 1) ch σ W K w₀ =
      neuralOpLayer ν Ω (σ (Fin.last L)) (W (Fin.last L)) (K (Fin.last L))
        (neuralOpMultiLayer ν Ω L (fun i ↦ ch i.castSucc)
          (fun l ↦ σ l.castSucc) (fun l ↦ W l.castSucc) (fun l ↦ K l.castSucc) w₀) := by rfl
/-- Single-layer ($L = 1$) specialization of `neuralOpMultiLayer`. -/
theorem neuralOpMultiLayer_one (ch : Fin 2 → ℕ) (σ : Fin 1 → ℝ → ℝ)
    (W : ∀ l : Fin 1, Matrix (Fin (ch l.succ)) (Fin (ch l.castSucc)) ℝ)
    (K : ∀ l : Fin 1, X → X → Matrix (Fin (ch l.succ)) (Fin (ch l.castSucc)) ℝ)
    (w₀ : X → Fin (ch 0) → ℝ) :
    neuralOpMultiLayer ν Ω 1 ch σ W K w₀ = neuralOpLayer ν Ω (σ 0) (W 0) (K 0) w₀ := by rfl

/-- Full $L$-layer continuous Neural Operator architecture `neuralOpProj ∘ neuralOpMultiLayer ∘
neuralOpLift`. -/
noncomputable def neuralOpArchitecture {α : Type*} (L : ℕ) (ch : Fin (L + 1) → ℕ) {c : ℕ}
    (vLift : α → Fin (ch 0) → ℝ) (σ : Fin L → ℝ → ℝ)
    (W : ∀ l : Fin L, Matrix (Fin (ch l.succ)) (Fin (ch l.castSucc)) ℝ)
    (K : ∀ l : Fin L, X → X → Matrix (Fin (ch l.succ)) (Fin (ch l.castSucc)) ℝ)
    (vProj : (Fin (ch (Fin.last L)) → ℝ) → (Fin c → ℝ)) (a : X → α) : X → Fin c → ℝ :=
  neuralOpProj vProj (neuralOpMultiLayer ν Ω L ch σ W K (neuralOpLift vLift a))
theorem neuralOpArchitecture_def {α : Type*} (L : ℕ) (ch : Fin (L + 1) → ℕ) {c : ℕ}
    (vLift : α → Fin (ch 0) → ℝ) (σ : Fin L → ℝ → ℝ)
    (W : ∀ l : Fin L, Matrix (Fin (ch l.succ)) (Fin (ch l.castSucc)) ℝ)
    (K : ∀ l : Fin L, X → X → Matrix (Fin (ch l.succ)) (Fin (ch l.castSucc)) ℝ)
    (vProj : (Fin (ch (Fin.last L)) → ℝ) → (Fin c → ℝ)) (a : X → α) :
    neuralOpArchitecture ν Ω L ch vLift σ W K vProj a =
      neuralOpProj vProj (neuralOpMultiLayer ν Ω L ch σ W K (neuralOpLift vLift a)) := by rfl
@[simp, grind =] theorem neuralOpArchitecture_apply {α : Type*} (L : ℕ) (ch : Fin (L + 1) → ℕ)
    {c : ℕ} (vLift : α → Fin (ch 0) → ℝ) (σ : Fin L → ℝ → ℝ)
    (W : ∀ l : Fin L, Matrix (Fin (ch l.succ)) (Fin (ch l.castSucc)) ℝ)
    (K : ∀ l : Fin L, X → X → Matrix (Fin (ch l.succ)) (Fin (ch l.castSucc)) ℝ)
    (vProj : (Fin (ch (Fin.last L)) → ℝ) → (Fin c → ℝ)) (a : X → α) (x : X) :
    neuralOpArchitecture ν Ω L ch vLift σ W K vProj a x =
      vProj (neuralOpMultiLayer ν Ω L ch σ W K (neuralOpLift vLift a) x) := by rfl

end ContinuousNeuralOperators

section ContinuousFNO

variable {X : Type*} [MeasurableSpace X] [Sub X] (ν : MeasureTheory.Measure X) (Ω : Set X)

/-- Continuous translation-invariant Fourier Neural Operator layer with kernel $\overline{K}$. -/
noncomputable def fnoContinuousLayer {c_in c_out : ℕ} (σ : ℝ → ℝ)
    (W : Matrix (Fin c_out) (Fin c_in) ℝ) (Kbar : X → Matrix (Fin c_out) (Fin c_in) ℝ)
    (w : X → Fin c_in → ℝ) (x : X) : Fin c_out → ℝ :=
  fun i ↦ σ ((W *ᵥ w x) i + ∫ y in Ω, (Kbar (x - y) *ᵥ w y) i ∂ν)
theorem fnoContinuousLayer_def {c_in c_out : ℕ} (σ : ℝ → ℝ)
    (W : Matrix (Fin c_out) (Fin c_in) ℝ) (Kbar : X → Matrix (Fin c_out) (Fin c_in) ℝ)
    (w : X → Fin c_in → ℝ) (x : X) :
    fnoContinuousLayer ν Ω σ W Kbar w x =
      fun i ↦ σ ((W *ᵥ w x) i + ∫ y in Ω, (Kbar (x - y) *ᵥ w y) i ∂ν) := by rfl
@[simp, grind =] theorem fnoContinuousLayer_apply {c_in c_out : ℕ} (σ : ℝ → ℝ)
    (W : Matrix (Fin c_out) (Fin c_in) ℝ) (Kbar : X → Matrix (Fin c_out) (Fin c_in) ℝ)
    (w : X → Fin c_in → ℝ) (x : X) (i : Fin c_out) :
    fnoContinuousLayer ν Ω σ W Kbar w x i =
      σ ((W *ᵥ w x) i + ∫ y in Ω, (Kbar (x - y) *ᵥ w y) i ∂ν) := by rfl
/-- When $K(x, y) = \overline{K}(x - y)$, the integral term reduces to convolution. -/
theorem fno_integral_eq_conv_of_sub {c_in c_out : ℕ}
    {K : X → X → Matrix (Fin c_out) (Fin c_in) ℝ} {Kbar : X → Matrix (Fin c_out) (Fin c_in) ℝ}
    (hK : ∀ x y : X, K x y = Kbar (x - y)) (w : X → Fin c_in → ℝ) (x : X) :
    (fun i ↦ ∫ y in Ω, (K x y *ᵥ w y) i ∂ν) =
      fun i ↦ ∫ y in Ω, (Kbar (x - y) *ᵥ w y) i ∂ν := by ext i; simp only [hK]
/-- When $K(x, y) = \overline{K}(x - y)$, `neuralOpLayer` coincides with `fnoContinuousLayer`. -/
theorem neuralOpLayer_eq_fnoContinuousLayer_of_sub {c_in c_out : ℕ} (σ : ℝ → ℝ)
    (W : Matrix (Fin c_out) (Fin c_in) ℝ)
    {K : X → X → Matrix (Fin c_out) (Fin c_in) ℝ} {Kbar : X → Matrix (Fin c_out) (Fin c_in) ℝ}
    (hK : ∀ x y : X, K x y = Kbar (x - y)) (w : X → Fin c_in → ℝ) :
    neuralOpLayer ν Ω σ W K w = fnoContinuousLayer ν Ω σ W Kbar w := by
  ext x i; simp only [neuralOpLayer_apply, fnoContinuousLayer_apply, hK]

end ContinuousFNO

/-! ### Section 2.2.2: Discrete 2D Fourier Neural Operator Layers -/

section DiscreteFNO2D

/-- Multi-channel 2D periodic circular convolution
$(\overline{K} \ast v)_i = \sum_{j=0}^{c_{\mathrm{in}}-1} (\overline{K}_{ij} \ast v_j)$. -/
def multiChannelCircConv2D {R : Type*} [AddCommMonoid R] [Mul R] {nr nc c_in c_out : ℕ}
    (Kbar : Fin c_out → Fin c_in → Fin nr × Fin nc → R)
    (v : Fin c_in → Fin nr × Fin nc → R) : Fin c_out → Fin nr × Fin nc → R :=
  fun i ↦ ∑ j : Fin c_in, Matrix.circConv2D (Kbar i j) (v j)
theorem multiChannelCircConv2D_def {R : Type*} [AddCommMonoid R] [Mul R] {nr nc c_in c_out : ℕ}
    (Kbar : Fin c_out → Fin c_in → Fin nr × Fin nc → R) (v : Fin c_in → Fin nr × Fin nc → R) :
    multiChannelCircConv2D Kbar v = fun i ↦ ∑ j : Fin c_in, Matrix.circConv2D (Kbar i j) (v j) := by
  rfl
@[simp, grind =] theorem multiChannelCircConv2D_apply {R : Type*} [AddCommMonoid R] [Mul R]
    {nr nc c_in c_out : ℕ} (Kbar : Fin c_out → Fin c_in → Fin nr × Fin nc → R)
    (v : Fin c_in → Fin nr × Fin nc → R) (i : Fin c_out) :
    multiChannelCircConv2D Kbar v i = ∑ j : Fin c_in, Matrix.circConv2D (Kbar i j) (v j) := by rfl

/-- Multi-channel 2D spectral convolution operator via `Matrix.unitaryDFT2D nr nc`. -/
noncomputable def fnoSpectralConv2D (nr nc : ℕ) {c_in c_out : ℕ}
    (Khat : Fin c_out → Fin c_in → Fin nr × Fin nc → ℂ)
    (v : Fin c_in → Fin nr × Fin nc → ℂ) : Fin c_out → Fin nr × Fin nc → ℂ :=
  fun i ↦ (Matrix.unitaryDFT2D nr nc)ᴴ *ᵥ
    ∑ j : Fin c_in, hadamardProd (Khat i j) (Matrix.unitaryDFT2D nr nc *ᵥ v j)
theorem fnoSpectralConv2D_def (nr nc : ℕ) {c_in c_out : ℕ}
    (Khat : Fin c_out → Fin c_in → Fin nr × Fin nc → ℂ) (v : Fin c_in → Fin nr × Fin nc → ℂ) :
    fnoSpectralConv2D nr nc Khat v = fun i ↦ (Matrix.unitaryDFT2D nr nc)ᴴ *ᵥ
      ∑ j : Fin c_in, hadamardProd (Khat i j) (Matrix.unitaryDFT2D nr nc *ᵥ v j) := by rfl
@[simp, grind =] theorem fnoSpectralConv2D_apply (nr nc : ℕ) {c_in c_out : ℕ}
    (Khat : Fin c_out → Fin c_in → Fin nr × Fin nc → ℂ)
    (v : Fin c_in → Fin nr × Fin nc → ℂ) (i : Fin c_out) :
    fnoSpectralConv2D nr nc Khat v i = (Matrix.unitaryDFT2D nr nc)ᴴ *ᵥ
      ∑ j : Fin c_in, hadamardProd (Khat i j) (Matrix.unitaryDFT2D nr nc *ᵥ v j) := by rfl

/-- **Multi-Channel 2D FNO Convolution Theorem**: when
$\widehat{K}_{ij}(\xi) = \sqrt{n_r n_c}\,(F_{n_r, n_c} \overline{K}_{ij})(\xi)$,
`fnoSpectralConv2D` equals `multiChannelCircConv2D`. -/
theorem fnoSpectralConv2D_eq_multiChannelCircConv2D (nr nc : ℕ) [NeZero nr] [NeZero nc]
    {c_in c_out : ℕ} (Kbar Khat : Fin c_out → Fin c_in → Fin nr × Fin nc → ℂ)
    (hKhat : ∀ i j, Khat i j =
      fun ξ ↦ Real.sqrt ((nr * nc : ℕ) : ℝ) • (Matrix.unitaryDFT2D nr nc *ᵥ Kbar i j) ξ)
    (v : Fin c_in → Fin nr × Fin nc → ℂ) :
    fnoSpectralConv2D nr nc Khat v = multiChannelCircConv2D Kbar v := by
  ext i p
  have hsum : (∑ j : Fin c_in, hadamardProd (Khat i j) (Matrix.unitaryDFT2D nr nc *ᵥ v j)) =
      Matrix.unitaryDFT2D nr nc *ᵥ ∑ j : Fin c_in, Matrix.circConv2D (Kbar i j) (v j) := by
    rw [Matrix.mulVec_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Matrix.unitaryDFT2D_mulVec_circConv2D (Kbar i j) (v j), hKhat i j]
    ext ξ; simp only [hadamardProd_apply, Complex.real_smul, mul_assoc]
  rw [fnoSpectralConv2D_apply, multiChannelCircConv2D_apply, hsum,
    Matrix.unitaryDFT2D_conjTranspose_mulVec_self]

/-- Real-kernel specialization of the Multi-Channel 2D FNO Convolution Theorem. -/
theorem fnoSpectralConv2D_ofReal_eq_multiChannelCircConv2D (nr nc : ℕ) [NeZero nr] [NeZero nc]
    {c_in c_out : ℕ} (Kbar : Fin c_out → Fin c_in → Fin nr × Fin nc → ℝ)
    (Khat : Fin c_out → Fin c_in → Fin nr × Fin nc → ℂ)
    (hKhat : ∀ i j, Khat i j = fun ξ ↦ Real.sqrt ((nr * nc : ℕ) : ℝ) •
      (Matrix.unitaryDFT2D nr nc *ᵥ fun q ↦ (Kbar i j q : ℂ)) ξ)
    (v : Fin c_in → Fin nr × Fin nc → ℝ) (i : Fin c_out) (p : Fin nr × Fin nc) :
    fnoSpectralConv2D nr nc Khat (fun j q ↦ (v j q : ℂ)) i p =
      ((multiChannelCircConv2D Kbar v i p : ℝ) : ℂ) := by
  have h := congrFun (congrFun (fnoSpectralConv2D_eq_multiChannelCircConv2D nr nc
    (fun i j q ↦ (Kbar i j q : ℂ)) Khat hKhat (fun j q ↦ (v j q : ℂ))) i) p
  rw [h]; simp [multiChannelCircConv2D_apply, Matrix.circConv2D_apply, Finset.sum_apply]

/-- Discrete 2D Fourier Neural Operator layer combining local bypass `W`, spectral kernel `Khat`,
and pointwise activation `σ : ℝ → ℝ`. -/
noncomputable def fnoLayer2D (nr nc : ℕ) {c_in c_out : ℕ} (σ : ℝ → ℝ)
    (W : Matrix (Fin c_out) (Fin c_in) ℝ) (Khat : Fin c_out → Fin c_in → Fin nr × Fin nc → ℂ)
    (v : Fin c_in → Fin nr × Fin nc → ℝ) : Fin c_out → Fin nr × Fin nc → ℝ :=
  fun i p ↦ σ ((W *ᵥ fun j ↦ v j p) i +
    (fnoSpectralConv2D nr nc Khat (fun j q ↦ (v j q : ℂ)) i p).re)
theorem fnoLayer2D_def (nr nc : ℕ) {c_in c_out : ℕ} (σ : ℝ → ℝ)
    (W : Matrix (Fin c_out) (Fin c_in) ℝ) (Khat : Fin c_out → Fin c_in → Fin nr × Fin nc → ℂ)
    (v : Fin c_in → Fin nr × Fin nc → ℝ) :
    fnoLayer2D nr nc σ W Khat v = fun i p ↦ σ ((W *ᵥ fun j ↦ v j p) i +
      (fnoSpectralConv2D nr nc Khat (fun j q ↦ (v j q : ℂ)) i p).re) := by rfl
@[simp, grind =] theorem fnoLayer2D_apply (nr nc : ℕ) {c_in c_out : ℕ} (σ : ℝ → ℝ)
    (W : Matrix (Fin c_out) (Fin c_in) ℝ) (Khat : Fin c_out → Fin c_in → Fin nr × Fin nc → ℂ)
    (v : Fin c_in → Fin nr × Fin nc → ℝ) (i : Fin c_out) (p : Fin nr × Fin nc) :
    fnoLayer2D nr nc σ W Khat v i p = σ ((W *ᵥ fun j ↦ v j p) i +
      (fnoSpectralConv2D nr nc Khat (fun j q ↦ (v j q : ℂ)) i p).re) := by rfl
/-- When `Khat` is the scaled 2D DFT of a real kernel `Kbar`, `fnoLayer2D` evaluates to
$\sigma\bigl((W v(p))_i + (\overline{K} \ast v)_i(p)\bigr)$. -/
theorem fnoLayer2D_eq_multiChannelCircConv2D (nr nc : ℕ) [NeZero nr] [NeZero nc]
    {c_in c_out : ℕ} (σ : ℝ → ℝ) (W : Matrix (Fin c_out) (Fin c_in) ℝ)
    (Kbar : Fin c_out → Fin c_in → Fin nr × Fin nc → ℝ)
    (Khat : Fin c_out → Fin c_in → Fin nr × Fin nc → ℂ)
    (hKhat : ∀ i j, Khat i j = fun ξ ↦ Real.sqrt ((nr * nc : ℕ) : ℝ) •
      (Matrix.unitaryDFT2D nr nc *ᵥ fun q ↦ (Kbar i j q : ℂ)) ξ)
    (v : Fin c_in → Fin nr × Fin nc → ℝ) (i : Fin c_out) (p : Fin nr × Fin nc) :
    fnoLayer2D nr nc σ W Khat v i p =
      σ ((W *ᵥ fun j ↦ v j p) i + multiChannelCircConv2D Kbar v i p) := by
  rw [fnoLayer2D_apply, fnoSpectralConv2D_ofReal_eq_multiChannelCircConv2D nr nc Kbar Khat hKhat,
    Complex.ofReal_re]

end DiscreteFNO2D

/-! ### Section 2.2.2: Mode Intervals, Conjugate Mode Sets, and Kernel Parameterization -/

section ModeParameterization

/-- Discrete integer interval $[a .. b] = [a, b] \cap \mathbb{Z}$ as `Finset.Icc a b`. -/
def modeInterval (a b : ℤ) : Finset ℤ := Finset.Icc a b
theorem modeInterval_def (a b : ℤ) : modeInterval a b = Finset.Icc a b := by rfl
@[simp, grind =] theorem mem_modeInterval_iff {a b x : ℤ} :
    x ∈ modeInterval a b ↔ a ≤ x ∧ x ≤ b := by exact Finset.mem_Icc
/-- When $a \le b$, $a \in [a .. b]$. -/
theorem left_mem_modeInterval {a b : ℤ} (hab : a ≤ b) : a ∈ modeInterval a b := by
  exact Finset.left_mem_Icc.mpr hab
/-- When $a \le b$, $b \in [a .. b]$. -/
theorem right_mem_modeInterval {a b : ℤ} (hab : a ≤ b) : b ∈ modeInterval a b := by
  exact Finset.right_mem_Icc.mpr hab
/-- When $a \le b$, the integer-cast cardinality of `modeInterval a b` equals $b + 1 - a$. -/
theorem natCast_card_modeInterval {a b : ℤ} (hab : a ≤ b) :
    ((modeInterval a b).card : ℤ) = b + 1 - a := by
  rw [modeInterval_def, Int.card_Icc, Int.toNat_of_nonneg (by omega)]
/-- When $a \le b$, `modeInterval a b` has cardinality `(b + 1 - a).toNat`. -/
theorem card_modeInterval {a b : ℤ} (hab : a ≤ b) :
    (modeInterval a b).card = (b + 1 - a).toNat := by
  rw [← natCast_card_modeInterval hab, Int.toNat_natCast]

/-- Last-coordinate mode flip $\mathrm{conj}(k_1, \dots, k_d, k_{d+1}) =
(k_1, \dots, k_d, -k_{d+1})$ on `Fin (d + 1) → ℤ`. -/
def paperModeConj {d : ℕ} (k : Fin (d + 1) → ℤ) : Fin (d + 1) → ℤ :=
  Function.update k (Fin.last d) (-k (Fin.last d))
theorem paperModeConj_def {d : ℕ} (k : Fin (d + 1) → ℤ) :
    paperModeConj k = Function.update k (Fin.last d) (-k (Fin.last d)) := by rfl
@[simp, grind =] theorem paperModeConj_last {d : ℕ} (k : Fin (d + 1) → ℤ) :
    paperModeConj k (Fin.last d) = -k (Fin.last d) := by
  exact Function.update_self (Fin.last d) (-k (Fin.last d)) k
@[simp] theorem paperModeConj_castSucc {d : ℕ} (k : Fin (d + 1) → ℤ) (i : Fin d) :
    paperModeConj k i.castSucc = k i.castSucc := by
  exact Function.update_of_ne (Fin.castSucc_ne_last i) (-k (Fin.last d)) k
/-- `paperModeConj` is an involution. -/
theorem paperModeConj_involutive {d : ℕ} : Function.Involutive (paperModeConj (d := d)) :=
  fun k ↦ by
    ext i; exact Fin.lastCases (motive := fun j ↦ paperModeConj (paperModeConj k) j = k j)
      (by simp) (fun j ↦ by simp) i

/-- Full frequency negation $k \mapsto -k$ on $\iota \to \mathbb{Z}$. -/
def trueModeConj {ι : Type*} (k : ι → ℤ) : ι → ℤ := -k
theorem trueModeConj_def {ι : Type*} (k : ι → ℤ) : trueModeConj k = -k := by rfl
@[simp, grind =] theorem trueModeConj_apply {ι : Type*} (k : ι → ℤ) (i : ι) :
    trueModeConj k i = -k i := by rfl
/-- `trueModeConj` is an involution. -/
theorem trueModeConj_involutive {ι : Type*} : Function.Involutive (trueModeConj (ι := ι)) := by
  exact neg_involutive

/-- Conjugate frequency mode set $\mathcal{K}_{\mathrm{c}} = \{\mathrm{conj}(k) : k \in
\mathcal{K}\} \setminus \mathcal{K}$. -/
def conjModeSet {α : Type*} [DecidableEq α] (conjOp : α → α) (K : Finset α) : Finset α :=
  K.image conjOp \ K
theorem conjModeSet_def {α : Type*} [DecidableEq α] (conjOp : α → α) (K : Finset α) :
    conjModeSet conjOp K = K.image conjOp \ K := by rfl
@[simp, grind =] theorem mem_conjModeSet_iff {α : Type*} [DecidableEq α]
    (conjOp : α → α) (K : Finset α) (k : α) :
    k ∈ conjModeSet conjOp K ↔ (∃ m ∈ K, conjOp m = k) ∧ k ∉ K := by
  rw [conjModeSet_def, Finset.mem_sdiff, Finset.mem_image]

/-- Parameterized Fourier-space kernel $\widehat{K}$ built from distinct learned modes `modes`,
weight tensor `R`, and conjugation `conjOp`. -/
noncomputable def fnoParamKernel {α : Type*} [DecidableEq α] {k_max c_in c_out : ℕ}
    (conjOp : α → α) (modes : Fin k_max ↪ α)
    (R : Fin k_max → Matrix (Fin c_out) (Fin c_in) ℂ) (k : α) :
    Matrix (Fin c_out) (Fin c_in) ℂ :=
  if h₁ : ∃ i : Fin k_max, modes i = k then R h₁.choose
  else if h₂ : ∃ i : Fin k_max, conjOp (modes i) = k then (R h₂.choose).map star
  else 0
theorem fnoParamKernel_def {α : Type*} [DecidableEq α] {k_max c_in c_out : ℕ}
    (conjOp : α → α) (modes : Fin k_max ↪ α)
    (R : Fin k_max → Matrix (Fin c_out) (Fin c_in) ℂ) (k : α) :
    fnoParamKernel conjOp modes R k =
      if h₁ : ∃ i : Fin k_max, modes i = k then R h₁.choose
      else if h₂ : ∃ i : Fin k_max, conjOp (modes i) = k then (R h₂.choose).map star
      else 0 := by rfl
/-- On each learned mode `modes i`, `fnoParamKernel` evaluates to `R i`. -/
@[simp] theorem fnoParamKernel_modes {α : Type*} [DecidableEq α] {k_max c_in c_out : ℕ}
    (conjOp : α → α) (modes : Fin k_max ↪ α)
    (R : Fin k_max → Matrix (Fin c_out) (Fin c_in) ℂ) (i : Fin k_max) :
    fnoParamKernel conjOp modes R (modes i) = R i := by
  rw [fnoParamKernel_def]; split_ifs with h₁ <;> try exact (h₁ ⟨i, rfl⟩).elim
  exact congrArg R (modes.injective h₁.choose_spec)
/-- On a conjugate mode `conjOp (modes i)` outside the learned set, `fnoParamKernel` evaluates to
`(R i).map star`. -/
theorem fnoParamKernel_conj_modes {α : Type*} [DecidableEq α] {k_max c_in c_out : ℕ}
    {conjOp : α → α} (hInj : Function.Injective conjOp) (modes : Fin k_max ↪ α)
    (R : Fin k_max → Matrix (Fin c_out) (Fin c_in) ℂ) {i : Fin k_max}
    (hnotMem : ∀ j : Fin k_max, modes j ≠ conjOp (modes i)) :
    fnoParamKernel conjOp modes R (conjOp (modes i)) = (R i).map star := by
  rw [fnoParamKernel_def]; split_ifs with h₁ h₂
  · rcases h₁ with ⟨j, hj⟩; exact (hnotMem j hj).elim
  · exact congrArg (fun j ↦ (R j).map star) (modes.injective (hInj h₂.choose_spec))
  · exact (h₂ ⟨i, rfl⟩).elim
/-- Outside $\mathcal{K} \cup \mathcal{K}_{\mathrm{c}}$, `fnoParamKernel` vanishes. -/
theorem fnoParamKernel_eq_zero_of_notMem {α : Type*} [DecidableEq α] {k_max c_in c_out : ℕ}
    (conjOp : α → α) (modes : Fin k_max ↪ α)
    (R : Fin k_max → Matrix (Fin c_out) (Fin c_in) ℂ) {k : α}
    (h₁ : ∀ i : Fin k_max, modes i ≠ k) (h₂ : ∀ i : Fin k_max, conjOp (modes i) ≠ k) :
    fnoParamKernel conjOp modes R k = 0 := by
  rw [fnoParamKernel_def]; split_ifs with ha hb
  · rcases ha with ⟨i, hi⟩; exact (h₁ i hi).elim
  · rcases hb with ⟨i, hi⟩; exact (h₂ i hi).elim
  · rfl
/-- If `conjOp` is an involution and any learned modes related by `conjOp` carry conjugate weights,
`fnoParamKernel` satisfies $\widehat{K}(\mathrm{conj}(k)) = \overline{\widehat{K}(k)}$. -/
theorem fnoParamKernel_conjSymm {α : Type*} [DecidableEq α] {k_max c_in c_out : ℕ}
    {conjOp : α → α} (hInv : Function.Involutive conjOp) (modes : Fin k_max ↪ α)
    (R : Fin k_max → Matrix (Fin c_out) (Fin c_in) ℂ)
    (hSelf : ∀ i j : Fin k_max, conjOp (modes i) = modes j → R j = (R i).map star) (k : α) :
    fnoParamKernel conjOp modes R (conjOp k) = (fnoParamKernel conjOp modes R k).map star := by
  by_cases h₁ : ∃ i : Fin k_max, modes i = k
  · rcases h₁ with ⟨i, rfl⟩; rw [fnoParamKernel_modes]
    by_cases hmem : ∃ j : Fin k_max, modes j = conjOp (modes i)
    · rcases hmem with ⟨j, hj⟩; rw [← hj, fnoParamKernel_modes, hSelf i j hj.symm]
    · exact fnoParamKernel_conj_modes hInv.injective modes R fun j hj ↦ hmem ⟨j, hj⟩
  · by_cases h₂ : ∃ i : Fin k_max, conjOp (modes i) = k
    · rcases h₂ with ⟨i, rfl⟩
      have hnot : ∀ j : Fin k_max, modes j ≠ conjOp (modes i) := fun j hj ↦ h₁ ⟨j, hj⟩
      rw [hInv (modes i), fnoParamKernel_modes,
        fnoParamKernel_conj_modes hInv.injective modes R hnot]; ext r s; simp
    · have h₁' : ∀ j : Fin k_max, modes j ≠ conjOp k := fun j hj ↦ h₂ ⟨j, by rw [hj, hInv k]⟩
      have h₂' : ∀ j : Fin k_max, conjOp (modes j) ≠ conjOp k := fun j hj ↦
        h₁ ⟨j, hInv.injective hj⟩
      rw [fnoParamKernel_eq_zero_of_notMem conjOp modes R h₁' h₂',
        fnoParamKernel_eq_zero_of_notMem conjOp modes R (fun i hi ↦ h₁ ⟨i, hi⟩)
          (fun i hi ↦ h₂ ⟨i, hi⟩)]; ext r s; simp

end ModeParameterization

/-! ### Real-Valuedness Characterization and 2D Mode-Conjugation Counterexample -/

section RealValuednessAndErratum

private lemma mulVec_ofReal_single {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) (p k : ι) :
    (A *ᵥ fun q ↦ (((Pi.single p (1 : ℝ) : ι → ℝ) q : ℝ) : ℂ)) k = A k p := by
  simp only [Matrix.mulVec, dotProduct]; rw [Finset.sum_eq_single p]
  · simp
  · intro q _ hqp; simp [Pi.single_eq_of_ne hqp]
  · intro hp; exact (hp (Finset.mem_univ p)).elim

private lemma star_unitaryDFT2D_entry (nr nc : ℕ) [NeZero nr] [NeZero nc]
    (ξ p : Fin nr × Fin nc) :
    star (Matrix.unitaryDFT2D nr nc ξ p) = Matrix.unitaryDFT2D nr nc (-ξ.1, -ξ.2) p := by
  simpa only [mulVec_ofReal_single] using
    Matrix.star_unitaryDFT2D_mulVec_real nr nc (Pi.single p (1 : ℝ) : Fin nr × Fin nc → ℝ) ξ

/-- **Sharp Real-Valuedness Characterization for 2D Fourier Multipliers**: on `Fin nr × Fin nc`
(`[NeZero nr] [NeZero nc]`), $M = F_{n_r, n_c}^{\mathrm{H}}\,\mathrm{diag}(\widehat{K})\,
F_{n_r, n_c}$ maps every real grid field to a real grid field if and only if
$\overline{\widehat{K}(\xi_1, \xi_2)} = \widehat{K}(-\xi_1, -\xi_2)$ for all $\xi$. -/
theorem unitaryDFT2D_multiplier_real_iff (nr nc : ℕ) [NeZero nr] [NeZero nc]
    (Khat : Fin nr × Fin nc → ℂ) :
    (∀ (v : Fin nr × Fin nc → ℝ) (p : Fin nr × Fin nc),
      ((((Matrix.unitaryDFT2D nr nc)ᴴ * Matrix.diagonal Khat * Matrix.unitaryDFT2D nr nc) *ᵥ
        fun q ↦ (v q : ℂ)) p).im = 0) ↔
      ∀ ξ : Fin nr × Fin nc, star (Khat ξ) = Khat (-ξ.1, -ξ.2) := by
  let M := (Matrix.unitaryDFT2D nr nc)ᴴ * Matrix.diagonal Khat * Matrix.unitaryDFT2D nr nc
  constructor
  · intro hReal
    let Mre : Matrix (Fin nr × Fin nc) (Fin nr × Fin nc) ℝ := Matrix.of fun p q ↦ (M p q).re
    have hM_eq : M = Mre.map Complex.ofReal := by
      ext p q
      have him : (M p q).im = 0 := by
        simpa only [mulVec_ofReal_single] using
          hReal (Pi.single q (1 : ℝ) : Fin nr × Fin nc → ℝ) p
      exact Complex.ext rfl him
    have hBCCB_C : Matrix.IsBCCB2D M :=
      Matrix.isBCCB2D_conjTranspose_mul_diagonal_mul_unitaryDFT2D Khat
    have hBCCB_R : Matrix.IsBCCB2D Mre := by
      rw [Matrix.isBCCB2D_iff] at hBCCB_C ⊢
      intro p₁ p₂ s; have h := hBCCB_C p₁ p₂ s
      rw [hM_eq, Matrix.map_apply, Matrix.map_apply] at h; exact Complex.ofReal_injective h
    obtain ⟨lam, hlam_eq, hlam_symm⟩ := hBCCB_R.exists_hermitian_diagonal_of_real
    have hdiag : Matrix.diagonal Khat = Matrix.diagonal lam := by
      have h1 : Matrix.unitaryDFT2D nr nc * M * (Matrix.unitaryDFT2D nr nc)ᴴ =
          Matrix.diagonal Khat := by
        simp only [M, Matrix.mul_assoc]
        rw [Matrix.unitaryDFT2D_mul_conjTranspose, Matrix.mul_one, ← Matrix.mul_assoc,
          Matrix.unitaryDFT2D_mul_conjTranspose, Matrix.one_mul]
      have h2 : Matrix.unitaryDFT2D nr nc * M * (Matrix.unitaryDFT2D nr nc)ᴴ =
          Matrix.diagonal lam := by
        rw [hM_eq, hlam_eq]; simp only [Matrix.mul_assoc]
        rw [Matrix.unitaryDFT2D_mul_conjTranspose, Matrix.mul_one, ← Matrix.mul_assoc,
          Matrix.unitaryDFT2D_mul_conjTranspose, Matrix.one_mul]
      exact h1.symm.trans h2
    intro ξ
    have hξ : Khat ξ = lam ξ := by simpa using congrFun (congrFun hdiag ξ) ξ
    have hξneg : Khat (-ξ.1, -ξ.2) = lam (-ξ.1, -ξ.2) := by
      simpa using congrFun (congrFun hdiag (-ξ.1, -ξ.2)) (-ξ.1, -ξ.2)
    rw [hξ, hξneg]; exact hlam_symm ξ
  · intro hSymm v p
    let vC : Fin nr × Fin nc → ℂ := fun q ↦ (v q : ℂ)
    let w : Fin nr × Fin nc → ℂ := Matrix.diagonal Khat *ᵥ (Matrix.unitaryDFT2D nr nc *ᵥ vC)
    have hw_symm : ∀ ξ : Fin nr × Fin nc, star (w ξ) = w (-ξ.1, -ξ.2) := fun ξ ↦ by
      simp only [w, Matrix.mulVec_diagonal, star_mul', hSymm ξ]
      rw [Matrix.star_unitaryDFT2D_mulVec_real nr nc v ξ]
    have hF : ∀ ξ : Fin nr × Fin nc,
        Matrix.unitaryDFT2D nr nc ξ p = star (Matrix.unitaryDFT2D nr nc (-ξ.1, -ξ.2) p) :=
      fun ξ ↦ by rw [← star_unitaryDFT2D_entry nr nc ξ p, star_star]
    have hmul : (M *ᵥ vC) p = ((Matrix.unitaryDFT2D nr nc)ᴴ *ᵥ w) p := by
      simp only [M, w, Matrix.mulVec_mulVec, Matrix.mul_assoc]
    rw [hmul, ← Complex.conj_eq_iff_im, ← Complex.star_def]
    have hlhs : star (((Matrix.unitaryDFT2D nr nc)ᴴ *ᵥ w) p) =
        ∑ ξ : Fin nr × Fin nc, Matrix.unitaryDFT2D nr nc ξ p * w (-ξ.1, -ξ.2) := by
      simp only [Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, star_sum, star_mul',
        star_star, hw_symm]
    have hrhs : ((Matrix.unitaryDFT2D nr nc)ᴴ *ᵥ w) p =
        ∑ ξ : Fin nr × Fin nc, star (Matrix.unitaryDFT2D nr nc ξ p) * w ξ := by
      simp only [Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply]
    rw [hlhs, hrhs]
    refine Fintype.sum_equiv (Equiv.neg (Fin nr × Fin nc)) _ _ fun ⟨ξ1, ξ2⟩ ↦ ?_
    simp only [Equiv.neg_apply, Prod.neg_mk, hF (ξ1, ξ2)]

/-- Spectral kernel on `Fin 3 × Fin 3` ($n = 9$, $M = 1$, $c = 1$) assigning weight $1$ to mode
$(1, 1)$ and weight $1$ to its last-coordinate conjugate $(1, -1) = (1, 2)$. -/
def erratumModeKernel (ξ : Fin 3 × Fin 3) : ℂ := if ξ = (1, 1) ∨ ξ = (1, 2) then 1 else 0
theorem erratumModeKernel_def :
    erratumModeKernel = fun ξ ↦ if ξ = (1, 1) ∨ ξ = (1, 2) then 1 else 0 := by rfl
@[simp, grind =] theorem erratumModeKernel_apply (ξ : Fin 3 × Fin 3) :
    erratumModeKernel ξ = if ξ = (1, 1) ∨ ξ = (1, 2) then 1 else 0 := by rfl

/-- `erratumModeKernel` arises from `fnoParamKernel` with last-coordinate conjugation applied to
the single learned half-space mode $(1, 1)$ with weight $1$. -/
theorem erratumModeKernel_eq_fnoParamKernel (ξ : Fin 3 × Fin 3) :
    erratumModeKernel ξ =
      fnoParamKernel (fun p : Fin 3 × Fin 3 ↦ (p.1, -p.2))
        ⟨fun _ : Fin 1 ↦ ((1 : Fin 3), (1 : Fin 3)), fun _ _ _ ↦ Subsingleton.elim _ _⟩
        (fun _ ↦ (1 : Matrix (Fin 1) (Fin 1) ℂ)) ξ 0 0 := by
  let conj2D : Fin 3 × Fin 3 → Fin 3 × Fin 3 := fun p ↦ (p.1, -p.2)
  let modes1 : Fin 1 ↪ Fin 3 × Fin 3 := ⟨fun _ ↦ (1, 1), fun _ _ _ ↦ Subsingleton.elim _ _⟩
  let R1 : Fin 1 → Matrix (Fin 1) (Fin 1) ℂ := fun _ ↦ 1
  change erratumModeKernel ξ = fnoParamKernel conj2D modes1 R1 ξ 0 0
  have hInj : Function.Injective conj2D := fun ⟨a1, b1⟩ ⟨a2, b2⟩ h ↦ by
    rcases Prod.mk.inj h with ⟨ha, hb⟩; exact Prod.ext ha (neg_inj.mp hb)
  have hm0 : modes1 0 = (1, 1) := rfl
  have hc0 : conj2D (modes1 0) = (1, 2) := by decide
  by_cases h11 : ξ = (1, 1)
  · rw [h11, ← hm0, fnoParamKernel_modes]; simp [hm0, erratumModeKernel_apply, R1]
  · by_cases h12 : ξ = (1, 2)
    · have hnot : ∀ j : Fin 1, modes1 j ≠ conj2D (modes1 0) := fun j ↦ by
        rw [Fin.eq_zero j, hc0, hm0]; decide
      rw [h12, ← hc0, fnoParamKernel_conj_modes hInj modes1 R1 hnot]
      simp [hc0, erratumModeKernel_apply, R1]
    · have ha : ∀ j : Fin 1, modes1 j ≠ ξ := fun j ↦ by
        rw [Fin.eq_zero j, hm0]; exact fun h ↦ h11 h.symm
      have hb : ∀ j : Fin 1, conj2D (modes1 j) ≠ ξ := fun j ↦ by
        rw [Fin.eq_zero j, hc0]; exact fun h ↦ h12 h.symm
      rw [fnoParamKernel_eq_zero_of_notMem conj2D modes1 R1 ha hb]
      simp [erratumModeKernel_apply, h11, h12]

/-- `erratumModeKernel` satisfies $\widehat{K}(\xi_1, -\xi_2) =
\overline{\widehat{K}(\xi_1, \xi_2)}$ everywhere on `Fin 3 × Fin 3`. -/
theorem erratumModeKernel_paper_conjSymm (ξ : Fin 3 × Fin 3) :
    erratumModeKernel (ξ.1, -ξ.2) = star (erratumModeKernel ξ) := by
  have hcond : ∀ q : Fin 3 × Fin 3,
      ((q.1, -q.2) = (1, 1) ∨ (q.1, -q.2) = (1, 2)) ↔ (q = (1, 1) ∨ q = (1, 2)) := by decide
  rw [erratumModeKernel_apply, erratumModeKernel_apply, if_congr (hcond ξ) rfl rfl]
  split_ifs <;> simp

/-- Applying the 2D Fourier multiplier of `erratumModeKernel` to the real unit impulse at $(0, 0)$
yields imaginary part $\sqrt{3} / 9$ at $(1, 0)$. -/
theorem erratumModeKernel_impulse_im_eq :
    ((((Matrix.unitaryDFT2D 3 3)ᴴ * Matrix.diagonal erratumModeKernel *
      Matrix.unitaryDFT2D 3 3) *ᵥ
      fun q ↦ (((Pi.single (0, 0) (1 : ℝ) : Fin 3 × Fin 3 → ℝ) q : ℝ) : ℂ)) (1, 0)).im =
      Real.sqrt 3 / 9 := by
  let vC : Fin 3 × Fin 3 → ℂ :=
    fun q ↦ (((Pi.single (0, 0) (1 : ℝ) : Fin 3 × Fin 3 → ℝ) q : ℝ) : ℂ)
  have hFv : ∀ ξ : Fin 3 × Fin 3, (Matrix.unitaryDFT2D 3 3 *ᵥ vC) ξ = (3 : ℂ)⁻¹ := fun ξ ↦ by
    rw [mulVec_ofReal_single]
    simp only [Matrix.unitaryDFT2D_apply, Matrix.unitaryDFT1D_apply, Fin.val_zero,
      Nat.cast_zero, mul_zero, zero_div, neg_zero, Complex.exp_zero, mul_one, Nat.cast_ofNat]
    rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by positivity), Complex.ofReal_ofNat]
  have hw : Matrix.diagonal erratumModeKernel *ᵥ (Matrix.unitaryDFT2D 3 3 *ᵥ vC) =
      fun ξ ↦ erratumModeKernel ξ * (3 : ℂ)⁻¹ := by ext ξ; rw [Matrix.mulVec_diagonal, hFv]
  have hvec : (((Matrix.unitaryDFT2D 3 3)ᴴ * Matrix.diagonal erratumModeKernel *
      Matrix.unitaryDFT2D 3 3) *ᵥ vC) =
      (Matrix.unitaryDFT2D 3 3)ᴴ *ᵥ
        (Matrix.diagonal erratumModeKernel *ᵥ (Matrix.unitaryDFT2D 3 3 *ᵥ vC)) := by
    simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
  have hmul : (((Matrix.unitaryDFT2D 3 3)ᴴ * Matrix.diagonal erratumModeKernel *
      Matrix.unitaryDFT2D 3 3) *ᵥ vC) (1, 0) =
      (Matrix.unitaryDFT2D 3 3)ᴴ (1, 0) (1, 1) * (3 : ℂ)⁻¹ +
        (Matrix.unitaryDFT2D 3 3)ᴴ (1, 0) (1, 2) * (3 : ℂ)⁻¹ := by
    rw [hvec, hw]; simp only [Matrix.mulVec, dotProduct]; rw [Fintype.sum_prod_type]
    simp [Fin.sum_univ_three, erratumModeKernel_apply]
  have hsq : ((Real.sqrt 3 : ℂ)⁻¹) * ((Real.sqrt 3 : ℂ)⁻¹) = (3 : ℂ)⁻¹ := by
    rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by positivity), Complex.ofReal_ofNat]
  have hexp : star (Complex.exp (-(2 * ↑Real.pi * Complex.I / 3))) =
      Complex.exp (((2 * Real.pi / 3 : ℝ) : ℂ) * Complex.I) := by
    rw [Complex.star_def, ← Complex.exp_conj]; congr 1
    simp only [map_neg, map_div₀, map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I]
    push_cast; ring
  have hsqrt : star (Real.sqrt 3 : ℂ) = (Real.sqrt 3 : ℂ) := Complex.conj_ofReal _
  have hFentry : ∀ b : Fin 3, (Matrix.unitaryDFT2D 3 3)ᴴ (1, 0) (1, b) =
      (3 : ℂ)⁻¹ * Complex.exp (((2 * Real.pi / 3 : ℝ) : ℂ) * Complex.I) := fun b ↦ by
    rw [Matrix.conjTranspose_apply, Matrix.unitaryDFT2D_apply, Matrix.unitaryDFT1D_apply,
      Matrix.unitaryDFT1D_apply]
    simp only [Fin.val_one, Fin.val_zero, Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat,
      mul_zero, zero_div, neg_zero, Complex.exp_zero, mul_one, star_mul', star_inv₀, hsqrt, hexp]
    linear_combination Complex.exp (((2 * Real.pi / 3 : ℝ) : ℂ) * Complex.I) * hsq
  have hcomb : (((Matrix.unitaryDFT2D 3 3)ᴴ * Matrix.diagonal erratumModeKernel *
      Matrix.unitaryDFT2D 3 3) *ᵥ vC) (1, 0) =
      ((2 / 9 : ℝ) : ℂ) * Complex.exp (((2 * Real.pi / 3 : ℝ) : ℂ) * Complex.I) := by
    rw [hmul, hFentry 1, hFentry 2]; push_cast; ring
  have hsin : Real.sin (2 * Real.pi / 3) = Real.sqrt 3 / 2 := by
    rw [show (2 * Real.pi / 3 : ℝ) = Real.pi - Real.pi / 3 by ring, Real.sin_pi_sub,
      Real.sin_pi_div_three]
  rw [hcomb, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.exp_ofReal_mul_I_im,
    zero_mul, add_zero, hsin]; ring

/-- Counterexample to 2D real-valuedness under last-coordinate mode conjugation: although
`erratumModeKernel` satisfies $\widehat{K}(\xi_1, -\xi_2) = \overline{\widehat{K}(\xi_1, \xi_2)}$
everywhere on `Fin 3 × Fin 3`, its 2D Fourier multiplier maps the real unit impulse at $(0, 0)$ to
strictly nonzero imaginary part at $(1, 0)$. -/
theorem erratumModeKernel_impulse_im_ne_zero :
    ((((Matrix.unitaryDFT2D 3 3)ᴴ * Matrix.diagonal erratumModeKernel *
      Matrix.unitaryDFT2D 3 3) *ᵥ
      fun q ↦ (((Pi.single (0, 0) (1 : ℝ) : Fin 3 × Fin 3 → ℝ) q : ℝ) : ℂ)) (1, 0)).im ≠ 0 := by
  rw [erratumModeKernel_impulse_im_eq]; positivity

/-- `erratumModeKernel` violates full 2D conjugate symmetry, derived directly from
`unitaryDFT2D_multiplier_real_iff` and `erratumModeKernel_impulse_im_ne_zero`. -/
theorem erratumModeKernel_not_true_conjSymm :
    ¬ ∀ ξ : Fin 3 × Fin 3, star (erratumModeKernel ξ) = erratumModeKernel (-ξ.1, -ξ.2) :=
  fun h ↦ erratumModeKernel_impulse_im_ne_zero
    ((unitaryDFT2D_multiplier_real_iff 3 3 erratumModeKernel).mpr h _ (1, 0))

end RealValuednessAndErratum

end Papers.arxiv_2508_02681
