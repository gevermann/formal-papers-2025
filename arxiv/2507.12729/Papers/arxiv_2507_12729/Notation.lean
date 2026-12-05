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
public import Mathlib.LinearAlgebra.Matrix.Circulant
public import Mathlib.LinearAlgebra.Matrix.IsDiag

/-!
# Order-3 Tensor Notation, Mode-3 Product, Facewise Operations, and Tubal $\star_M$-Algebra

Formalization of basic order-3 tensor notation, tubal transformations, facewise operations, and
the algebraic ring perspective on the tubal $\star_M$-product over a field or commutative ring,
including the isomorphism to the identity-transform tube algebra, characterization of squares in
$\mathbb{R}_M$, and the discrete Fourier transform / circulant representation of the $t$-product.

## Main declarations

* **Slices, Tubes, and Vectorization**: `frontalSlice`, `tubeOf`, `tube`, `vec`,
  `tubeLinearEquiv`, together with `vec_tube`, `tube_vec`, `tube_inj`, `vec_inj`.
* **Mode-3 Product**: `mode3Prod`, `mode3Prod_tubeOf`, `mode3Prod_tube`, `mode3Prod_one`,
  `mode3Prod_mode3Prod`, `mode3Prod_inv_cancel`, `frontalSlice_mode3Prod_transpose`.
* **Facewise Operations**: `IsFDiagonal`, `isFDiagonal_square_iff_isDiag`, `faceId`, `faceProd`,
  `bdiag`, `bdiag_faceProd`, `bdiag_faceId`, `posSemidef_bdiag_iff`.
* **Tubal $\star_M$-Algebra**: `hadamardTube`, `tubeStarM`, `tubalRep`, `tubeId`,
  `tubeStarM_eq_tube_tubalRep_mulVec`, `tubalRep_eq_sum`, `tubalRep_tubeId`, `tubalRep_tubeStarM`,
  `TubeAlg`, `tubeAlgEquivIdentity`, `isSquare_tubeAlg_iff`.
* **DFT and $t$-Product Circulant Representation**: `dftMatrix`, `downshiftMatrix`,
  `dftMatrix_mul_conjTranspose`, `conjTranspose_mul_dftMatrix`, `isUnit_dftMatrix`, `inv_dftMatrix`,
  `downshiftMatrix_pow_self`, `tubalRep_dftMatrix`, `circulant_eq_sum_downshiftMatrix`.

## Source correspondence

* `main.tex` (`arXiv:2507.12729v1`, Section `\label{sec:notation}`):
  * Vectorization (`\label{eq:tubevec}`): `frontalSlice`, `tubeOf`, `tube`, `vec`,
    `tubeLinearEquiv`.
  * Mode-3 product (`\label{eq:mode3}`): `mode3Prod`, `mode3Prod_tubeOf`.
  * Facewise operations and block diagonalization (`\label{eq:BlockDiag}`): `IsFDiagonal`,
    `faceId`, `faceProd`, `bdiag`, `bdiag_faceProd`, `posSemidef_bdiag_iff`.
  * Tubal $\star_M$-product and matrix representative (`\label{eq:starm_tube}`,
    `\label{eq:starm_tube_vec}`, `\label{eq:matrix_representative}`): `hadamardTube`,
    `tubeStarM`, `tubalRep`, `tubeId`, `tubeStarM_eq_tube_tubalRep_mulVec`, `tubalRep_eq_sum`,
    `TubeAlg`.
  * $t$-product DFT and circulant downshift (`\label{ex:t_prod}`,
    `\label{eq:tprod_tubal_representation}`, `\label{eq:circulant_downshift}`): `dftMatrix`,
    `downshiftMatrix`, `inv_dftMatrix`, `downshiftMatrix_pow_self`, `tubalRep_dftMatrix`,
    `circulant_eq_sum_downshiftMatrix`.
  * $\mathbb{F}$-algebra isomorphism (`\label{prop:All_iso}`): `tubeAlgEquivIdentity`.
  * Squares in $\mathbb{R}_M$ (`\label{lem:squares}`): `isSquare_tubeAlg_iff`.
-/

@[expose] public section

open scoped Matrix

namespace Papers.arxiv_2507_12729

/-! ### 1. Slices, Tubes, and Vectorization -/

section SlicesTubes

/-- The $k$-th frontal slice $\mathcal{A}_{:,:,k} \in \mathbb{k}^{n_1 \times n_2}$ of an
order-3 tensor $\mathcal{A}$. -/
def frontalSlice {𝕜 : Type*} {n₁ n₂ n₃ : ℕ} (A : Fin n₁ → Fin n₂ → Fin n₃ → 𝕜)
    (k : Fin n₃) : Matrix (Fin n₁) (Fin n₂) 𝕜 := Matrix.of fun i j ↦ A i j k
theorem frontalSlice_def {𝕜 : Type*} {n₁ n₂ n₃ : ℕ} (A : Fin n₁ → Fin n₂ → Fin n₃ → 𝕜)
    (k : Fin n₃) : frontalSlice A k = Matrix.of fun i j ↦ A i j k := rfl
@[simp, grind =] theorem frontalSlice_apply {𝕜 : Type*} {n₁ n₂ n₃ : ℕ}
    (A : Fin n₁ → Fin n₂ → Fin n₃ → 𝕜) (k : Fin n₃) (i : Fin n₁) (j : Fin n₂) :
    frontalSlice A k i j = A i j k := rfl
@[simp] theorem frontalSlice_zero {𝕜 : Type*} [Zero 𝕜] {n₁ n₂ n₃ : ℕ} (k : Fin n₃) :
    frontalSlice (0 : Fin n₁ → Fin n₂ → Fin n₃ → 𝕜) k = 0 := rfl
@[simp] theorem frontalSlice_add {𝕜 : Type*} [Add 𝕜] {n₁ n₂ n₃ : ℕ}
    (A B : Fin n₁ → Fin n₂ → Fin n₃ → 𝕜) (k : Fin n₃) :
    frontalSlice (A + B) k = frontalSlice A k + frontalSlice B k := rfl
@[simp] theorem frontalSlice_smul {R 𝕜 : Type*} [SMul R 𝕜] {n₁ n₂ n₃ : ℕ} (c : R)
    (A : Fin n₁ → Fin n₂ → Fin n₃ → 𝕜) (k : Fin n₃) :
    frontalSlice (c • A) k = c • frontalSlice A k := rfl

/-- The $(i, j)$-th tube $\mathcal{A}_{i,j,:} \in \mathbb{k}^{1 \times 1 \times n_3}$ of an
order-3 tensor $\mathcal{A}$. -/
def tubeOf {𝕜 : Type*} {n₁ n₂ n₃ : ℕ} (A : Fin n₁ → Fin n₂ → Fin n₃ → 𝕜)
    (i : Fin n₁) (j : Fin n₂) : Fin 1 → Fin 1 → Fin n₃ → 𝕜 := fun _ _ k ↦ A i j k
theorem tubeOf_def {𝕜 : Type*} {n₁ n₂ n₃ : ℕ} (A : Fin n₁ → Fin n₂ → Fin n₃ → 𝕜)
    (i : Fin n₁) (j : Fin n₂) : tubeOf A i j = fun _ _ k ↦ A i j k := rfl
@[simp, grind =] theorem tubeOf_apply {𝕜 : Type*} {n₁ n₂ n₃ : ℕ}
    (A : Fin n₁ → Fin n₂ → Fin n₃ → 𝕜) (i : Fin n₁) (j : Fin n₂) (a b : Fin 1) (k : Fin n₃) :
    tubeOf A i j a b k = A i j k := rfl

/-- Reshapes a column vector $x \in \mathbb{k}^{n_3}$ into a tube
$\mathrm{tube}(x) \in \mathbb{k}^{1 \times 1 \times n_3}$. -/
def tube {𝕜 : Type*} {n₃ : ℕ} (x : Fin n₃ → 𝕜) : Fin 1 → Fin 1 → Fin n₃ → 𝕜 :=
  fun _ _ k ↦ x k
theorem tube_def {𝕜 : Type*} {n₃ : ℕ} (x : Fin n₃ → 𝕜) : tube x = fun _ _ k ↦ x k := rfl
@[simp, grind =] theorem tube_apply {𝕜 : Type*} {n₃ : ℕ} (x : Fin n₃ → 𝕜)
    (a b : Fin 1) (k : Fin n₃) : tube x a b k = x k := rfl
@[simp] theorem tube_zero {𝕜 : Type*} [Zero 𝕜] {n₃ : ℕ} : tube (0 : Fin n₃ → 𝕜) = 0 := rfl
@[simp] theorem tube_add {𝕜 : Type*} [Add 𝕜] {n₃ : ℕ} (x y : Fin n₃ → 𝕜) :
    tube (x + y) = tube x + tube y := rfl
@[simp] theorem tube_neg {𝕜 : Type*} [Neg 𝕜] {n₃ : ℕ} (x : Fin n₃ → 𝕜) : tube (-x) = -tube x := rfl
@[simp] theorem tube_sub {𝕜 : Type*} [Sub 𝕜] {n₃ : ℕ} (x y : Fin n₃ → 𝕜) :
    tube (x - y) = tube x - tube y := rfl
@[simp] theorem tube_smul {R 𝕜 : Type*} [SMul R 𝕜] {n₃ : ℕ} (c : R) (x : Fin n₃ → 𝕜) :
    tube (c • x) = c • tube x := rfl

/-- Vectorizes a tube $\mathbf{x} \in \mathbb{k}^{1 \times 1 \times n_3}$ into a vector
$\mathrm{vec}(\mathbf{x}) \in \mathbb{k}^{n_3}$. -/
def vec {𝕜 : Type*} {n₃ : ℕ} (bx : Fin 1 → Fin 1 → Fin n₃ → 𝕜) : Fin n₃ → 𝕜 := fun k ↦ bx 0 0 k
theorem vec_def {𝕜 : Type*} {n₃ : ℕ} (bx : Fin 1 → Fin 1 → Fin n₃ → 𝕜) :
    vec bx = fun k ↦ bx 0 0 k := rfl
@[simp, grind =] theorem vec_apply {𝕜 : Type*} {n₃ : ℕ} (bx : Fin 1 → Fin 1 → Fin n₃ → 𝕜)
    (k : Fin n₃) : vec bx k = bx 0 0 k := rfl
@[simp] theorem vec_zero {𝕜 : Type*} [Zero 𝕜] {n₃ : ℕ} :
    vec (0 : Fin 1 → Fin 1 → Fin n₃ → 𝕜) = 0 := rfl
@[simp] theorem vec_add {𝕜 : Type*} [Add 𝕜] {n₃ : ℕ} (bx by' : Fin 1 → Fin 1 → Fin n₃ → 𝕜) :
    vec (bx + by') = vec bx + vec by' := rfl
@[simp] theorem vec_neg {𝕜 : Type*} [Neg 𝕜] {n₃ : ℕ} (bx : Fin 1 → Fin 1 → Fin n₃ → 𝕜) :
    vec (-bx) = -vec bx := rfl
@[simp] theorem vec_sub {𝕜 : Type*} [Sub 𝕜] {n₃ : ℕ} (bx by' : Fin 1 → Fin 1 → Fin n₃ → 𝕜) :
    vec (bx - by') = vec bx - vec by' := rfl
@[simp] theorem vec_smul {R 𝕜 : Type*} [SMul R 𝕜] {n₃ : ℕ} (c : R)
    (bx : Fin 1 → Fin 1 → Fin n₃ → 𝕜) : vec (c • bx) = c • vec bx := rfl

@[simp, grind =] theorem vec_tube {𝕜 : Type*} {n₃ : ℕ} (x : Fin n₃ → 𝕜) :
    vec (tube x) = x := rfl

@[simp, grind =] theorem tube_vec {𝕜 : Type*} {n₃ : ℕ} (bx : Fin 1 → Fin 1 → Fin n₃ → 𝕜) :
    tube (vec bx) = bx := by
  ext a b k
  rw [tube_apply, vec_apply, Subsingleton.elim a 0, Subsingleton.elim b 0]

theorem tube_injective {𝕜 : Type*} {n₃ : ℕ} :
    Function.Injective (tube : (Fin n₃ → 𝕜) → Fin 1 → Fin 1 → Fin n₃ → 𝕜) :=
  fun _ _ h ↦ by simpa using congrArg vec h

@[simp] theorem tube_inj {𝕜 : Type*} {n₃ : ℕ} {x y : Fin n₃ → 𝕜} :
    tube x = tube y ↔ x = y := tube_injective.eq_iff

theorem vec_injective {𝕜 : Type*} {n₃ : ℕ} :
    Function.Injective (vec : (Fin 1 → Fin 1 → Fin n₃ → 𝕜) → Fin n₃ → 𝕜) :=
  fun _ _ h ↦ by simpa using congrArg tube h

@[simp] theorem vec_inj {𝕜 : Type*} {n₃ : ℕ} {bx by' : Fin 1 → Fin 1 → Fin n₃ → 𝕜} :
    vec bx = vec by' ↔ bx = by' := vec_injective.eq_iff

/-- Linear isomorphism between column vectors $\mathbb{k}^{n_3}$ and tubes
$\mathbb{k}^{1 \times 1 \times n_3}$. -/
def tubeLinearEquiv (𝕜 : Type*) (n₃ : ℕ) [Semiring 𝕜] :
    (Fin n₃ → 𝕜) ≃ₗ[𝕜] (Fin 1 → Fin 1 → Fin n₃ → 𝕜) where
  toFun := tube
  invFun := vec
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv := vec_tube
  right_inv := tube_vec

@[simp, grind =] theorem tubeLinearEquiv_apply (𝕜 : Type*) (n₃ : ℕ) [Semiring 𝕜]
    (x : Fin n₃ → 𝕜) : tubeLinearEquiv 𝕜 n₃ x = tube x := rfl

@[simp, grind =] theorem tubeLinearEquiv_symm_apply (𝕜 : Type*) (n₃ : ℕ) [Semiring 𝕜]
    (bx : Fin 1 → Fin 1 → Fin n₃ → 𝕜) : (tubeLinearEquiv 𝕜 n₃).symm bx = vec bx := rfl

end SlicesTubes

/-! ### 2. Mode-3 Product -/

section Mode3Prod

/-- The mode-3 product $\mathcal{A} \times_3 M$ applying $M \in \mathbb{k}^{p \times n_3}$
to every tube of $\mathcal{A} \in \mathbb{k}^{n_1 \times n_2 \times n_3}$. -/
def mode3Prod {𝕜 : Type*} [Semiring 𝕜] {n₁ n₂ n₃ p : ℕ}
    (A : Fin n₁ → Fin n₂ → Fin n₃ → 𝕜) (M : Matrix (Fin p) (Fin n₃) 𝕜) :
    Fin n₁ → Fin n₂ → Fin p → 𝕜 := fun i j ↦ M *ᵥ fun k ↦ A i j k
theorem mode3Prod_def {𝕜 : Type*} [Semiring 𝕜] {n₁ n₂ n₃ p : ℕ}
    (A : Fin n₁ → Fin n₂ → Fin n₃ → 𝕜) (M : Matrix (Fin p) (Fin n₃) 𝕜) :
    mode3Prod A M = fun i j ↦ M *ᵥ fun k ↦ A i j k := rfl
@[simp, grind =] theorem mode3Prod_apply {𝕜 : Type*} [Semiring 𝕜] {n₁ n₂ n₃ p : ℕ}
    (A : Fin n₁ → Fin n₂ → Fin n₃ → 𝕜) (M : Matrix (Fin p) (Fin n₃) 𝕜)
    (i : Fin n₁) (j : Fin n₂) (l : Fin p) :
    mode3Prod A M i j l = (M *ᵥ fun k ↦ A i j k) l := rfl
theorem mode3Prod_apply_eq_sum {𝕜 : Type*} [Semiring 𝕜] {n₁ n₂ n₃ p : ℕ}
    (A : Fin n₁ → Fin n₂ → Fin n₃ → 𝕜) (M : Matrix (Fin p) (Fin n₃) 𝕜)
    (i : Fin n₁) (j : Fin n₂) (l : Fin p) :
    mode3Prod A M i j l = ∑ k : Fin n₃, M l k * A i j k := Matrix.mulVec_apply_eq_sum M _ l

/-- Each tube of $\mathcal{A} \times_3 M$ is
$\mathrm{tube}(M\,\mathrm{vec}(\mathcal{A}_{i,j,:}))$. -/
theorem mode3Prod_tubeOf {𝕜 : Type*} [Semiring 𝕜] {n₁ n₂ n₃ p : ℕ}
    (A : Fin n₁ → Fin n₂ → Fin n₃ → 𝕜) (M : Matrix (Fin p) (Fin n₃) 𝕜)
    (i : Fin n₁) (j : Fin n₂) :
    tubeOf (mode3Prod A M) i j = tube (M *ᵥ vec (tubeOf A i j)) := rfl
@[simp, grind =] theorem mode3Prod_tube {𝕜 : Type*} [Semiring 𝕜] {n₃ p : ℕ}
    (x : Fin n₃ → 𝕜) (M : Matrix (Fin p) (Fin n₃) 𝕜) :
    mode3Prod (tube x) M = tube (M *ᵥ x) := rfl
@[simp, grind =] theorem vec_mode3Prod {𝕜 : Type*} [Semiring 𝕜] {n₃ p : ℕ}
    (bx : Fin 1 → Fin 1 → Fin n₃ → 𝕜) (M : Matrix (Fin p) (Fin n₃) 𝕜) :
    vec (mode3Prod bx M) = M *ᵥ vec bx := rfl
@[simp] theorem mode3Prod_one {𝕜 : Type*} [Semiring 𝕜] {n₁ n₂ n₃ : ℕ}
    (A : Fin n₁ → Fin n₂ → Fin n₃ → 𝕜) :
    mode3Prod A (1 : Matrix (Fin n₃) (Fin n₃) 𝕜) = A := by ext i j l; simp

/-- Associativity of the mode-3 product:
$(\mathcal{A} \times_3 N) \times_3 M = \mathcal{A} \times_3 (MN)$. -/
theorem mode3Prod_mode3Prod {𝕜 : Type*} [Semiring 𝕜] {n₁ n₂ n₃ p q : ℕ}
    (A : Fin n₁ → Fin n₂ → Fin n₃ → 𝕜) (N : Matrix (Fin p) (Fin n₃) 𝕜)
    (M : Matrix (Fin q) (Fin p) 𝕜) :
    mode3Prod (mode3Prod A N) M = mode3Prod A (M * N) := by ext i j l; simp [Matrix.mulVec_mulVec]

@[simp] theorem mode3Prod_zero {𝕜 : Type*} [Semiring 𝕜] {n₁ n₂ n₃ p : ℕ}
    (M : Matrix (Fin p) (Fin n₃) 𝕜) :
    mode3Prod (0 : Fin n₁ → Fin n₂ → Fin n₃ → 𝕜) M = 0 := by funext i j; exact Matrix.mulVec_zero M
@[simp] theorem mode3Prod_zero_right {𝕜 : Type*} [Semiring 𝕜] {n₁ n₂ n₃ p : ℕ}
    (A : Fin n₁ → Fin n₂ → Fin n₃ → 𝕜) :
    mode3Prod A (0 : Matrix (Fin p) (Fin n₃) 𝕜) = 0 := by
  funext i j; exact Matrix.zero_mulVec (A i j)
@[simp] theorem mode3Prod_add {𝕜 : Type*} [Semiring 𝕜] {n₁ n₂ n₃ p : ℕ}
    (A B : Fin n₁ → Fin n₂ → Fin n₃ → 𝕜) (M : Matrix (Fin p) (Fin n₃) 𝕜) :
    mode3Prod (A + B) M = mode3Prod A M + mode3Prod B M := by
  funext i j; exact Matrix.mulVec_add M (A i j) (B i j)
@[simp] theorem mode3Prod_neg {𝕜 : Type*} [Ring 𝕜] {n₁ n₂ n₃ p : ℕ}
    (A : Fin n₁ → Fin n₂ → Fin n₃ → 𝕜) (M : Matrix (Fin p) (Fin n₃) 𝕜) :
    mode3Prod (-A) M = -mode3Prod A M := by funext i j; exact Matrix.mulVec_neg (A := M) (A i j)
@[simp] theorem mode3Prod_sub {𝕜 : Type*} [Ring 𝕜] {n₁ n₂ n₃ p : ℕ}
    (A B : Fin n₁ → Fin n₂ → Fin n₃ → 𝕜) (M : Matrix (Fin p) (Fin n₃) 𝕜) :
    mode3Prod (A - B) M = mode3Prod A M - mode3Prod B M := by
  funext i j; exact Matrix.mulVec_sub M (A i j) (B i j)
@[simp] theorem mode3Prod_smul {𝕜 : Type*} [CommSemiring 𝕜] {n₁ n₂ n₃ p : ℕ} (c : 𝕜)
    (A : Fin n₁ → Fin n₂ → Fin n₃ → 𝕜) (M : Matrix (Fin p) (Fin n₃) 𝕜) :
    mode3Prod (c • A) M = c • mode3Prod A M := by
  funext i j; exact Matrix.mulVec_smul M c (A i j)

/-- Left-inverse cancellation for mode-3 products: if $MN = I$, then
$(\mathcal{A} \times_3 N) \times_3 M = \mathcal{A}$. -/
theorem mode3Prod_inv_cancel {𝕜 : Type*} [Semiring 𝕜] {n₁ n₂ n₃ p : ℕ}
    (A : Fin n₁ → Fin n₂ → Fin n₃ → 𝕜) {M : Matrix (Fin n₃) (Fin p) 𝕜}
    {N : Matrix (Fin p) (Fin n₃) 𝕜} (hMN : M * N = 1) :
    mode3Prod (mode3Prod A N) M = A := by
  rw [mode3Prod_mode3Prod, hMN, mode3Prod_one]

/-- Frontal slices of the mode-3 product commute with matrix transposition. -/
theorem frontalSlice_mode3Prod_transpose {𝕜 : Type*} [Semiring 𝕜] {n₁ n₂ n₃ p : ℕ}
    (A : Fin n₁ → Fin n₂ → Fin n₃ → 𝕜) (M : Matrix (Fin p) (Fin n₃) 𝕜) (k : Fin p) :
    frontalSlice (mode3Prod (fun i j k' ↦ A j i k') M) k =
      (frontalSlice (mode3Prod A M) k)ᵀ := rfl

end Mode3Prod

/-! ### 3. Facewise Operations and Block Diagonalization -/

section Facewise

/-- A tensor $\mathcal{D} \in \mathbb{k}^{n_1 \times n_2 \times n_3}$ is *f-diagonal*
(facewise diagonal) if every frontal slice vanishes off the main diagonal. -/
def IsFDiagonal {𝕜 : Type*} [Zero 𝕜] {n₁ n₂ n₃ : ℕ}
    (D : Fin n₁ → Fin n₂ → Fin n₃ → 𝕜) : Prop := ∀ i j k, i.1 ≠ j.1 → D i j k = 0
theorem isFDiagonal_def {𝕜 : Type*} [Zero 𝕜] {n₁ n₂ n₃ : ℕ}
    (D : Fin n₁ → Fin n₂ → Fin n₃ → 𝕜) :
    IsFDiagonal D = ∀ i j k, i.1 ≠ j.1 → D i j k = 0 := rfl
@[simp, grind =] theorem isFDiagonal_iff {𝕜 : Type*} [Zero 𝕜] {n₁ n₂ n₃ : ℕ}
    (D : Fin n₁ → Fin n₂ → Fin n₃ → 𝕜) :
    IsFDiagonal D ↔ ∀ i j k, i.1 ≠ j.1 → D i j k = 0 := Iff.rfl

/-- A tensor with square frontal slices is f-diagonal iff each frontal slice is a diagonal
matrix. -/
theorem isFDiagonal_square_iff_isDiag {𝕜 : Type*} [Zero 𝕜] {n n₃ : ℕ}
    (D : Fin n → Fin n → Fin n₃ → 𝕜) :
    IsFDiagonal D ↔ ∀ k : Fin n₃, (frontalSlice D k).IsDiag :=
  ⟨fun h k i j hij ↦ h i j k (Fin.val_ne_of_ne hij),
    fun h _ _ k hij ↦ h k (Fin.ne_of_val_ne hij)⟩

/-- The facewise identity tensor $\mathcal{I} \in \mathbb{k}^{n \times n \times n_3}$ whose
every frontal slice is the $n \times n$ identity matrix. -/
def faceId (n n₃ : ℕ) (𝕜 : Type*) [Zero 𝕜] [One 𝕜] : Fin n → Fin n → Fin n₃ → 𝕜 :=
  fun i j _ ↦ if i = j then 1 else 0
theorem faceId_def (n n₃ : ℕ) (𝕜 : Type*) [Zero 𝕜] [One 𝕜] :
    faceId n n₃ 𝕜 = fun i j _ ↦ if i = j then 1 else 0 := rfl
@[simp, grind =] theorem faceId_apply (n n₃ : ℕ) (𝕜 : Type*) [Zero 𝕜] [One 𝕜]
    (i j : Fin n) (k : Fin n₃) : faceId n n₃ 𝕜 i j k = if i = j then 1 else 0 := rfl
@[simp] theorem frontalSlice_faceId (n n₃ : ℕ) (𝕜 : Type*) [Zero 𝕜] [One 𝕜] (k : Fin n₃) :
    frontalSlice (faceId n n₃ 𝕜) k = (1 : Matrix (Fin n) (Fin n) 𝕜) := by
  ext i j; simp [Matrix.one_apply]

/-- The facewise product $\mathcal{A} \triangle \mathcal{B}$ multiplying corresponding frontal
slices of $\mathcal{A}$ and $\mathcal{B}$. -/
def faceProd {𝕜 : Type*} [Semiring 𝕜] {n₁ m n₂ n₃ : ℕ}
    (A : Fin n₁ → Fin m → Fin n₃ → 𝕜) (B : Fin m → Fin n₂ → Fin n₃ → 𝕜) :
    Fin n₁ → Fin n₂ → Fin n₃ → 𝕜 := fun i j k ↦ (frontalSlice A k * frontalSlice B k) i j
theorem faceProd_def {𝕜 : Type*} [Semiring 𝕜] {n₁ m n₂ n₃ : ℕ}
    (A : Fin n₁ → Fin m → Fin n₃ → 𝕜) (B : Fin m → Fin n₂ → Fin n₃ → 𝕜) :
    faceProd A B = fun i j k ↦ (frontalSlice A k * frontalSlice B k) i j := rfl
@[simp, grind =] theorem faceProd_apply {𝕜 : Type*} [Semiring 𝕜] {n₁ m n₂ n₃ : ℕ}
    (A : Fin n₁ → Fin m → Fin n₃ → 𝕜) (B : Fin m → Fin n₂ → Fin n₃ → 𝕜)
    (i : Fin n₁) (j : Fin n₂) (k : Fin n₃) :
    faceProd A B i j k = ∑ l : Fin m, A i l k * B l j k := rfl
@[simp] theorem frontalSlice_faceProd {𝕜 : Type*} [Semiring 𝕜] {n₁ m n₂ n₃ : ℕ}
    (A : Fin n₁ → Fin m → Fin n₃ → 𝕜) (B : Fin m → Fin n₂ → Fin n₃ → 𝕜) (k : Fin n₃) :
    frontalSlice (faceProd A B) k = frontalSlice A k * frontalSlice B k := rfl

/-- Associativity of the facewise product. -/
theorem faceProd_assoc {𝕜 : Type*} [Semiring 𝕜] {n₁ m₁ m₂ n₂ n₃ : ℕ}
    (A : Fin n₁ → Fin m₁ → Fin n₃ → 𝕜) (B : Fin m₁ → Fin m₂ → Fin n₃ → 𝕜)
    (C : Fin m₂ → Fin n₂ → Fin n₃ → 𝕜) :
    faceProd (faceProd A B) C = faceProd A (faceProd B C) := by
  ext i j k
  exact congrFun (congrFun
    (Matrix.mul_assoc (frontalSlice A k) (frontalSlice B k) (frontalSlice C k)) i) j

@[simp] theorem faceProd_faceId_left {𝕜 : Type*} [Semiring 𝕜] {n₁ n₂ n₃ : ℕ}
    (A : Fin n₁ → Fin n₂ → Fin n₃ → 𝕜) : faceProd (faceId n₁ n₃ 𝕜) A = A := by
  ext i j k; exact congrFun (congrFun (Matrix.one_mul (frontalSlice A k)) i) j
@[simp] theorem faceProd_faceId_right {𝕜 : Type*} [Semiring 𝕜] {n₁ n₂ n₃ : ℕ}
    (A : Fin n₁ → Fin n₂ → Fin n₃ → 𝕜) : faceProd A (faceId n₂ n₃ 𝕜) = A := by
  ext i j k; exact congrFun (congrFun (Matrix.mul_one (frontalSlice A k)) i) j

/-- Block-diagonalization $\mathrm{bdiag}(\mathcal{A})$ placing the frontal slices
$\mathcal{A}_{:,:,k}$ along the block diagonal. -/
def bdiag {𝕜 : Type*} [Zero 𝕜] {n₁ n₂ n₃ : ℕ}
    (A : Fin n₁ → Fin n₂ → Fin n₃ → 𝕜) : Matrix (Fin n₃ × Fin n₁) (Fin n₃ × Fin n₂) 𝕜 :=
  Matrix.of fun ⟨k₁, i⟩ ⟨k₂, j⟩ ↦ if k₁ = k₂ then A i j k₁ else 0
theorem bdiag_def {𝕜 : Type*} [Zero 𝕜] {n₁ n₂ n₃ : ℕ}
    (A : Fin n₁ → Fin n₂ → Fin n₃ → 𝕜) :
    bdiag A = Matrix.of fun ⟨k₁, i⟩ ⟨k₂, j⟩ ↦ if k₁ = k₂ then A i j k₁ else 0 := rfl
theorem bdiag_apply {𝕜 : Type*} [Zero 𝕜] {n₁ n₂ n₃ : ℕ}
    (A : Fin n₁ → Fin n₂ → Fin n₃ → 𝕜) (p : Fin n₃ × Fin n₁) (q : Fin n₃ × Fin n₂) :
    bdiag A p q = if p.1 = q.1 then A p.2 q.2 p.1 else 0 := rfl
@[simp] theorem bdiag_apply_same {𝕜 : Type*} [Zero 𝕜] {n₁ n₂ n₃ : ℕ}
    (A : Fin n₁ → Fin n₂ → Fin n₃ → 𝕜) (k : Fin n₃) (i : Fin n₁) (j : Fin n₂) :
    bdiag A (k, i) (k, j) = A i j k := ite_eq_left rfl
@[simp] theorem bdiag_apply_ne {𝕜 : Type*} [Zero 𝕜] {n₁ n₂ n₃ : ℕ}
    (A : Fin n₁ → Fin n₂ → Fin n₃ → 𝕜) {k₁ k₂ : Fin n₃} (h : k₁ ≠ k₂)
    (i : Fin n₁) (j : Fin n₂) : bdiag A (k₁, i) (k₂, j) = 0 := ite_eq_right h

/-- Block-diagonalization converts the facewise product into ordinary matrix multiplication. -/
@[simp] theorem bdiag_faceProd {𝕜 : Type*} [Semiring 𝕜] {n₁ m n₂ n₃ : ℕ}
    (A : Fin n₁ → Fin m → Fin n₃ → 𝕜) (B : Fin m → Fin n₂ → Fin n₃ → 𝕜) :
    bdiag (faceProd A B) = bdiag A * bdiag B := by
  ext ⟨k₁, i⟩ ⟨k₂, j⟩
  simp only [bdiag_apply, Matrix.mul_apply, Fintype.sum_prod_type]
  by_cases h : k₁ = k₂
  · subst h; simp only [ite_true, faceProd_apply]
    rw [Finset.sum_eq_single k₁]
    · simp
    · intro k _ hk; simp [hk.symm]
    · intro hk; exact False.elim (hk (Finset.mem_univ k₁))
  · simp only [ite_eq_right h]
    symm
    refine Finset.sum_eq_zero fun k _ ↦ Finset.sum_eq_zero fun l _ ↦ ?_
    by_cases hk : k₁ = k
    · subst hk; simp [h]
    · simp [hk]

@[simp] theorem bdiag_faceId (n n₃ : ℕ) (𝕜 : Type*) [Zero 𝕜] [One 𝕜] :
    bdiag (faceId n n₃ 𝕜) = (1 : Matrix (Fin n₃ × Fin n) (Fin n₃ × Fin n) 𝕜) := by
  ext ⟨k₁, i⟩ ⟨k₂, j⟩
  simp [bdiag_apply, Matrix.one_apply, Prod.ext_iff]
  aesop

section PosSemidef

open scoped ComplexOrder

/-- A block-diagonalized tensor $\mathrm{bdiag}(\mathcal{A})$ is positive semidefinite iff
every frontal slice $\mathcal{A}_{:,:,k}$ is positive semidefinite. -/
theorem posSemidef_bdiag_iff {𝕜 : Type*} [RCLike 𝕜] {n n₃ : ℕ}
    (A : Fin n → Fin n → Fin n₃ → 𝕜) :
    (bdiag A).PosSemidef ↔ ∀ k : Fin n₃, (frontalSlice A k).PosSemidef := by
  refine ⟨fun h k ↦ ?_, fun h ↦ ?_⟩
  · have hsub : (bdiag A).submatrix (fun i ↦ (k, i)) (fun j ↦ (k, j)) = frontalSlice A k := by
      ext i j; simp
    exact hsub ▸ h.submatrix (fun i ↦ (k, i))
  · have hH : (bdiag A).IsHermitian := by
      ext ⟨k₁, i⟩ ⟨k₂, j⟩
      simp only [Matrix.conjTranspose_apply, bdiag_apply]
      by_cases h12 : k₂ = k₁
      · subst h12; simpa using (h k₂).isHermitian.apply i j
      · have h21 : k₁ ≠ k₂ := Ne.symm h12; simp [h12, h21]
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hH fun v ↦ ?_
    have hquad : star v ⬝ᵥ (bdiag A *ᵥ v) =
        ∑ k : Fin n₃, star (fun i ↦ v (k, i)) ⬝ᵥ (frontalSlice A k *ᵥ fun i ↦ v (k, i)) := by
      simp only [dotProduct, Matrix.mulVec, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [Pi.star_apply, frontalSlice_apply]
      congr 1
      rw [Finset.sum_eq_single k]
      · exact Finset.sum_congr rfl fun j _ ↦ by simp
      · intro k' _ hk'; exact Finset.sum_eq_zero fun j _ ↦ by simp [bdiag_apply_ne A hk'.symm i j]
      · intro hk; exact False.elim (hk (Finset.mem_univ k))
    rw [hquad]
    exact Finset.sum_nonneg fun k _ ↦ (h k).dotProduct_mulVec_nonneg (fun i ↦ v (k, i))

end PosSemidef

end Facewise

/-! ### 4. Tubal $\star_M$-Product, Matrix Representative, and $\mathbb{F}_M$ -/

section TubalAlgebra

/-- Entrywise (Hadamard) product of two tubes. -/
def hadamardTube {𝕜 : Type*} [Mul 𝕜] {n₃ : ℕ}
    (a b : Fin 1 → Fin 1 → Fin n₃ → 𝕜) : Fin 1 → Fin 1 → Fin n₃ → 𝕜 :=
  fun i j k ↦ a i j k * b i j k

theorem hadamardTube_def {𝕜 : Type*} [Mul 𝕜] {n₃ : ℕ}
    (a b : Fin 1 → Fin 1 → Fin n₃ → 𝕜) :
    hadamardTube a b = fun i j k ↦ a i j k * b i j k := rfl

@[simp, grind =] theorem hadamardTube_apply {𝕜 : Type*} [Mul 𝕜] {n₃ : ℕ}
    (a b : Fin 1 → Fin 1 → Fin n₃ → 𝕜) (i j : Fin 1) (k : Fin n₃) :
    hadamardTube a b i j k = a i j k * b i j k := rfl

@[simp, grind =] theorem vec_hadamardTube {𝕜 : Type*} [Mul 𝕜] {n₃ : ℕ}
    (a b : Fin 1 → Fin 1 → Fin n₃ → 𝕜) : vec (hadamardTube a b) = vec a * vec b := rfl

@[simp] theorem hadamardTube_tube {𝕜 : Type*} [Mul 𝕜] {n₃ : ℕ} (x y : Fin n₃ → 𝕜) :
    hadamardTube (tube x) (tube y) = tube (x * y) := rfl

/-- The tubal $\star_M$-product $\mathbf{a} \star_M \mathbf{b} =
((\mathbf{a} \times_3 M) \odot (\mathbf{b} \times_3 M)) \times_3 M^{-1}$. -/
noncomputable def tubeStarM {𝕜 : Type*} [CommRing 𝕜] {n₃ : ℕ} (M : Matrix (Fin n₃) (Fin n₃) 𝕜)
    (a b : Fin 1 → Fin 1 → Fin n₃ → 𝕜) : Fin 1 → Fin 1 → Fin n₃ → 𝕜 :=
  mode3Prod (hadamardTube (mode3Prod a M) (mode3Prod b M)) M⁻¹

theorem tubeStarM_def {𝕜 : Type*} [CommRing 𝕜] {n₃ : ℕ} (M : Matrix (Fin n₃) (Fin n₃) 𝕜)
    (a b : Fin 1 → Fin 1 → Fin n₃ → 𝕜) :
    tubeStarM M a b = mode3Prod (hadamardTube (mode3Prod a M) (mode3Prod b M)) M⁻¹ := rfl

/-- The matrix representative $M^{-1}\mathrm{diag}(M\,\mathrm{vec}(\mathbf{a}))M$ of left
$\star_M$-multiplication by the tube $\mathbf{a}$. -/
noncomputable def tubalRep {𝕜 : Type*} [CommRing 𝕜] {n₃ : ℕ} (M : Matrix (Fin n₃) (Fin n₃) 𝕜)
    (a : Fin 1 → Fin 1 → Fin n₃ → 𝕜) : Matrix (Fin n₃) (Fin n₃) 𝕜 :=
  M⁻¹ * Matrix.diagonal (M *ᵥ vec a) * M

theorem tubalRep_def {𝕜 : Type*} [CommRing 𝕜] {n₃ : ℕ} (M : Matrix (Fin n₃) (Fin n₃) 𝕜)
    (a : Fin 1 → Fin 1 → Fin n₃ → 𝕜) :
    tubalRep M a = M⁻¹ * Matrix.diagonal (M *ᵥ vec a) * M := rfl

/-- The multiplicative identity tube $\mathbf{e}_M = \mathrm{tube}(M^{-1}\mathbf{1}_{n_3})$. -/
noncomputable def tubeId {𝕜 : Type*} [CommRing 𝕜] {n₃ : ℕ} (M : Matrix (Fin n₃) (Fin n₃) 𝕜) :
    Fin 1 → Fin 1 → Fin n₃ → 𝕜 :=
  tube (M⁻¹ *ᵥ fun _ ↦ 1)

theorem tubeId_def {𝕜 : Type*} [CommRing 𝕜] {n₃ : ℕ} (M : Matrix (Fin n₃) (Fin n₃) 𝕜) :
    tubeId M = tube (M⁻¹ *ᵥ fun _ ↦ 1) := rfl

@[simp, grind =] theorem vec_tubeId {𝕜 : Type*} [CommRing 𝕜] {n₃ : ℕ}
    (M : Matrix (Fin n₃) (Fin n₃) 𝕜) : vec (tubeId M) = M⁻¹ *ᵥ fun _ ↦ 1 := rfl

/-- Vectorized presentation of the tubal $\star_M$-product:
$\mathbf{a} \star_M \mathbf{b} =
\mathrm{tube}(M^{-1}\mathrm{diag}(M\,\mathrm{vec}(\mathbf{a}))M\,\mathrm{vec}(\mathbf{b}))$. -/
theorem tubeStarM_eq_tube_tubalRep_mulVec {𝕜 : Type*} [CommRing 𝕜] {n₃ : ℕ}
    (M : Matrix (Fin n₃) (Fin n₃) 𝕜) (a b : Fin 1 → Fin 1 → Fin n₃ → 𝕜) :
    tubeStarM M a b = tube (tubalRep M a *ᵥ vec b) := by
  rw [tubeStarM_def, tubalRep_def, ← tube_vec (hadamardTube (mode3Prod a M) (mode3Prod b M)),
    mode3Prod_tube, vec_hadamardTube, vec_mode3Prod, vec_mode3Prod, Matrix.mul_assoc,
    ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  congr 2; ext k; simp [Matrix.mulVec_diagonal]

/-- Expansion of the matrix representative of $T_{\mathbf{a}}$ along the columns of $M$. -/
theorem tubalRep_eq_sum {𝕜 : Type*} [CommRing 𝕜] {n₃ : ℕ}
    (M : Matrix (Fin n₃) (Fin n₃) 𝕜) (a : Fin 1 → Fin 1 → Fin n₃ → 𝕜) :
    tubalRep M a = ∑ i : Fin n₃, vec a i • (M⁻¹ * Matrix.diagonal (M.col i) * M) := by
  rw [tubalRep_def]
  have hmul : M *ᵥ vec a = ∑ i : Fin n₃, vec a i • M.col i := by
    ext j; simp [Matrix.mulVec, dotProduct, mul_comm]
  have hdiag : Matrix.diagonal (∑ i : Fin n₃, vec a i • M.col i) =
      ∑ i : Fin n₃, vec a i • Matrix.diagonal (M.col i) := by
    ext r c
    by_cases hrc : r = c
    · subst hrc; simp [Matrix.sum_apply, Matrix.smul_apply]
    · simp [Matrix.sum_apply, Matrix.smul_apply, Matrix.diagonal_apply_ne _ hrc]
  rw [hmul, hdiag, Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp

/-- The matrix representative of $\mathbf{e}_M$ is the identity matrix when $M$ is a unit. -/
theorem tubalRep_tubeId {𝕜 : Type*} [CommRing 𝕜] {n₃ : ℕ}
    {M : Matrix (Fin n₃) (Fin n₃) 𝕜} (hM : IsUnit M) :
    tubalRep M (tubeId M) = 1 := by
  have hdet : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det M).mp hM
  rw [tubalRep_def, vec_tubeId, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv M hdet,
    Matrix.one_mulVec, Matrix.diagonal_one, Matrix.mul_one, Matrix.nonsing_inv_mul M hdet]

/-- The matrix representative map $\mathbf{a} \mapsto \mathrm{tubalRep}_M(\mathbf{a})$ is
multiplicative when $M$ is a unit. -/
theorem tubalRep_tubeStarM {𝕜 : Type*} [CommRing 𝕜] {n₃ : ℕ}
    {M : Matrix (Fin n₃) (Fin n₃) 𝕜} (hM : IsUnit M)
    (a b : Fin 1 → Fin 1 → Fin n₃ → 𝕜) :
    tubalRep M (tubeStarM M a b) = tubalRep M a * tubalRep M b := by
  have hdet : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det M).mp hM
  rw [tubeStarM_eq_tube_tubalRep_mulVec, tubalRep_def, vec_tube, tubalRep_def, tubalRep_def]
  have hvec : M *ᵥ ((M⁻¹ * Matrix.diagonal (M *ᵥ vec a) * M) *ᵥ vec b) =
      (M *ᵥ vec a) * (M *ᵥ vec b) := by
    rw [Matrix.mulVec_mulVec, ← Matrix.mul_assoc M (M⁻¹ * Matrix.diagonal (M *ᵥ vec a)) M,
      ← Matrix.mul_assoc M M⁻¹ (Matrix.diagonal (M *ᵥ vec a)), Matrix.mul_nonsing_inv M hdet,
      Matrix.one_mul, ← Matrix.mulVec_mulVec]
    ext k; simp [Matrix.mulVec_diagonal]
  have hdiag : Matrix.diagonal ((M *ᵥ vec a) * (M *ᵥ vec b)) =
      Matrix.diagonal (M *ᵥ vec a) * Matrix.diagonal (M *ᵥ vec b) :=
    (Matrix.diagonal_mul_diagonal _ _).symm
  rw [hvec, hdiag]
  calc M⁻¹ * (Matrix.diagonal (M *ᵥ vec a) * Matrix.diagonal (M *ᵥ vec b)) * M
      = M⁻¹ * Matrix.diagonal (M *ᵥ vec a) * (M * M⁻¹) * Matrix.diagonal (M *ᵥ vec b) * M := by
        rw [Matrix.mul_nonsing_inv M hdet]; simp [Matrix.mul_assoc]
    _ = (M⁻¹ * Matrix.diagonal (M *ᵥ vec a) * M) *
          (M⁻¹ * Matrix.diagonal (M *ᵥ vec b) * M) := by simp [Matrix.mul_assoc]

/-- Commutativity of the tubal $\star_M$-product. -/
theorem tubeStarM_comm {𝕜 : Type*} [CommRing 𝕜] {n₃ : ℕ}
    (M : Matrix (Fin n₃) (Fin n₃) 𝕜) (a b : Fin 1 → Fin 1 → Fin n₃ → 𝕜) :
    tubeStarM M a b = tubeStarM M b a := by
  rw [tubeStarM_def, tubeStarM_def]; congr 1; ext i j k; exact mul_comm _ _

/-- Associativity of the tubal $\star_M$-product when $M$ is a unit. -/
theorem tubeStarM_assoc {𝕜 : Type*} [CommRing 𝕜] {n₃ : ℕ}
    {M : Matrix (Fin n₃) (Fin n₃) 𝕜} (hM : IsUnit M)
    (a b c : Fin 1 → Fin 1 → Fin n₃ → 𝕜) :
    tubeStarM M (tubeStarM M a b) c = tubeStarM M a (tubeStarM M b c) := by
  rw [tubeStarM_eq_tube_tubalRep_mulVec M (tubeStarM M a b) c, tubalRep_tubeStarM hM,
    tubeStarM_eq_tube_tubalRep_mulVec M a (tubeStarM M b c),
    tubeStarM_eq_tube_tubalRep_mulVec M b c, vec_tube, Matrix.mulVec_mulVec]

/-- $\mathbf{e}_M$ is a left identity for $\star_M$ when $M$ is a unit. -/
theorem tubeStarM_tubeId_left {𝕜 : Type*} [CommRing 𝕜] {n₃ : ℕ}
    {M : Matrix (Fin n₃) (Fin n₃) 𝕜} (hM : IsUnit M)
    (a : Fin 1 → Fin 1 → Fin n₃ → 𝕜) : tubeStarM M (tubeId M) a = a := by
  rw [tubeStarM_eq_tube_tubalRep_mulVec, tubalRep_tubeId hM, Matrix.one_mulVec, tube_vec]

/-- $\mathbf{e}_M$ is a right identity for $\star_M$ when $M$ is a unit. -/
theorem tubeStarM_tubeId_right {𝕜 : Type*} [CommRing 𝕜] {n₃ : ℕ}
    {M : Matrix (Fin n₃) (Fin n₃) 𝕜} (hM : IsUnit M)
    (a : Fin 1 → Fin 1 → Fin n₃ → 𝕜) : tubeStarM M a (tubeId M) = a := by
  rw [tubeStarM_comm, tubeStarM_tubeId_left hM]

@[simp] theorem tubeStarM_zero_left {𝕜 : Type*} [CommRing 𝕜] {n₃ : ℕ}
    (M : Matrix (Fin n₃) (Fin n₃) 𝕜) (b : Fin 1 → Fin 1 → Fin n₃ → 𝕜) :
    tubeStarM M 0 b = 0 := by
  have h : hadamardTube 0 (mode3Prod b M) = 0 := by ext i j k; simp
  simp [tubeStarM_def, h]

@[simp] theorem tubeStarM_zero_right {𝕜 : Type*} [CommRing 𝕜] {n₃ : ℕ}
    (M : Matrix (Fin n₃) (Fin n₃) 𝕜) (a : Fin 1 → Fin 1 → Fin n₃ → 𝕜) :
    tubeStarM M a 0 = 0 := by
  rw [tubeStarM_comm, tubeStarM_zero_left]

theorem tubeStarM_add_left {𝕜 : Type*} [CommRing 𝕜] {n₃ : ℕ}
    (M : Matrix (Fin n₃) (Fin n₃) 𝕜) (a b c : Fin 1 → Fin 1 → Fin n₃ → 𝕜) :
    tubeStarM M (a + b) c = tubeStarM M a c + tubeStarM M b c := by
  have h : hadamardTube (mode3Prod a M + mode3Prod b M) (mode3Prod c M) =
      hadamardTube (mode3Prod a M) (mode3Prod c M) +
        hadamardTube (mode3Prod b M) (mode3Prod c M) := by ext i j k; simp [add_mul]
  simp [tubeStarM_def, h]

theorem tubeStarM_add_right {𝕜 : Type*} [CommRing 𝕜] {n₃ : ℕ}
    (M : Matrix (Fin n₃) (Fin n₃) 𝕜) (a b c : Fin 1 → Fin 1 → Fin n₃ → 𝕜) :
    tubeStarM M a (b + c) = tubeStarM M a b + tubeStarM M a c := by
  rw [tubeStarM_comm M a (b + c), tubeStarM_add_left, tubeStarM_comm M b a, tubeStarM_comm M c a]

theorem tubeStarM_smul_left {𝕜 : Type*} [CommRing 𝕜] {n₃ : ℕ} (r : 𝕜)
    (M : Matrix (Fin n₃) (Fin n₃) 𝕜) (a b : Fin 1 → Fin 1 → Fin n₃ → 𝕜) :
    tubeStarM M (r • a) b = r • tubeStarM M a b := by
  have h : hadamardTube (r • mode3Prod a M) (mode3Prod b M) =
      r • hadamardTube (mode3Prod a M) (mode3Prod b M) := by ext i j k; simp [mul_assoc]
  simp [tubeStarM_def, h]

theorem tubeStarM_smul_right {𝕜 : Type*} [CommRing 𝕜] {n₃ : ℕ} (r : 𝕜)
    (M : Matrix (Fin n₃) (Fin n₃) 𝕜) (a b : Fin 1 → Fin 1 → Fin n₃ → 𝕜) :
    tubeStarM M a (r • b) = r • tubeStarM M a b := by
  rw [tubeStarM_comm M a (r • b), tubeStarM_smul_left, tubeStarM_comm M b a]

/-- The $\mathbb{k}$-algebra $\mathbb{k}_M$ of tubes equipped with the $\star_M$-product for
an invertible transformation matrix $M \in \mathrm{GL}_{n_3}(\mathbb{k})$. -/
@[ext]
structure TubeAlg {𝕜 : Type*} [Semiring 𝕜] {n₃ : ℕ}
    (M : Matrix.GeneralLinearGroup (Fin n₃) 𝕜) where
  /-- Underlying tube tensor in $\mathbb{k}^{1 \times 1 \times n_3}$. -/
  toTube : Fin 1 → Fin 1 → Fin n₃ → 𝕜

section TubeAlgInstances

variable {𝕜 : Type*} [CommRing 𝕜] {n₃ : ℕ} (M : Matrix.GeneralLinearGroup (Fin n₃) 𝕜)

instance : Zero (TubeAlg M) := ⟨⟨0⟩⟩
noncomputable instance : One (TubeAlg M) := ⟨⟨tubeId (M : Matrix (Fin n₃) (Fin n₃) 𝕜)⟩⟩
instance : Add (TubeAlg M) := ⟨fun a b ↦ ⟨a.toTube + b.toTube⟩⟩
instance : Neg (TubeAlg M) := ⟨fun a ↦ ⟨-a.toTube⟩⟩
instance : Sub (TubeAlg M) := ⟨fun a b ↦ ⟨a.toTube - b.toTube⟩⟩
noncomputable instance : Mul (TubeAlg M) :=
  ⟨fun a b ↦ ⟨tubeStarM (M : Matrix (Fin n₃) (Fin n₃) 𝕜) a.toTube b.toTube⟩⟩
instance : SMul 𝕜 (TubeAlg M) := ⟨fun r a ↦ ⟨r • a.toTube⟩⟩

@[simp] theorem toTube_zero : (0 : TubeAlg M).toTube = 0 := rfl
@[simp] theorem toTube_one : (1 : TubeAlg M).toTube = tubeId (M : Matrix (Fin n₃) (Fin n₃) 𝕜) := rfl
@[simp] theorem toTube_add (a b : TubeAlg M) : (a + b).toTube = a.toTube + b.toTube := rfl
@[simp] theorem toTube_neg (a : TubeAlg M) : (-a).toTube = -a.toTube := rfl
@[simp] theorem toTube_sub (a b : TubeAlg M) : (a - b).toTube = a.toTube - b.toTube := rfl
@[simp] theorem toTube_mul (a b : TubeAlg M) :
    (a * b).toTube = tubeStarM (M : Matrix (Fin n₃) (Fin n₃) 𝕜) a.toTube b.toTube := rfl
@[simp] theorem toTube_smul (r : 𝕜) (a : TubeAlg M) : (r • a).toTube = r • a.toTube := rfl

/-- The commutative ring structure on $\mathbb{k}_M$ induced by $\star_M$. -/
noncomputable instance : CommRing (TubeAlg M) where
  add_assoc a b c := TubeAlg.ext (add_assoc a.toTube b.toTube c.toTube)
  zero_add a := TubeAlg.ext (zero_add a.toTube)
  add_zero a := TubeAlg.ext (add_zero a.toTube)
  nsmul n a := ⟨n • a.toTube⟩
  nsmul_zero a := TubeAlg.ext (zero_nsmul a.toTube)
  nsmul_succ n a := TubeAlg.ext (succ_nsmul a.toTube n)
  add_comm a b := TubeAlg.ext (add_comm a.toTube b.toTube)
  zsmul z a := ⟨z • a.toTube⟩
  zsmul_zero' a := TubeAlg.ext (zero_zsmul a.toTube)
  zsmul_succ' n a := TubeAlg.ext (by
    change ((n : ℤ) + 1) • a.toTube = (n : ℤ) • a.toTube + a.toTube; rw [add_zsmul, one_zsmul])
  zsmul_neg' n a := TubeAlg.ext (by
    change (Int.negSucc n) • a.toTube = -(((n + 1 : ℕ) : ℤ) • a.toTube)
    rw [Int.negSucc_eq, neg_zsmul, Nat.cast_add, Nat.cast_one])
  neg_add_cancel a := TubeAlg.ext (neg_add_cancel a.toTube)
  sub_eq_add_neg a b := TubeAlg.ext (sub_eq_add_neg a.toTube b.toTube)
  mul_assoc a b c := TubeAlg.ext (tubeStarM_assoc ⟨M, rfl⟩ a.toTube b.toTube c.toTube)
  one_mul a := TubeAlg.ext (tubeStarM_tubeId_left ⟨M, rfl⟩ a.toTube)
  mul_one a := TubeAlg.ext (tubeStarM_tubeId_right ⟨M, rfl⟩ a.toTube)
  zero_mul a := TubeAlg.ext (tubeStarM_zero_left (M : Matrix (Fin n₃) (Fin n₃) 𝕜) a.toTube)
  mul_zero a := TubeAlg.ext (tubeStarM_zero_right (M : Matrix (Fin n₃) (Fin n₃) 𝕜) a.toTube)
  left_distrib a b c :=
    TubeAlg.ext (tubeStarM_add_right (M : Matrix (Fin n₃) (Fin n₃) 𝕜) a.toTube b.toTube c.toTube)
  right_distrib a b c :=
    TubeAlg.ext (tubeStarM_add_left (M : Matrix (Fin n₃) (Fin n₃) 𝕜) a.toTube b.toTube c.toTube)
  mul_comm a b := TubeAlg.ext (tubeStarM_comm (M : Matrix (Fin n₃) (Fin n₃) 𝕜) a.toTube b.toTube)
  natCast n := ⟨(n : 𝕜) • tubeId (M : Matrix (Fin n₃) (Fin n₃) 𝕜)⟩
  natCast_zero := TubeAlg.ext (by simp)
  natCast_succ n := TubeAlg.ext (by change ((n + 1 : ℕ) : 𝕜) • _ = (n : 𝕜) • _ + _; simp [add_smul])
  intCast z := ⟨(z : 𝕜) • tubeId (M : Matrix (Fin n₃) (Fin n₃) 𝕜)⟩
  intCast_ofNat n := TubeAlg.ext (by
    change ((n : ℤ) : 𝕜) • tubeId _ = ((n : ℕ) : 𝕜) • tubeId _; rw [Int.cast_natCast])
  intCast_negSucc n := TubeAlg.ext (by
    change (Int.negSucc n : 𝕜) • tubeId _ = -(((n + 1 : ℕ) : 𝕜) • tubeId _)
    rw [Int.cast_negSucc, neg_smul, Nat.cast_add, Nat.cast_one])

/-- The $\mathbb{k}$-algebra structure on $\mathbb{k}_M$. -/
noncomputable instance : Algebra 𝕜 (TubeAlg M) where
  algebraMap :=
    { toFun := fun r ↦ ⟨r • tubeId (M : Matrix (Fin n₃) (Fin n₃) 𝕜)⟩
      map_one' := TubeAlg.ext (one_smul 𝕜 _)
      map_mul' := fun r s ↦ TubeAlg.ext (by
        rw [toTube_mul, tubeStarM_smul_left, tubeStarM_smul_right,
          tubeStarM_tubeId_left ⟨M, rfl⟩, smul_smul])
      map_zero' := TubeAlg.ext (zero_smul 𝕜 _)
      map_add' := fun r s ↦ TubeAlg.ext (add_smul r s _) }
  commutes' _ _ := mul_comm _ _
  smul_def' r a := TubeAlg.ext (by
    rw [toTube_smul, toTube_mul]
    exact (tubeStarM_smul_left r (M : Matrix (Fin n₃) (Fin n₃) 𝕜) _ a.toTube |>.trans
      (by rw [tubeStarM_tubeId_left ⟨M, rfl⟩])).symm)

@[simp] theorem toTube_algebraMap (r : 𝕜) :
    (algebraMap 𝕜 (TubeAlg M) r).toTube = r • tubeId (M : Matrix (Fin n₃) (Fin n₃) 𝕜) := rfl

end TubeAlgInstances

/-- Any $\mathbb{k}$-algebra $\mathbb{k}_M$ with $M \in \mathrm{GL}_{n_3}(\mathbb{k})$ is
isomorphic to $\mathbb{k}_I$ as a $\mathbb{k}$-algebra via the mode-3 transform
$\mathbf{a} \mapsto \mathbf{a} \times_3 M$. -/
noncomputable def tubeAlgEquivIdentity {𝕜 : Type*} [CommRing 𝕜] {n₃ : ℕ}
    (M : Matrix.GeneralLinearGroup (Fin n₃) 𝕜) :
    TubeAlg M ≃ₐ[𝕜] TubeAlg (1 : Matrix.GeneralLinearGroup (Fin n₃) 𝕜) where
  toFun a := ⟨mode3Prod a.toTube (M : Matrix (Fin n₃) (Fin n₃) 𝕜)⟩
  invFun b := ⟨mode3Prod b.toTube (M : Matrix (Fin n₃) (Fin n₃) 𝕜)⁻¹⟩
  left_inv a := TubeAlg.ext (mode3Prod_inv_cancel a.toTube
    (Matrix.nonsing_inv_mul _ (Matrix.isUnits_det_units M)))
  right_inv b := TubeAlg.ext (mode3Prod_inv_cancel b.toTube
    (Matrix.mul_nonsing_inv _ (Matrix.isUnits_det_units M)))
  map_mul' a b := by
    apply TubeAlg.ext
    have hM : (M : Matrix (Fin n₃) (Fin n₃) 𝕜) * (M : Matrix (Fin n₃) (Fin n₃) 𝕜)⁻¹ = 1 :=
      Matrix.mul_nonsing_inv _ (Matrix.isUnits_det_units M)
    simp only [toTube_mul, tubeStarM_def]
    rw [mode3Prod_inv_cancel _ hM]
    simp only [Matrix.GeneralLinearGroup.coe_one, inv_one, mode3Prod_one]
  map_add' a b := TubeAlg.ext (mode3Prod_add a.toTube b.toTube _)
  commutes' r := by
    apply TubeAlg.ext
    have hM : (M : Matrix (Fin n₃) (Fin n₃) 𝕜) * (M : Matrix (Fin n₃) (Fin n₃) 𝕜)⁻¹ = 1 :=
      Matrix.mul_nonsing_inv _ (Matrix.isUnits_det_units M)
    simp only [toTube_algebraMap, mode3Prod_smul, tubeId_def, mode3Prod_tube,
      Matrix.mulVec_mulVec, hM, Matrix.one_mulVec, Matrix.GeneralLinearGroup.coe_one, inv_one]

@[simp, grind =] theorem tubeAlgEquivIdentity_apply {𝕜 : Type*} [CommRing 𝕜] {n₃ : ℕ}
    (M : Matrix.GeneralLinearGroup (Fin n₃) 𝕜) (a : TubeAlg M) :
    (tubeAlgEquivIdentity M a).toTube = mode3Prod a.toTube (M : Matrix (Fin n₃) (Fin n₃) 𝕜) :=
  rfl

@[simp, grind =] theorem tubeAlgEquivIdentity_symm_apply {𝕜 : Type*} [CommRing 𝕜] {n₃ : ℕ}
    (M : Matrix.GeneralLinearGroup (Fin n₃) 𝕜)
    (b : TubeAlg (1 : Matrix.GeneralLinearGroup (Fin n₃) 𝕜)) :
    ((tubeAlgEquivIdentity M).symm b).toTube =
      mode3Prod b.toTube (M : Matrix (Fin n₃) (Fin n₃) 𝕜)⁻¹ := rfl

/-- An element $\mathbf{a} \in \mathbb{R}_M$ is a square iff its transform-domain vector
$M\,\mathrm{vec}(\mathbf{a})$ is entrywise nonnegative. -/
theorem isSquare_tubeAlg_iff {n₃ : ℕ} (M : Matrix.GeneralLinearGroup (Fin n₃) ℝ)
    (a : TubeAlg M) :
    IsSquare a ↔ ∀ k : Fin n₃, 0 ≤ ((M : Matrix (Fin n₃) (Fin n₃) ℝ) *ᵥ vec a.toTube) k := by
  let e := tubeAlgEquivIdentity M
  constructor
  · rintro ⟨b, rfl⟩ k
    have h1 : ((M : Matrix (Fin n₃) (Fin n₃) ℝ) *ᵥ vec (b * b).toTube) k =
        vec (e (b * b)).toTube k := rfl
    rw [h1, map_mul]
    simp only [toTube_mul, tubeStarM_def, Matrix.GeneralLinearGroup.coe_one, inv_one,
      mode3Prod_one, vec_hadamardTube, Pi.mul_apply]
    exact mul_self_nonneg _
  · intro h
    let y : Fin n₃ → ℝ := fun k ↦ Real.sqrt (((M : Matrix (Fin n₃) (Fin n₃) ℝ) *ᵥ vec a.toTube) k)
    refine ⟨e.symm ⟨tube y⟩, e.injective ?_⟩
    apply TubeAlg.ext
    rw [map_mul, e.apply_symm_apply]
    ext i j k
    simp only [e, toTube_mul, tubeStarM_def, Matrix.GeneralLinearGroup.coe_one, inv_one,
      mode3Prod_one, hadamardTube_apply, tube_apply, tubeAlgEquivIdentity_apply, mode3Prod_apply,
      Matrix.one_mulVec]
    rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
    exact (Real.mul_self_sqrt (h k)).symm

end TubalAlgebra

/-! ### 5. $t$-Product via DFT and Circulant Downshift -/

section TProduct

/-- The unnormalized discrete Fourier transform matrix $F \in \mathbb{C}^{n_3 \times n_3}$
with entries $F_{j,k} = \exp(2\pi i j k / n_3)$. -/
noncomputable def dftMatrix (n₃ : ℕ) : Matrix (Fin n₃) (Fin n₃) ℂ :=
  Matrix.of fun (j k : Fin n₃) ↦
    Complex.exp (2 * Real.pi * Complex.I * (((j : ℕ) : ℂ) * ((k : ℕ) : ℂ)) / (n₃ : ℂ))

theorem dftMatrix_def (n₃ : ℕ) :
    dftMatrix n₃ = Matrix.of fun (j k : Fin n₃) ↦
      Complex.exp (2 * Real.pi * Complex.I * (((j : ℕ) : ℂ) * ((k : ℕ) : ℂ)) / (n₃ : ℂ)) :=
  rfl

@[simp, grind =] theorem dftMatrix_apply (n₃ : ℕ) (j k : Fin n₃) :
    dftMatrix n₃ j k =
      Complex.exp (2 * Real.pi * Complex.I * (((j : ℕ) : ℂ) * ((k : ℕ) : ℂ)) / (n₃ : ℂ)) :=
  rfl

/-- The circulant downshift matrix $Z \in \mathbb{k}^{n_3 \times n_3}$ sending basis vector
$e_j$ to $e_{(j+1) \bmod n_3}$. -/
def downshiftMatrix (𝕜 : Type*) [Semiring 𝕜] (n₃ : ℕ) : Matrix (Fin n₃) (Fin n₃) 𝕜 :=
  Matrix.of fun (i j : Fin n₃) ↦ if (i : ℕ) = ((j : ℕ) + 1) % n₃ then 1 else 0

theorem downshiftMatrix_def (𝕜 : Type*) [Semiring 𝕜] (n₃ : ℕ) :
    downshiftMatrix 𝕜 n₃ =
      Matrix.of fun (i j : Fin n₃) ↦ if (i : ℕ) = ((j : ℕ) + 1) % n₃ then 1 else 0 := rfl

@[simp, grind =] theorem downshiftMatrix_apply (𝕜 : Type*) [Semiring 𝕜] (n₃ : ℕ)
    (i j : Fin n₃) :
    downshiftMatrix 𝕜 n₃ i j = if (i : ℕ) = ((j : ℕ) + 1) % n₃ then 1 else 0 := rfl

theorem downshiftMatrix_apply_eq_ite (𝕜 : Type*) [Semiring 𝕜] {n₃ : ℕ} [NeZero n₃]
    (i j : Fin n₃) : downshiftMatrix 𝕜 n₃ i j = if i = j + 1 then 1 else 0 := by
  have hiff : (i : ℕ) = ((j : ℕ) + 1) % n₃ ↔ i = j + 1 := by
    rw [Fin.ext_iff, Fin.val_add, Fin.val_one', Nat.add_mod_mod]
  simp only [downshiftMatrix_apply, hiff]

private lemma sum_dft_exp {n₃ : ℕ} [NeZero n₃] (m : ℤ) :
    ∑ k : Fin n₃, Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (k : ℂ) / (n₃ : ℂ)) =
      if (n₃ : ℤ) ∣ m then (n₃ : ℂ) else 0 := by
  let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) / (n₃ : ℂ))
  have hn_ne : (n₃ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n₃)
  have hterm : ∀ k : Fin n₃,
      Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (k : ℂ) / (n₃ : ℂ)) = ζ ^ (k : ℕ) := by
    intro k; rw [← Complex.exp_nat_mul]; congr 1; ring
  simp_rw [hterm, Fin.sum_univ_eq_sum_range]
  have hζ_pow : ζ ^ n₃ = 1 := by
    dsimp [ζ]
    rw [← Complex.exp_nat_mul]
    have hexp : (n₃ : ℂ) * (2 * Real.pi * Complex.I * (m : ℂ) / (n₃ : ℂ)) =
        (m : ℂ) * (2 * Real.pi * Complex.I) := by field_simp [hn_ne]
    rw [hexp, Complex.exp_int_mul, Complex.exp_two_pi_mul_I, one_zpow]
  have hζ_one : ζ = 1 ↔ (n₃ : ℤ) ∣ m := by
    dsimp [ζ]; rw [Complex.exp_eq_one_iff]
    constructor
    · rintro ⟨t, ht⟩
      have hpi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, Complex.I_ne_zero]
      have h1 : (2 * Real.pi * Complex.I) * (m : ℂ) / (n₃ : ℂ) =
          (2 * Real.pi * Complex.I) * (t : ℂ) := by linear_combination ht
      have h2 : (m : ℂ) / (n₃ : ℂ) = (t : ℂ) :=
        mul_left_cancel₀ hpi (by simpa [mul_div_assoc] using h1)
      have hmul : (m : ℂ) = (n₃ : ℂ) * (t : ℂ) := by rw [(div_eq_iff hn_ne).mp h2, mul_comm]
      exact ⟨t, by exact_mod_cast hmul⟩
    · rintro ⟨t, rfl⟩; exact ⟨t, by push_cast; field_simp [hn_ne]⟩
  by_cases hdvd : (n₃ : ℤ) ∣ m
  · simp [hdvd, hζ_one.mpr hdvd]
  · have hζne : ζ ≠ 1 := fun h ↦ hdvd (hζ_one.mp h)
    rw [ite_eq_right hdvd, geom_sum_eq hζne, hζ_pow, sub_self, zero_div]

private lemma star_dft_entry (n₃ : ℕ) (j k : Fin n₃) :
    star (dftMatrix n₃ j k) =
      Complex.exp (-2 * Real.pi * Complex.I * (((j : ℕ) : ℂ) * ((k : ℕ) : ℂ)) / (n₃ : ℂ)) := by
  change starRingEnd ℂ _ = _
  rw [dftMatrix_apply, ← Complex.exp_conj]
  congr 1; simp [map_div₀, map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I]

private lemma int_dvd_sub_fin_iff {n₃ : ℕ} [NeZero n₃] (i j : Fin n₃) :
    (n₃ : ℤ) ∣ ((i : ℤ) - (j : ℤ)) ↔ i = j := by
  constructor
  · intro ⟨t, ht⟩
    have hn : (0 : ℤ) < n₃ := Int.natCast_pos.mpr (NeZero.pos n₃)
    have ht0 : t = 0 := by
      rcases lt_trichotomy t 0 with hlt | rfl | hgt
      · have : (n₃ : ℤ) * t ≤ -n₃ := by nlinarith
        omega
      · rfl
      · have : (n₃ : ℤ) ≤ n₃ * t := by nlinarith
        omega
    have hij : (i : ℤ) = j := by rw [ht0, mul_zero] at ht; omega
    exact Fin.ext (by exact_mod_cast hij)
  · rintro rfl; simp

/-- Orthogonality of rows of the DFT matrix: $F F^H = n_3 I_{n_3}$. -/
theorem dftMatrix_mul_conjTranspose (n₃ : ℕ) [NeZero n₃] :
    dftMatrix n₃ * (dftMatrix n₃)ᴴ = (n₃ : ℂ) • 1 := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.smul_apply, Matrix.one_apply,
    smul_eq_mul, mul_ite, mul_one, mul_zero]
  have hsum : ∑ k : Fin n₃, dftMatrix n₃ i k * star (dftMatrix n₃ j k) =
      ∑ k : Fin n₃, Complex.exp
        (2 * Real.pi * Complex.I * (((i : ℤ) - (j : ℤ) : ℤ) : ℂ) * (k : ℂ) / (n₃ : ℂ)) := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [dftMatrix_apply, star_dft_entry, ← Complex.exp_add]; congr 1; push_cast; ring
  simp only [hsum, sum_dft_exp, int_dvd_sub_fin_iff]

/-- Orthogonality of columns of the DFT matrix: $F^H F = n_3 I_{n_3}$. -/
theorem conjTranspose_mul_dftMatrix (n₃ : ℕ) [NeZero n₃] :
    (dftMatrix n₃)ᴴ * dftMatrix n₃ = (n₃ : ℂ) • 1 := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.smul_apply, Matrix.one_apply,
    smul_eq_mul, mul_ite, mul_one, mul_zero]
  have hsum : ∑ k : Fin n₃, star (dftMatrix n₃ k i) * dftMatrix n₃ k j =
      ∑ k : Fin n₃, Complex.exp
        (2 * Real.pi * Complex.I * (((j : ℤ) - (i : ℤ) : ℤ) : ℂ) * (k : ℂ) / (n₃ : ℂ)) := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [star_dft_entry, dftMatrix_apply, ← Complex.exp_add]; congr 1; push_cast; ring
  simp only [hsum, sum_dft_exp, int_dvd_sub_fin_iff, eq_comm]

/-- The DFT matrix $F \in \mathbb{C}^{n_3 \times n_3}$ is invertible whenever $n_3 \ne 0$. -/
theorem isUnit_dftMatrix (n₃ : ℕ) [NeZero n₃] : IsUnit (dftMatrix n₃) := by
  have hn_ne : (n₃ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n₃)
  refine ⟨⟨dftMatrix n₃, (n₃ : ℂ)⁻¹ • (dftMatrix n₃)ᴴ, ?_, ?_⟩, rfl⟩
  · rw [Matrix.mul_smul, dftMatrix_mul_conjTranspose, smul_smul, inv_mul_cancel₀ hn_ne, one_smul]
  · rw [Matrix.smul_mul, conjTranspose_mul_dftMatrix, smul_smul, inv_mul_cancel₀ hn_ne, one_smul]

/-- Explicit inverse of the unnormalized DFT matrix: $F^{-1} = n_3^{-1} F^H$. -/
theorem inv_dftMatrix (n₃ : ℕ) [NeZero n₃] :
    (dftMatrix n₃)⁻¹ = (n₃ : ℂ)⁻¹ • (dftMatrix n₃)ᴴ := by
  have hn_ne : (n₃ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n₃)
  refine Matrix.inv_eq_left_inv ?_
  rw [Matrix.smul_mul, conjTranspose_mul_dftMatrix, smul_smul, inv_mul_cancel₀ hn_ne, one_smul]

private lemma downshiftMatrix_pow_apply (𝕜 : Type*) [Semiring 𝕜] {n₃ : ℕ} [NeZero n₃]
    (m : ℕ) (i j : Fin n₃) :
    (downshiftMatrix 𝕜 n₃ ^ m) i j = if (i : ℕ) = ((j : ℕ) + m) % n₃ then 1 else 0 := by
  induction m generalizing i j with
  | zero => simp [pow_zero, Matrix.one_apply, Nat.mod_eq_of_lt j.2, Fin.ext_iff]
  | succ m ih =>
    rw [pow_succ, Matrix.mul_apply]
    let k₀ : Fin n₃ := ⟨((j : ℕ) + 1) % n₃, Nat.mod_lt _ (NeZero.pos n₃)⟩
    have hk₀ : ∀ k : Fin n₃, (k : ℕ) = ((j : ℕ) + 1) % n₃ ↔ k = k₀ := fun k ↦ by rw [Fin.ext_iff]
    rw [Finset.sum_eq_single k₀]
    · simp only [ih i k₀, downshiftMatrix_apply, show (k₀ : ℕ) = ((j : ℕ) + 1) % n₃ from rfl,
        ite_true, mul_one, Nat.mod_add_mod, Nat.add_assoc, Nat.add_comm 1 m]
    · intro k _ hk
      have hne : (k : ℕ) ≠ ((j : ℕ) + 1) % n₃ := fun h ↦ hk ((hk₀ k).mp h)
      simp [hne]
    · intro hk; exact False.elim (hk (Finset.mem_univ k₀))

/-- The $n_3$-th power of the $n_3 \times n_3$ circulant downshift matrix is the identity. -/
theorem downshiftMatrix_pow_self (𝕜 : Type*) [Semiring 𝕜] (n₃ : ℕ) [NeZero n₃] :
    downshiftMatrix 𝕜 n₃ ^ n₃ = 1 := by
  ext i j
  simp [downshiftMatrix_pow_apply, Nat.add_mod_right, Nat.mod_eq_of_lt j.2, Matrix.one_apply,
    Fin.ext_iff]

private lemma int_dvd_add_sub_fin_iff {n₃ : ℕ} [NeZero n₃] (s c r : Fin n₃) :
    (n₃ : ℤ) ∣ ((s : ℤ) + (c : ℤ) - (r : ℤ)) ↔ s = r - c := by
  have h1 : (n₃ : ℤ) ∣ ((s : ℤ) + (c : ℤ) - (r : ℤ)) ↔
      (r : ℤ) ≡ ((s : ℤ) + (c : ℤ)) [ZMOD (n₃ : ℤ)] := Int.modEq_iff_dvd.symm
  have h2 : (r : ℤ) ≡ ((s : ℤ) + (c : ℤ)) [ZMOD (n₃ : ℤ)] ↔
      (r : ℕ) ≡ ((s : ℕ) + (c : ℕ)) [MOD n₃] := by
    rw [← Int.natCast_modEq_iff]; push_cast; rfl
  rw [h1, h2, Nat.ModEq, Nat.mod_eq_of_lt r.2]
  constructor
  · intro h; exact eq_sub_of_add_eq (Fin.ext (by simpa [Fin.val_add] using h)).symm
  · rintro rfl; rw [← Fin.val_add]; exact (congrArg Fin.val (sub_add_cancel r c)).symm

/-- For the DFT matrix $F$, the matrix representative
$F^{-1}\mathrm{diag}(F\,\mathrm{vec}(\mathbf{a}))F$ is the circulant matrix generated by
$\mathrm{vec}(\mathbf{a})$. -/
theorem tubalRep_dftMatrix {n₃ : ℕ} [NeZero n₃] (a : Fin 1 → Fin 1 → Fin n₃ → ℂ) :
    tubalRep (dftMatrix n₃) a = Matrix.circulant (vec a) := by
  have hn_ne : (n₃ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n₃)
  ext r c
  rw [tubalRep_def, inv_dftMatrix, Matrix.mul_assoc, Matrix.smul_mul, Matrix.smul_apply,
    Matrix.mul_apply, Matrix.circulant_apply, smul_eq_mul]
  have hdiag_mul : ∀ j : Fin n₃,
      (Matrix.diagonal (dftMatrix n₃ *ᵥ vec a) * dftMatrix n₃) j c =
        (∑ s : Fin n₃, dftMatrix n₃ j s * vec a s) * dftMatrix n₃ j c := by
    intro j; simp [Matrix.diagonal_mul, Matrix.mulVec, dotProduct]
  simp_rw [hdiag_mul, Matrix.conjTranspose_apply]
  have hswap : (n₃ : ℂ)⁻¹ *
      ∑ j : Fin n₃, star (dftMatrix n₃ j r) *
        ((∑ s : Fin n₃, dftMatrix n₃ j s * vec a s) * dftMatrix n₃ j c) =
      ∑ s : Fin n₃, vec a s * ((n₃ : ℂ)⁻¹ * ∑ j : Fin n₃,
        Complex.exp (2 * Real.pi * Complex.I *
          (((s : ℤ) + (c : ℤ) - (r : ℤ) : ℤ) : ℂ) * (j : ℂ) / (n₃ : ℂ))) := by
    trans ∑ j : Fin n₃, ∑ s : Fin n₃,
        (n₃ : ℂ)⁻¹ * (star (dftMatrix n₃ j r) * (dftMatrix n₃ j s * vec a s * dftMatrix n₃ j c))
    · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.sum_mul, Finset.mul_sum, Finset.mul_sum]
    · rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [star_dft_entry, dftMatrix_apply, dftMatrix_apply]
      have hprod :
          Complex.exp (-2 * Real.pi * Complex.I * (((j : ℕ) : ℂ) * ((r : ℕ) : ℂ)) / (n₃ : ℂ)) *
            Complex.exp (2 * Real.pi * Complex.I * (((j : ℕ) : ℂ) * ((s : ℕ) : ℂ)) / (n₃ : ℂ)) *
            Complex.exp (2 * Real.pi * Complex.I * (((j : ℕ) : ℂ) * ((c : ℕ) : ℂ)) / (n₃ : ℂ)) =
          Complex.exp (2 * Real.pi * Complex.I *
            (((s : ℤ) + (c : ℤ) - (r : ℤ) : ℤ) : ℂ) * (j : ℂ) / (n₃ : ℂ)) := by
        rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; push_cast; ring
      calc (n₃ : ℂ)⁻¹ *
            (Complex.exp (-2 * Real.pi * Complex.I *
                (((j : ℕ) : ℂ) * ((r : ℕ) : ℂ)) / (n₃ : ℂ)) *
              (Complex.exp (2 * Real.pi * Complex.I *
                  (((j : ℕ) : ℂ) * ((s : ℕ) : ℂ)) / (n₃ : ℂ)) * vec a s *
                Complex.exp (2 * Real.pi * Complex.I *
                  (((j : ℕ) : ℂ) * ((c : ℕ) : ℂ)) / (n₃ : ℂ))))
          = vec a s * ((n₃ : ℂ)⁻¹ *
              (Complex.exp (-2 * Real.pi * Complex.I *
                  (((j : ℕ) : ℂ) * ((r : ℕ) : ℂ)) / (n₃ : ℂ)) *
                Complex.exp (2 * Real.pi * Complex.I *
                  (((j : ℕ) : ℂ) * ((s : ℕ) : ℂ)) / (n₃ : ℂ)) *
                Complex.exp (2 * Real.pi * Complex.I *
                  (((j : ℕ) : ℂ) * ((c : ℕ) : ℂ)) / (n₃ : ℂ)))) := by ring
        _ = vec a s * ((n₃ : ℂ)⁻¹ * Complex.exp (2 * Real.pi * Complex.I *
              (((s : ℤ) + (c : ℤ) - (r : ℤ) : ℤ) : ℂ) * (j : ℂ) / (n₃ : ℂ))) := by
            rw [hprod]
  rw [hswap, Finset.sum_eq_single (r - c)]
  · rw [sum_dft_exp, ite_eq_left ((int_dvd_add_sub_fin_iff (r - c) c r).mpr rfl),
      inv_mul_cancel₀ hn_ne, mul_one]
  · intro s _ hs
    rw [sum_dft_exp, ite_eq_right (mt (int_dvd_add_sub_fin_iff s c r).mp hs), mul_zero, mul_zero]
  · intro hrc; exact False.elim (hrc (Finset.mem_univ (r - c)))

/-- Expansion of any circulant matrix in powers of the circulant downshift matrix:
$\mathrm{circ}(v) = \sum_{i=0}^{n_3-1} v_i Z^i$. -/
theorem circulant_eq_sum_downshiftMatrix {𝕜 : Type*} [Semiring 𝕜] {n₃ : ℕ} [NeZero n₃]
    (v : Fin n₃ → 𝕜) :
    Matrix.circulant v = ∑ i : Fin n₃, v i • downshiftMatrix 𝕜 n₃ ^ (i : ℕ) := by
  ext r c
  simp only [Matrix.circulant_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    downshiftMatrix_pow_apply]
  have hiff : ∀ i : Fin n₃, (r : ℕ) = ((c : ℕ) + (i : ℕ)) % n₃ ↔ i = r - c := fun i ↦ by
    have h1 : ((c : ℕ) + (i : ℕ)) % n₃ = (c + i : Fin n₃).1 := (Fin.val_add c i).symm
    rw [h1, ← Fin.ext_iff, eq_comm]
    exact ⟨fun h ↦ eq_sub_of_add_eq' h, fun h ↦ by subst h; exact add_sub_cancel c r⟩
  symm
  rw [Finset.sum_eq_single (r - c)]
  · rw [ite_eq_left ((hiff (r - c)).mpr rfl), mul_one]
  · intro i _ hi; rw [ite_eq_right (mt (hiff i).mp hi), mul_zero]
  · intro hrc; exact False.elim (hrc (Finset.mem_univ (r - c)))

end TProduct

end Papers.arxiv_2507_12729
