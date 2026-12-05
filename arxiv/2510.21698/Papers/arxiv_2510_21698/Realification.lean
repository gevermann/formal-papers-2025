module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Bienstock, Matias Villagra,
   "Advanced Cutting-Plane Algorithms for ACOPF", arXiv:2510.21698 (v1),
   https://arxiv.org/abs/2510.21698v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Conic.HermitianSemidefinite
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.UnitaryGroup
public import TauCeti.Analysis.Matrix.Realify
public import TauCeti.LinearAlgebra.Matrix.Realify

import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# Hermitian Matrix Realification, PSD Equivalence, and Rank Doubling

Realification theory for complex Hermitian matrices and semidefinite programming relaxations of
Alternating Current Optimal Power Flow (ACOPF), formalizing the realification section (Section II-B,
paragraph `SDP-CR`) and the Appendix of Bienstock and Villagra (`arXiv:2510.21698v1`).

Given a bus index type `B`, a complex matrix `X : Matrix B B ℂ` realifies via `TauCeti`'s
canonical `Matrix.realify` to the `2 × 2` block matrix `X.realify : Matrix (B ⊕ B) (B ⊕ B) ℝ` with
blocks `reMat X`, `-imMat X`, `imMat X`, and `reMat X`. Restricting to Hermitian matrices yields an
`ℝ`-linear isomorphism `realifyHermEquiv B` between `Matrix.HermFrobenius B` ($\mathbb{H}^n$) and
the real block-symmetric submodule `blockRealifiedSubmodule B` ($\mathbb{B}^{2n}$), preserving
positive semidefiniteness while doubling matrix rank over `ℝ`. Consequently, no rank-one complex
matrix realification `X.realify` is orthogonally conjugate to any rank-one real matrix `W`.

## Main declarations

- `Papers.arxiv_2510_21698.im_star_dotProduct_mulVec_eq_zero`,
  `Papers.arxiv_2510_21698.ofReal_re_star_dotProduct_mulVec`,
  `Papers.arxiv_2510_21698.isHermitian_iff_forall_im_star_dotProduct_mulVec_eq_zero`,
  `Papers.arxiv_2510_21698.exists_nonHermitian_im_star_dotProduct_mulVec_ne_zero`:
  real-valuedness of complex Hermitian quadratic forms $u \mapsto u^* X u$, sharp equivalence with
  Hermitianness, and explicit non-Hermitian `2 × 2` counterexample.
- `Papers.arxiv_2510_21698.reMat`, `Papers.arxiv_2510_21698.imMat`: entrywise real and
  imaginary part matrices used to characterize the blocks of `Matrix.realify X`.
- `Papers.arxiv_2510_21698.IsBlockRealified`,
  `Papers.arxiv_2510_21698.blockRealifiedSubmodule`,
  `Papers.arxiv_2510_21698.realifyHermEquiv`,
  `Papers.arxiv_2510_21698.vecRealifyEquiv`: the subspace $\mathbb{B}^{2n}$, the `ℝ`-linear
  bijection $L : \mathbb{H}^n \xrightarrow{\sim} \mathbb{B}^{2n}$, and vector realification
  intertwining `mulVec` and Hermitian quadratic forms.
- `Papers.arxiv_2510_21698.posSemidef_iff_posSemidef_realify`,
  `Papers.arxiv_2510_21698.posSemidef_realify_iff`: positive semidefiniteness preservation
  $X \succeq 0 \iff X.\mathrm{realify} \succeq 0$ for arbitrary index types `B`.
- `Papers.arxiv_2510_21698.finrank_ker_realify`,
  `Papers.arxiv_2510_21698.rank_realify`,
  `Papers.arxiv_2510_21698.not_exists_orthogonal_conj_realify_of_rank_one`,
  `Papers.arxiv_2510_21698.not_exists_orthogonal_transpose_conj_realify_of_rank_one`,
  `Papers.arxiv_2510_21698.realifyFin`, `Papers.arxiv_2510_21698.rank_realifyFin`,
  `Papers.arxiv_2510_21698.not_exists_orthogonal_conj_realifyFin_of_rank_one`: nullspace and
  rank doubling $\dim_{\mathbb{R}} \ker X.\mathrm{realify} = 2\,\dim_{\mathbb{C}} \ker X$,
  $\mathrm{rank}\,X.\mathrm{realify} = 2\,\mathrm{rank}\,X$, and orthogonal non-conjugacy to
  rank-one real matrices on both `B ⊕ B` and `Fin (2 * n)`.

## Source correspondence

- Section II-B (`pscc2026.tex:605-622`): `reMat`, `imMat`, `Matrix.realify`, `IsBlockRealified`,
  `blockRealifiedSubmodule`, `realifyHermEquiv`, `vecRealifyEquiv`.
- Lemma II.2 (`\label{quadraticform_realvalued}`, `pscc2026.tex:624-626`):
  `im_star_dotProduct_mulVec_eq_zero`, `ofReal_re_star_dotProduct_mulVec`,
  `isHermitian_iff_forall_im_star_dotProduct_mulVec_eq_zero`,
  `exists_nonHermitian_im_star_dotProduct_mulVec_ne_zero`.
- Lemma II.3 (`\label{realification_psd}`, `pscc2026.tex:631-633`):
  `posSemidef_iff_posSemidef_realify`, `posSemidef_realify_iff`, `posSemidef_realifyFin_iff`.
- Section III (`pscc2026.tex:688`) and Appendix Proposition & Lemma
  (`\label{appendix:W_and_L(X)}`, `pscc2026.tex:1167-1200`): `finrank_ker_realify`, `rank_realify`,
  `not_exists_orthogonal_conj_realify_of_rank_one`,
  `not_exists_orthogonal_transpose_conj_realify_of_rank_one`, `rank_realifyFin`,
  `not_exists_orthogonal_conj_realifyFin_of_rank_one`.

## Formalization notes

In `arXiv:2510.21698v1`, Lemma II.2 (`\label{quadraticform_realvalued}`, `pscc2026.tex:625`) writes
"Let $X \in \mathbb{C}^n$" where $X \in \mathbb{H}^n \subseteq \mathbb{C}^{n \times n}$ (a complex
Hermitian matrix, matching the surrounding paragraph `pscc2026.tex:605-619`) is intended. For a
non-Hermitian complex matrix $X \in \mathbb{C}^{n \times n}$, the sesquilinear quadratic form
$u \mapsto u^* X u$ need not be real-valued
(`exists_nonHermitian_im_star_dotProduct_mulVec_ne_zero`); in fact $X$ is Hermitian if and only if
$\mathrm{Im}(u^* X u) = 0$ for all $u \in \mathbb{C}^n$
(`isHermitian_iff_forall_im_star_dotProduct_mulVec_eq_zero`).
-/

@[expose] public section

namespace Papers.arxiv_2510_21698

open scoped Matrix ComplexConjugate ComplexOrder

/-! ### Hermitian quadratic forms and real-valuedness -/

private lemma star_dotProduct_mulVec_single {B : Type*} [Fintype B] [DecidableEq B]
    (X : Matrix B B ℂ) (k m : B) (a b : ℂ) :
    star (Pi.single k a) ⬝ᵥ (X *ᵥ Pi.single m b) = star a * (X k m * b) := by
  have hs : star (Pi.single k a : B → ℂ) = Pi.single k (star a) := by
    ext i
    by_cases h : i = k
    · subst h; simp
    · simp [h]
  rw [hs, single_dotProduct, Matrix.mulVec, dotProduct_single]

/-- For a complex Hermitian matrix `X`, the quadratic form value `u* X u` has zero imaginary
part for every vector `u : B → ℂ`. -/
theorem im_star_dotProduct_mulVec_eq_zero {B : Type*} [Fintype B] {X : Matrix B B ℂ}
    (hX : X.IsHermitian) (u : B → ℂ) :
    (star u ⬝ᵥ (X *ᵥ u)).im = 0 := by
  have hconj : conj (star u ⬝ᵥ (X *ᵥ u)) = star u ⬝ᵥ (X *ᵥ u) := by
    simpa [RCLike.star_def] using hX.star_dotProduct_mulVec_comm u u
  exact Complex.conj_eq_iff_im.mp hconj

/-- For a complex Hermitian matrix `X`, `u* X u` equals the complex coercion of its real part. -/
theorem ofReal_re_star_dotProduct_mulVec {B : Type*} [Fintype B] {X : Matrix B B ℂ}
    (hX : X.IsHermitian) (u : B → ℂ) :
    (((star u ⬝ᵥ (X *ᵥ u)).re : ℝ) : ℂ) = star u ⬝ᵥ (X *ᵥ u) :=
  Complex.ext rfl (by simp [im_star_dotProduct_mulVec_eq_zero hX u])

/-- A complex square matrix `X` is Hermitian if and only if the quadratic form `u ↦ u* X u` has
zero imaginary part for all `u : B → ℂ`. -/
theorem isHermitian_iff_forall_im_star_dotProduct_mulVec_eq_zero
    {B : Type*} [Fintype B] {X : Matrix B B ℂ} :
    X.IsHermitian ↔ ∀ u : B → ℂ, (star u ⬝ᵥ (X *ᵥ u)).im = 0 := by
  refine ⟨fun hX u ↦ im_star_dotProduct_mulVec_eq_zero hX u, fun h ↦ ?_⟩
  classical
  have hdiag : ∀ k : B, (X k k).im = 0 := fun k ↦ by
    have hk := h (Pi.single k 1)
    rwa [star_dotProduct_mulVec_single, star_one, one_mul, mul_one] at hk
  ext k m
  simp only [Matrix.conjTranspose_apply, RCLike.star_def]
  have h1 := h (Pi.single k 1 + Pi.single m 1)
  rw [star_add, Matrix.mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add,
    star_dotProduct_mulVec_single, star_dotProduct_mulVec_single,
    star_dotProduct_mulVec_single, star_dotProduct_mulVec_single] at h1
  simp only [star_one, one_mul, mul_one, Complex.add_im, hdiag] at h1
  have hI := h (Pi.single k 1 + Pi.single m Complex.I)
  rw [star_add, Matrix.mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add,
    star_dotProduct_mulVec_single, star_dotProduct_mulVec_single,
    star_dotProduct_mulVec_single, star_dotProduct_mulVec_single] at hI
  have hII : star (Complex.I : ℂ) * (X m m * Complex.I) = X m m := by
    rw [RCLike.star_def, Complex.conj_I]
    calc (-Complex.I) * (X m m * Complex.I) = -(Complex.I * Complex.I) * X m m := by ring
      _ = X m m := by simp
  rw [star_one, one_mul, one_mul, mul_one, mul_one, hII] at hI
  simp only [RCLike.star_def, Complex.conj_I, Complex.add_im, hdiag, Complex.mul_im,
    Complex.I_re, Complex.I_im, Complex.neg_re, Complex.neg_im] at hI
  apply Complex.ext
  · simp only [Complex.conj_re]; linarith
  · simp only [Complex.conj_im]; linarith

/-- Explicit `2 × 2` complex non-Hermitian matrix whose quadratic form `u ↦ u* X u` takes a
non-real value at `u = ![1, 0]`. -/
theorem exists_nonHermitian_im_star_dotProduct_mulVec_ne_zero :
    ∃ (X : Matrix (Fin 2) (Fin 2) ℂ) (u : Fin 2 → ℂ), (star u ⬝ᵥ (X *ᵥ u)).im ≠ 0 := by
  refine ⟨!![Complex.I, 0; 0, 0], ![1, 0], ?_⟩
  simp [dotProduct, Matrix.mulVec]

/-! ### Entrywise real and imaginary part matrices -/

/-- Entrywise real part matrix $\mathrm{Re}\,X \in \mathbb{R}^{B \times B}$ of
`X : Matrix B B ℂ`. -/
def reMat {B : Type*} (X : Matrix B B ℂ) : Matrix B B ℝ :=
  fun k m ↦ (X k m).re

lemma reMat_def {B : Type*} (X : Matrix B B ℂ) : reMat X = fun k m ↦ (X k m).re := rfl

@[simp, grind =]
lemma reMat_apply {B : Type*} (X : Matrix B B ℂ) (k m : B) : reMat X k m = (X k m).re := rfl

@[simp, grind =]
lemma reMat_zero {B : Type*} : reMat (0 : Matrix B B ℂ) = 0 := by
  ext k m; simp

@[simp, grind =]
lemma reMat_add {B : Type*} (X Y : Matrix B B ℂ) : reMat (X + Y) = reMat X + reMat Y := by
  ext k m; simp

@[simp, grind =]
lemma reMat_sub {B : Type*} (X Y : Matrix B B ℂ) : reMat (X - Y) = reMat X - reMat Y := by
  ext k m; simp

@[simp, grind =]
lemma reMat_neg {B : Type*} (X : Matrix B B ℂ) : reMat (-X) = -reMat X := by
  ext k m; simp

@[simp, grind =]
lemma reMat_smul {B : Type*} (r : ℝ) (X : Matrix B B ℂ) : reMat (r • X) = r • reMat X := by
  ext k m; simp [Complex.real_smul]

@[simp, grind =]
lemma reMat_transpose {B : Type*} (X : Matrix B B ℂ) : reMat Xᵀ = (reMat X)ᵀ := by
  ext k m; rfl

@[simp, grind =]
lemma reMat_conjTranspose {B : Type*} (X : Matrix B B ℂ) : reMat Xᴴ = (reMat X)ᵀ := by
  ext k m; simp [Matrix.conjTranspose_apply]

/-- For a complex Hermitian matrix `X`, the real part matrix `reMat X` is symmetric. -/
theorem isSymm_reMat_of_isHermitian {B : Type*} {X : Matrix B B ℂ} (hX : X.IsHermitian) :
    (reMat X).IsSymm := by
  rw [Matrix.IsSymm, ← reMat_conjTranspose, hX.eq]

/-- Entrywise imaginary part matrix $\mathrm{Im}\,X \in \mathbb{R}^{B \times B}$ of
`X : Matrix B B ℂ`. -/
def imMat {B : Type*} (X : Matrix B B ℂ) : Matrix B B ℝ :=
  fun k m ↦ (X k m).im

lemma imMat_def {B : Type*} (X : Matrix B B ℂ) : imMat X = fun k m ↦ (X k m).im := rfl

@[simp, grind =]
lemma imMat_apply {B : Type*} (X : Matrix B B ℂ) (k m : B) : imMat X k m = (X k m).im := rfl

@[simp, grind =]
lemma imMat_zero {B : Type*} : imMat (0 : Matrix B B ℂ) = 0 := by
  ext k m; simp

@[simp, grind =]
lemma imMat_add {B : Type*} (X Y : Matrix B B ℂ) : imMat (X + Y) = imMat X + imMat Y := by
  ext k m; simp

@[simp, grind =]
lemma imMat_sub {B : Type*} (X Y : Matrix B B ℂ) : imMat (X - Y) = imMat X - imMat Y := by
  ext k m; simp

@[simp, grind =]
lemma imMat_neg {B : Type*} (X : Matrix B B ℂ) : imMat (-X) = -imMat X := by
  ext k m; simp

@[simp, grind =]
lemma imMat_smul {B : Type*} (r : ℝ) (X : Matrix B B ℂ) : imMat (r • X) = r • imMat X := by
  ext k m; simp [Complex.real_smul]

@[simp, grind =]
lemma imMat_transpose {B : Type*} (X : Matrix B B ℂ) : imMat Xᵀ = (imMat X)ᵀ := by
  ext k m; rfl

@[simp, grind =]
lemma imMat_conjTranspose {B : Type*} (X : Matrix B B ℂ) : imMat Xᴴ = -(imMat X)ᵀ := by
  ext k m; simp [Matrix.conjTranspose_apply]

/-- For a complex Hermitian matrix `X`, the imaginary part matrix `imMat X` is skew-symmetric:
`(imMat X)ᵀ = -imMat X`. -/
theorem transpose_imMat_of_isHermitian {B : Type*} {X : Matrix B B ℂ} (hX : X.IsHermitian) :
    (imMat X)ᵀ = -imMat X := by
  have h := congrArg imMat hX.eq
  rw [imMat_conjTranspose] at h
  exact neg_eq_iff_eq_neg.mp h

/-- A complex matrix `X` is Hermitian iff `reMat X` is symmetric and `imMat X` is skew-symmetric. -/
theorem isHermitian_iff_reMat_isSymm_and_transpose_imMat {B : Type*} {X : Matrix B B ℂ} :
    X.IsHermitian ↔ (reMat X).IsSymm ∧ (imMat X)ᵀ = -imMat X := by
  refine ⟨fun hX ↦ ⟨isSymm_reMat_of_isHermitian hX, transpose_imMat_of_isHermitian hX⟩, ?_⟩
  rintro ⟨hRe, hIm⟩
  ext k m
  have hr : (X m k).re = (X k m).re := congrFun (congrFun hRe.eq k) m
  have hi : (X m k).im = -(X k m).im := congrFun (congrFun hIm k) m
  apply Complex.ext
  · simpa [Matrix.conjTranspose_apply] using hr
  · simpa [Matrix.conjTranspose_apply, neg_eq_iff_eq_neg] using hi

/-! ### Block realification operator $L(X)$ and subspace $\mathbb{B}^{2n}$ -/

/-- The trace of `X.realify` equals twice the real part of the trace of `X`. -/
theorem trace_realify {B : Type*} [Fintype B] (X : Matrix B B ℂ) :
    X.realify.trace = 2 * X.trace.re := by
  simp [Matrix.trace, Fintype.sum_sum_type, two_mul, Complex.re_sum]

/-- Predicate for the real block-symmetric subspace $\mathbb{B}^{2n}$ consisting of matrices of the
form $\begin{pmatrix} A & -K \\ K & A \end{pmatrix}$ with `A` symmetric and `K` skew-symmetric. -/
def IsBlockRealified {B : Type*} (M : Matrix (B ⊕ B) (B ⊕ B) ℝ) : Prop :=
  ∃ A K : Matrix B B ℝ, A.IsSymm ∧ Kᵀ = -K ∧ M = Matrix.fromBlocks A (-K) K A

lemma isBlockRealified_def {B : Type*} (M : Matrix (B ⊕ B) (B ⊕ B) ℝ) :
    IsBlockRealified M =
      (∃ A K : Matrix B B ℝ, A.IsSymm ∧ Kᵀ = -K ∧ M = Matrix.fromBlocks A (-K) K A) := rfl

lemma isBlockRealified_iff {B : Type*} {M : Matrix (B ⊕ B) (B ⊕ B) ℝ} :
    IsBlockRealified M ↔
      ∃ A K : Matrix B B ℝ, A.IsSymm ∧ Kᵀ = -K ∧ M = Matrix.fromBlocks A (-K) K A := Iff.rfl

/-- Every matrix in $\mathbb{B}^{2n}$ is symmetric. -/
theorem IsBlockRealified.isSymm {B : Type*} {M : Matrix (B ⊕ B) (B ⊕ B) ℝ}
    (hM : IsBlockRealified M) : M.IsSymm := by
  obtain ⟨A, K, hA, hK, rfl⟩ := hM
  rw [Matrix.IsSymm, Matrix.fromBlocks_transpose, hA.eq, Matrix.transpose_neg, hK, neg_neg]

/-- `X.realify` is symmetric if and only if `X` is Hermitian. -/
@[simp]
theorem isSymm_realify_iff {B : Type*} {X : Matrix B B ℂ} :
    X.realify.IsSymm ↔ X.IsHermitian :=
  ⟨fun h ↦ Matrix.realify_injective (by rw [Matrix.realify_conjTranspose, h.eq]),
    fun hX ↦ hX.isSymm_realify⟩

/-- `X.realify` belongs to $\mathbb{B}^{2n}$ if and only if `X` is Hermitian. -/
@[simp]
theorem isBlockRealified_realify_iff {B : Type*} {X : Matrix B B ℂ} :
    IsBlockRealified X.realify ↔ X.IsHermitian := by
  refine ⟨fun h ↦ isSymm_realify_iff.mp h.isSymm, fun hX ↦ ?_⟩
  refine ⟨reMat X, imMat X, isSymm_reMat_of_isHermitian hX, transpose_imMat_of_isHermitian hX, ?_⟩
  ext (k | k) (m | m) <;> simp

/-- Symmetry-plus-block-equality characterization of `IsBlockRealified M`. -/
theorem isBlockRealified_iff_isSymm_and_blocks {B : Type*} {M : Matrix (B ⊕ B) (B ⊕ B) ℝ} :
    IsBlockRealified M ↔
      M.IsSymm ∧
      (∀ k m : B, M (.inr k) (.inr m) = M (.inl k) (.inl m)) ∧
      (∀ k m : B, M (.inl k) (.inr m) = -M (.inr k) (.inl m)) := by
  refine ⟨fun hM ↦ ⟨hM.isSymm, ?_, ?_⟩, ?_⟩
  · obtain ⟨A, K, _, _, rfl⟩ := hM; intro k m; rfl
  · obtain ⟨A, K, _, _, rfl⟩ := hM; intro k m; rfl
  · rintro ⟨hSymm, hDiag, hOff⟩
    refine ⟨Matrix.of (fun k m ↦ M (.inl k) (.inl m)),
      Matrix.of (fun k m ↦ M (.inr k) (.inl m)), ?_, ?_, ?_⟩
    · ext k m; exact congrFun (congrFun hSymm.eq (.inl k)) (.inl m)
    · ext k m
      change M (.inr m) (.inl k) = -M (.inr k) (.inl m)
      have hs : M (.inr m) (.inl k) = M (.inl k) (.inr m) :=
        congrFun (congrFun hSymm.eq (.inl k)) (.inr m)
      rw [hs, hOff]
    · ext (k | k) (m | m)
      · rfl
      · exact hOff k m
      · rfl
      · exact hDiag k m

/-- Pure entrywise characterization of `IsBlockRealified M`. -/
theorem isBlockRealified_iff_entries {B : Type*} {M : Matrix (B ⊕ B) (B ⊕ B) ℝ} :
    IsBlockRealified M ↔
      (∀ k m : B, M (.inl m) (.inl k) = M (.inl k) (.inl m)) ∧
      (∀ k m : B, M (.inr m) (.inl k) = -M (.inr k) (.inl m)) ∧
      (∀ k m : B, M (.inr k) (.inr m) = M (.inl k) (.inl m)) ∧
      (∀ k m : B, M (.inl k) (.inr m) = -M (.inr k) (.inl m)) := by
  rw [isBlockRealified_iff_isSymm_and_blocks]
  refine ⟨fun ⟨hS, hD, hO⟩ ↦ ⟨?_, ?_, hD, hO⟩, fun ⟨h1, h2, hD, hO⟩ ↦ ⟨?_, hD, hO⟩⟩
  · intro k m; exact congrFun (congrFun hS.eq (.inl k)) (.inl m)
  · intro k m
    have hs : M (.inr m) (.inl k) = M (.inl k) (.inr m) :=
      congrFun (congrFun hS.eq (.inl k)) (.inr m)
    rw [hs, hO]
  · ext (k | k) (m | m)
    · exact h1 k m
    · change M (.inr m) (.inl k) = M (.inl k) (.inr m)
      rw [h2, hO]
    · change M (.inl m) (.inr k) = M (.inr k) (.inl m)
      rw [hO, h2, neg_neg]
    · change M (.inr m) (.inr k) = M (.inr k) (.inr m)
      rw [hD, hD, h1]

/-- Real linear subspace $\mathbb{B}^{2n} \subseteq \mathbb{R}^{2n \times 2n}$ of block-realified
symmetric matrices `{M | IsBlockRealified M}`. -/
def blockRealifiedSubmodule (B : Type*) : Submodule ℝ (Matrix (B ⊕ B) (B ⊕ B) ℝ) where
  carrier := {M | IsBlockRealified M}
  zero_mem' := by
    refine isBlockRealified_iff_isSymm_and_blocks.mpr ⟨Matrix.isSymm_zero, ?_, ?_⟩ <;> simp
  add_mem' {M₁ M₂} h₁ h₂ := by
    obtain ⟨hS₁, hD₁, hO₁⟩ := isBlockRealified_iff_isSymm_and_blocks.mp h₁
    obtain ⟨hS₂, hD₂, hO₂⟩ := isBlockRealified_iff_isSymm_and_blocks.mp h₂
    refine isBlockRealified_iff_isSymm_and_blocks.mpr ⟨hS₁.add hS₂, fun k m ↦ ?_, fun k m ↦ ?_⟩
    · simp [hD₁ k m, hD₂ k m]
    · simp [hO₁ k m, hO₂ k m]; ring
  smul_mem' r {M} hM := by
    obtain ⟨hS, hD, hO⟩ := isBlockRealified_iff_isSymm_and_blocks.mp hM
    refine isBlockRealified_iff_isSymm_and_blocks.mpr ⟨hS.smul r, fun k m ↦ ?_, fun k m ↦ ?_⟩
    · simp [hD k m]
    · simp [hO k m]

@[simp, grind =]
lemma mem_blockRealifiedSubmodule {B : Type*} {M : Matrix (B ⊕ B) (B ⊕ B) ℝ} :
    M ∈ blockRealifiedSubmodule B ↔ IsBlockRealified M := Iff.rfl

private lemma isHermitian_unrealify {B : Type*} {M : Matrix (B ⊕ B) (B ⊕ B) ℝ}
    (hM : IsBlockRealified M) :
    (Matrix.of fun k m : B ↦ (⟨M (.inl k) (.inl m), M (.inr k) (.inl m)⟩ : ℂ)).IsHermitian := by
  obtain ⟨h1, h2, _, _⟩ := isBlockRealified_iff_entries.mp hM
  ext k m
  apply Complex.ext
  · simpa [Matrix.conjTranspose_apply] using h1 k m
  · simp [Matrix.conjTranspose_apply, h2 k m]

/-- `ℝ`-linear isomorphism $L : \mathbb{H}^n \xrightarrow{\sim} \mathbb{B}^{2n}$ between the
complex Hermitian matrix space `Matrix.HermFrobenius B` and `blockRealifiedSubmodule B`. -/
noncomputable def realifyHermEquiv (B : Type*) :
    Matrix.HermFrobenius B ≃ₗ[ℝ] blockRealifiedSubmodule B where
  toFun X := ⟨X.toMatrix.realify, isBlockRealified_realify_iff.mpr X.isHermitian_toMatrix⟩
  invFun M := Matrix.HermFrobenius.ofIsHermitian
    (fun k m ↦ ⟨(M : Matrix (B ⊕ B) (B ⊕ B) ℝ) (.inl k) (.inl m),
      (M : Matrix (B ⊕ B) (B ⊕ B) ℝ) (.inr k) (.inl m)⟩)
    (by exact isHermitian_unrealify M.prop)
  map_add' X Y := Subtype.ext (Matrix.realify_add X.toMatrix Y.toMatrix)
  map_smul' r X := Subtype.ext (Matrix.realify_smul r X.toMatrix)
  left_inv X := by
    ext k m
    apply Complex.ext <;> simp
  right_inv M := by
    obtain ⟨_, _, hD, hO⟩ := isBlockRealified_iff_entries.mp M.prop
    apply Subtype.ext
    ext (k | k) (m | m) <;> simp only [Matrix.realify_apply_inl_inl,
      Matrix.realify_apply_inl_inr, Matrix.realify_apply_inr_inl, Matrix.realify_apply_inr_inr,
      RCLike.re_to_complex, RCLike.im_to_complex]
    · rfl
    · exact (hO k m).symm
    · rfl
    · exact (hD k m).symm

@[simp, grind =]
lemma coe_realifyHermEquiv_apply {B : Type*} (X : Matrix.HermFrobenius B) :
    (realifyHermEquiv B X : Matrix (B ⊕ B) (B ⊕ B) ℝ) = X.toMatrix.realify := rfl

@[simp, grind =]
lemma toMatrix_realifyHermEquiv_symm_apply {B : Type*} (M : blockRealifiedSubmodule B) (k m : B) :
    ((realifyHermEquiv B).symm M).toMatrix k m =
      ⟨(M : Matrix (B ⊕ B) (B ⊕ B) ℝ) (.inl k) (.inl m),
        (M : Matrix (B ⊕ B) (B ⊕ B) ℝ) (.inr k) (.inl m)⟩ := rfl

/-! ### Vector realification and quadratic-form intertwining -/

/-- Standard `ℝ`-linear isomorphism $\ell : \mathbb{C}^B \xrightarrow{\sim} \mathbb{R}^{B \oplus B}$
splitting a complex vector `z` into its real and imaginary parts `Sum.elim (re ∘ z) (im ∘ z)`. -/
def vecRealifyEquiv (B : Type*) : (B → ℂ) ≃ₗ[ℝ] (B ⊕ B → ℝ) where
  toFun z := Sum.elim (fun k ↦ (z k).re) (fun k ↦ (z k).im)
  invFun xy k := ⟨xy (.inl k), xy (.inr k)⟩
  map_add' z w := by ext (k | k) <;> simp
  map_smul' r z := by ext (k | k) <;> simp [Complex.real_smul]
  left_inv z := by ext k; exact Complex.eta (z k)
  right_inv xy := by ext (k | k) <;> rfl

lemma vecRealifyEquiv_apply {B : Type*} (z : B → ℂ) :
    vecRealifyEquiv B z = Sum.elim (fun k ↦ (z k).re) (fun k ↦ (z k).im) := rfl

@[simp, grind =]
lemma vecRealifyEquiv_apply_inl {B : Type*} (z : B → ℂ) (k : B) :
    vecRealifyEquiv B z (.inl k) = (z k).re := rfl

@[simp, grind =]
lemma vecRealifyEquiv_apply_inr {B : Type*} (z : B → ℂ) (k : B) :
    vecRealifyEquiv B z (.inr k) = (z k).im := rfl

@[simp, grind =]
lemma vecRealifyEquiv_symm_apply {B : Type*} (xy : B ⊕ B → ℝ) (k : B) :
    (vecRealifyEquiv B).symm xy k = ⟨xy (.inl k), xy (.inr k)⟩ := rfl

/-- Vector realification intertwines complex matrix-vector multiplication `X *ᵥ z` with real
matrix-vector multiplication `X.realify *ᵥ vecRealifyEquiv B z`. -/
theorem vecRealifyEquiv_mulVec {B : Type*} [Fintype B] (X : Matrix B B ℂ) (z : B → ℂ) :
    vecRealifyEquiv B (X *ᵥ z) = X.realify *ᵥ vecRealifyEquiv B z := by
  ext (k | k)
  · simp only [vecRealifyEquiv_apply_inl, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
      Matrix.realify_apply_inl_inl, Matrix.realify_apply_inl_inr, RCLike.re_to_complex,
      RCLike.im_to_complex, vecRealifyEquiv_apply_inr, Complex.re_sum, Complex.mul_re,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun m _ ↦ by ring
  · simp only [vecRealifyEquiv_apply_inr, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
      Matrix.realify_apply_inr_inl, Matrix.realify_apply_inr_inr, RCLike.re_to_complex,
      RCLike.im_to_complex, vecRealifyEquiv_apply_inl, Complex.im_sum, Complex.mul_im,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun m _ ↦ by ring

/-- The Euclidean dot product of realified vectors equals the real part of the complex Hermitian
inner product `(star z ⬝ᵥ w).re`. -/
theorem dotProduct_vecRealifyEquiv {B : Type*} [Fintype B] (z w : B → ℂ) :
    vecRealifyEquiv B z ⬝ᵥ vecRealifyEquiv B w = (star z ⬝ᵥ w).re := by
  simp only [dotProduct, Fintype.sum_sum_type, vecRealifyEquiv_apply_inl,
    vecRealifyEquiv_apply_inr, Pi.star_apply, RCLike.star_def, Complex.re_sum, Complex.mul_re,
    Complex.conj_re, Complex.conj_im, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun k _ ↦ by ring

/-- The real quadratic form of `X.realify` evaluated on `vecRealifyEquiv B z` equals the real part
`(star z ⬝ᵥ (X *ᵥ z)).re`. -/
theorem dotProduct_vecRealifyEquiv_mulVec {B : Type*} [Fintype B] (X : Matrix B B ℂ) (z : B → ℂ) :
    vecRealifyEquiv B z ⬝ᵥ (X.realify *ᵥ vecRealifyEquiv B z) = (star z ⬝ᵥ (X *ᵥ z)).re := by
  simpa [vecRealifyEquiv_apply] using Matrix.dotProduct_realify_mulVec X z

/-- For a complex Hermitian matrix `X`, the complex coercion of the realified quadratic form
`vecRealifyEquiv B z ⬝ᵥ (X.realify *ᵥ vecRealifyEquiv B z)` equals `star z ⬝ᵥ (X *ᵥ z)`. -/
theorem ofReal_dotProduct_vecRealifyEquiv_mulVec {B : Type*} [Fintype B] {X : Matrix B B ℂ}
    (hX : X.IsHermitian) (z : B → ℂ) :
    ((vecRealifyEquiv B z ⬝ᵥ (X.realify *ᵥ vecRealifyEquiv B z) : ℝ) : ℂ) =
      star z ⬝ᵥ (X *ᵥ z) := by
  rw [dotProduct_vecRealifyEquiv_mulVec, ofReal_re_star_dotProduct_mulVec hX]

/-! ### Positive semidefiniteness preservation -/

private lemma isHermitian_real_iff_isSymm {I : Type*} {M : Matrix I I ℝ} :
    M.IsHermitian ↔ M.IsSymm := by
  simp [Matrix.IsHermitian, Matrix.IsSymm]

/-- `Matrix.realify` commutes with principal submatrix restriction along `e : B₀ → B`. -/
lemma realify_submatrix {B₀ B : Type*} (X : Matrix B B ℂ) (e : B₀ → B) :
    (X.submatrix e e).realify = X.realify.submatrix (Sum.map e e) (Sum.map e e) := by
  ext (k | k) (m | m) <;> simp

/-- A complex Hermitian matrix `X` is positive semidefinite over `ℂ` if and only if its
realification `X.realify` is positive semidefinite over `ℝ`. -/
theorem posSemidef_iff_posSemidef_realify {B : Type*} {X : Matrix B B ℂ}
    (hX : X.IsHermitian) :
    X.PosSemidef ↔ X.realify.PosSemidef := by
  classical
  refine ⟨fun hXp ↦ ?_, fun hLp ↦ ?_⟩
  · refine ⟨isHermitian_real_iff_isSymm.mpr hX.isSymm_realify, fun xy ↦ ?_⟩
    let s : Finset B :=
      xy.support.biUnion fun p ↦ Sum.casesOn p (fun k ↦ {k}) (fun k ↦ {k})
    have hs : ∀ p ∈ xy.support, ∃ q : s ⊕ s, Sum.map Subtype.val Subtype.val q = p := by
      intro p hp
      cases p with
      | inl k =>
        exact ⟨.inl ⟨k, Finset.mem_biUnion.mpr ⟨.inl k, hp, Finset.mem_singleton_self k⟩⟩, rfl⟩
      | inr k =>
        exact ⟨.inr ⟨k, Finset.mem_biUnion.mpr ⟨.inr k, hp, Finset.mem_singleton_self k⟩⟩, rfl⟩
    let xy₀ : s ⊕ s → ℝ := fun q ↦ xy (Sum.map Subtype.val Subtype.val q)
    have hSub : (X.submatrix (Subtype.val : s → B) Subtype.val).realify.PosSemidef :=
      Matrix.posSemidef_realify_iff.mpr (hXp.submatrix _)
    have hnn := hSub.dotProduct_mulVec_nonneg xy₀
    rw [realify_submatrix] at hnn
    have hsum : (xy.sum fun i xi ↦ xy.sum fun j xj ↦ star xi * X.realify i j * xj) =
        star xy₀ ⬝ᵥ (X.realify.submatrix (Sum.map Subtype.val Subtype.val)
          (Sum.map Subtype.val Subtype.val) *ᵥ xy₀) := by
      let emb : s ⊕ s ↪ B ⊕ B :=
        ⟨Sum.map Subtype.val Subtype.val, Sum.map_injective.mpr ⟨Subtype.val_injective,
          Subtype.val_injective⟩⟩
      have hsupp : xy.support ⊆ Finset.univ.map emb := by
        intro p hp
        obtain ⟨q, rfl⟩ := hs p hp
        exact Finset.mem_map.mpr ⟨q, Finset.mem_univ q, rfl⟩
      rw [Finsupp.sum_of_support_subset xy hsupp _ (fun _ _ ↦ by simp)]
      simp only [Finset.sum_map, Matrix.mulVec, dotProduct, Matrix.submatrix_apply, star_trivial,
        Finset.mul_sum, mul_assoc]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finsupp.sum_of_support_subset xy hsupp _ (fun _ _ ↦ by simp)]
      simp only [Finset.sum_map, emb, Function.Embedding.coeFn_mk, xy₀]
    rwa [hsum]
  · refine ⟨hX, fun x ↦ ?_⟩
    let s : Finset B := x.support
    let x₀ : s → ℂ := fun k ↦ x k.1
    have hSubL : (X.submatrix (Subtype.val : s → B) Subtype.val).realify.PosSemidef := by
      rw [realify_submatrix]
      exact hLp.submatrix (Sum.map Subtype.val Subtype.val)
    have hSubX : (X.submatrix (Subtype.val : s → B) Subtype.val).PosSemidef :=
      Matrix.posSemidef_realify_iff.mp hSubL
    have hnn := hSubX.dotProduct_mulVec_nonneg x₀
    have hsum : (x.sum fun i xi ↦ x.sum fun j xj ↦ star xi * X i j * xj) =
        star x₀ ⬝ᵥ (X.submatrix Subtype.val Subtype.val *ᵥ x₀) := by
      let emb : s ↪ B := ⟨Subtype.val, Subtype.val_injective⟩
      have hsupp : x.support ⊆ Finset.univ.map emb := by
        intro k hk
        exact Finset.mem_map.mpr ⟨⟨k, hk⟩, Finset.mem_univ _, rfl⟩
      rw [Finsupp.sum_of_support_subset x hsupp _ (fun _ _ ↦ by simp)]
      simp only [Finset.sum_map, Matrix.mulVec, dotProduct, Matrix.submatrix_apply, Pi.star_apply,
        Finset.mul_sum, mul_assoc]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finsupp.sum_of_support_subset x hsupp _ (fun _ _ ↦ by simp)]
      simp only [Finset.sum_map, emb, Function.Embedding.coeFn_mk, x₀]
    rwa [hsum]

/-- Unconditional positive semidefiniteness equivalence `X.realify.PosSemidef ↔ X.PosSemidef` for
arbitrary `X : Matrix B B ℂ` (without `[Finite B]`). -/
@[simp]
theorem posSemidef_realify_iff {B : Type*} {X : Matrix B B ℂ} :
    X.realify.PosSemidef ↔ X.PosSemidef := by
  refine ⟨fun hL ↦ ?_, fun hX ↦ (posSemidef_iff_posSemidef_realify hX.isHermitian).mp hX⟩
  have hSymm : X.realify.IsSymm := isHermitian_real_iff_isSymm.mp hL.isHermitian
  exact (posSemidef_iff_posSemidef_realify (isSymm_realify_iff.mp hSymm)).mpr hL

/-- `realifyHermEquiv.symm` preserves positive semidefiniteness between `blockRealifiedSubmodule B`
and `Matrix.HermFrobenius B`. -/
@[simp]
theorem posSemidef_toMatrix_realifyHermEquiv_symm_iff {B : Type*}
    (M : blockRealifiedSubmodule B) :
    ((realifyHermEquiv B).symm M).toMatrix.PosSemidef ↔
      (M : Matrix (B ⊕ B) (B ⊕ B) ℝ).PosSemidef := by
  have hM : (M : Matrix (B ⊕ B) (B ⊕ B) ℝ) =
      ((realifyHermEquiv B).symm M).toMatrix.realify :=
    congrArg Subtype.val ((realifyHermEquiv B).apply_symm_apply M).symm
  rw [hM, posSemidef_realify_iff]

/-! ### Rank doubling and rank-one orthogonal non-conjugacy -/

/-- Kernel correspondence under vector realification: `X *ᵥ z = 0` iff
`X.realify *ᵥ vecRealifyEquiv B z = 0`. -/
theorem mulVec_eq_zero_iff_realify_mulVec_vecRealifyEquiv_eq_zero
    {B : Type*} [Fintype B] (X : Matrix B B ℂ) (z : B → ℂ) :
    X *ᵥ z = 0 ↔ X.realify *ᵥ vecRealifyEquiv B z = 0 := by
  rw [← vecRealifyEquiv_mulVec, map_eq_zero_iff (vecRealifyEquiv B) (vecRealifyEquiv B).injective]

/-- `ℝ`-linear equivalence between the complex nullspace `LinearMap.ker X.mulVecLin` (viewed over
`ℝ`) and the real nullspace `LinearMap.ker X.realify.mulVecLin`. -/
private noncomputable def kerMulVecRealifyEquiv {B : Type*} [Fintype B] (X : Matrix B B ℂ) :
    LinearMap.ker X.mulVecLin ≃ₗ[ℝ] LinearMap.ker X.realify.mulVecLin where
  toFun z := ⟨vecRealifyEquiv B z.1, by
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply,
      ← mulVec_eq_zero_iff_realify_mulVec_vecRealifyEquiv_eq_zero]
    exact z.2⟩
  invFun u := ⟨(vecRealifyEquiv B).symm u.1, by
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply,
      mulVec_eq_zero_iff_realify_mulVec_vecRealifyEquiv_eq_zero,
      LinearEquiv.apply_symm_apply]
    exact u.2⟩
  map_add' z₁ z₂ := by ext; simp
  map_smul' r z := by ext; simp
  left_inv z := by ext; simp
  right_inv u := by ext; simp

/-- Realification doubles nullspace dimension:
$\dim_{\mathbb{R}} \ker X.\mathrm{realify} = 2 \cdot \dim_{\mathbb{C}} \ker X$ for every complex
matrix `X : Matrix B B ℂ`. -/
theorem finrank_ker_realify {B : Type*} [Fintype B] (X : Matrix B B ℂ) :
    Module.finrank ℝ (LinearMap.ker X.realify.mulVecLin) =
      2 * Module.finrank ℂ (LinearMap.ker X.mulVecLin) := by
  rw [← (kerMulVecRealifyEquiv X).finrank_eq, finrank_real_of_complex]

/-- `ℝ`-linear equivalence between the complex column space `LinearMap.range X.mulVecLin` (viewed
over `ℝ`) and the real column space `LinearMap.range X.realify.mulVecLin`. -/
private noncomputable def rangeMulVecRealifyEquiv {B : Type*} [Fintype B] (X : Matrix B B ℂ) :
    LinearMap.range X.mulVecLin ≃ₗ[ℝ] LinearMap.range X.realify.mulVecLin where
  toFun y := ⟨vecRealifyEquiv B y.1, by
    obtain ⟨z, hz⟩ := y.2
    exact ⟨vecRealifyEquiv B z, by
      simpa [Matrix.mulVecLin_apply, vecRealifyEquiv_mulVec] using
        congrArg (vecRealifyEquiv B) hz⟩⟩
  invFun u := ⟨(vecRealifyEquiv B).symm u.1, by
    obtain ⟨xy, hxy⟩ := u.2
    refine ⟨(vecRealifyEquiv B).symm xy, ?_⟩
    apply (vecRealifyEquiv B).injective
    simpa [Matrix.mulVecLin_apply, vecRealifyEquiv_mulVec] using hxy⟩
  map_add' y₁ y₂ := by ext; simp
  map_smul' r y := by ext; simp
  left_inv y := by ext; simp
  right_inv u := by ext; simp

/-- Realification doubles matrix rank:
$\mathrm{rank}\,X.\mathrm{realify} = 2 \cdot \mathrm{rank}\,X$
for every complex matrix `X : Matrix B B ℂ`. -/
@[simp]
theorem rank_realify {B : Type*} [Fintype B] (X : Matrix B B ℂ) :
    X.realify.rank = 2 * X.rank := by
  rw [Matrix.rank, Matrix.rank, ← (rangeMulVecRealifyEquiv X).finrank_eq,
    finrank_real_of_complex]

/-- Orthogonal similarity transformations `Q * M * Qᵀ` preserve matrix rank. -/
theorem rank_orthogonal_conj {I : Type*} [Fintype I] [DecidableEq I]
    {Q : Matrix I I ℝ} (hQ : Q ∈ Matrix.orthogonalGroup I ℝ) (M : Matrix I I ℝ) :
    (Q * M * Qᵀ).rank = M.rank := by
  have hdetQ : IsUnit Q.det := Matrix.UnitaryGroup.det_isUnit ⟨Q, hQ⟩
  have hdetQt : IsUnit Qᵀ.det := by rwa [Matrix.det_transpose]
  rw [Matrix.rank_mul_eq_left_of_isUnit_det Qᵀ (Q * M) hdetQt,
    Matrix.rank_mul_eq_right_of_isUnit_det Q M hdetQ]

/-- For arbitrary rank-one matrices `X : Matrix B B ℂ` and `W : Matrix (B ⊕ B) (B ⊕ B) ℝ`, there
exists no orthogonal matrix `Q ∈ O(B ⊕ B)` satisfying `W = Q * X.realify * Qᵀ`. -/
theorem not_exists_orthogonal_conj_realify_of_rank_one
    {B : Type*} [Fintype B] [DecidableEq B]
    {X : Matrix B B ℂ} {W : Matrix (B ⊕ B) (B ⊕ B) ℝ}
    (hX : X.rank = 1) (hW : W.rank = 1) :
    ¬ ∃ Q ∈ Matrix.orthogonalGroup (B ⊕ B) ℝ, W = Q * X.realify * Qᵀ := by
  rintro ⟨Q, hQ, hWQ⟩
  have hr : W.rank = 2 := by
    rw [hWQ, rank_orthogonal_conj hQ, rank_realify, hX]
  omega

/-- Transpose-conjugation form of rank-one orthogonal non-conjugacy: for rank-one `X` and `W`, there
exists no orthogonal matrix `Q ∈ O(B ⊕ B)` satisfying `W = Qᵀ * X.realify * Q`. -/
theorem not_exists_orthogonal_transpose_conj_realify_of_rank_one
    {B : Type*} [Fintype B] [DecidableEq B]
    {X : Matrix B B ℂ} {W : Matrix (B ⊕ B) (B ⊕ B) ℝ}
    (hX : X.rank = 1) (hW : W.rank = 1) :
    ¬ ∃ Q ∈ Matrix.orthogonalGroup (B ⊕ B) ℝ, W = Qᵀ * X.realify * Q := by
  rintro ⟨Q, hQ, hWQ⟩
  have hQt : Qᵀ ∈ Matrix.orthogonalGroup (B ⊕ B) ℝ :=
    Matrix.transpose_mem_unitaryGroup_iff.mpr hQ
  exact not_exists_orthogonal_conj_realify_of_rank_one hX hW ⟨Qᵀ, hQt, by simpa using hWQ⟩

/-! ### Specializations to `Fin n` and `Fin (2 * n)` and rank-one outer products -/

/-- Canonical equivalence `Fin n ⊕ Fin n ≃ Fin (2 * n)` placing the first `n` indices in `[0, n)`
and the second `n` indices in `[n, 2 * n)`. -/
def finTwoMulEquiv (n : ℕ) : Fin n ⊕ Fin n ≃ Fin (2 * n) :=
  finSumFinEquiv.trans (finCongr (Nat.two_mul n).symm)

lemma finTwoMulEquiv_def (n : ℕ) :
    finTwoMulEquiv n = finSumFinEquiv.trans (finCongr (Nat.two_mul n).symm) := rfl

@[simp, grind =]
lemma val_finTwoMulEquiv_inl {n : ℕ} (k : Fin n) :
    (finTwoMulEquiv n (.inl k)).val = k.val := by
  simp [finTwoMulEquiv_def]

@[simp, grind =]
lemma val_finTwoMulEquiv_inr {n : ℕ} (k : Fin n) :
    (finTwoMulEquiv n (.inr k)).val = n + k.val := by
  simp [finTwoMulEquiv_def, Nat.add_comm]

/-- Realification of `X : Matrix (Fin n) (Fin n) ℂ` reindexed to
`Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ` along `finTwoMulEquiv n`. -/
noncomputable def realifyFin {n : ℕ} (X : Matrix (Fin n) (Fin n) ℂ) :
    Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ :=
  X.realify.submatrix (finTwoMulEquiv n).symm (finTwoMulEquiv n).symm

lemma realifyFin_def {n : ℕ} (X : Matrix (Fin n) (Fin n) ℂ) :
    realifyFin X = X.realify.submatrix (finTwoMulEquiv n).symm (finTwoMulEquiv n).symm := rfl

@[simp, grind =]
lemma realifyFin_finTwoMulEquiv {n : ℕ} (X : Matrix (Fin n) (Fin n) ℂ) (i j : Fin n ⊕ Fin n) :
    realifyFin X (finTwoMulEquiv n i) (finTwoMulEquiv n j) = X.realify i j := by
  simp [realifyFin_def]

/-- `realifyFin X` is symmetric if and only if `X` is Hermitian. -/
@[simp]
theorem isSymm_realifyFin_iff {n : ℕ} {X : Matrix (Fin n) (Fin n) ℂ} :
    (realifyFin X).IsSymm ↔ X.IsHermitian := by
  rw [← isSymm_realify_iff, realifyFin_def]
  refine ⟨fun h ↦ ?_, fun h ↦ h.submatrix _⟩
  ext i j
  simpa [Matrix.transpose_apply] using
    congrFun (congrFun h (finTwoMulEquiv n i)) (finTwoMulEquiv n j)

/-- Positive semidefiniteness equivalence on `Fin (2 * n)` for Hermitian `X`. -/
theorem posSemidef_iff_posSemidef_realifyFin {n : ℕ} {X : Matrix (Fin n) (Fin n) ℂ}
    (hX : X.IsHermitian) :
    X.PosSemidef ↔ (realifyFin X).PosSemidef := by
  rw [posSemidef_iff_posSemidef_realify hX, realifyFin_def, Matrix.posSemidef_submatrix_equiv]

/-- Unconditional positive semidefiniteness equivalence
`(realifyFin X).PosSemidef ↔ X.PosSemidef`. -/
@[simp]
theorem posSemidef_realifyFin_iff {n : ℕ} {X : Matrix (Fin n) (Fin n) ℂ} :
    (realifyFin X).PosSemidef ↔ X.PosSemidef := by
  rw [realifyFin_def, Matrix.posSemidef_submatrix_equiv, posSemidef_realify_iff]

/-- Rank doubling on `Fin (2 * n)`: `(realifyFin X).rank = 2 * X.rank`. -/
@[simp]
theorem rank_realifyFin {n : ℕ} (X : Matrix (Fin n) (Fin n) ℂ) :
    (realifyFin X).rank = 2 * X.rank := by
  rw [realifyFin_def, Matrix.rank_submatrix, rank_realify]

/-- Rank-one orthogonal non-conjugacy on `Fin n` and `Fin (2 * n)`: for rank-one matrices `X` and
`W`, no orthogonal matrix `Q ∈ O(2n)` satisfies `W = Q * realifyFin X * Qᵀ`. -/
theorem not_exists_orthogonal_conj_realifyFin_of_rank_one {n : ℕ}
    {X : Matrix (Fin n) (Fin n) ℂ} {W : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ}
    (hX : X.rank = 1) (hW : W.rank = 1) :
    ¬ ∃ Q ∈ Matrix.orthogonalGroup (Fin (2 * n)) ℝ, W = Q * realifyFin X * Qᵀ := by
  rintro ⟨Q, hQ, hWQ⟩
  have hr : W.rank = 2 := by
    rw [hWQ, rank_orthogonal_conj hQ, rank_realifyFin, hX]
  omega

/-- Transpose-conjugation form of rank-one orthogonal non-conjugacy on `Fin n` and `Fin (2 * n)`. -/
theorem not_exists_orthogonal_transpose_conj_realifyFin_of_rank_one {n : ℕ}
    {X : Matrix (Fin n) (Fin n) ℂ} {W : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ}
    (hX : X.rank = 1) (hW : W.rank = 1) :
    ¬ ∃ Q ∈ Matrix.orthogonalGroup (Fin (2 * n)) ℝ, W = Qᵀ * realifyFin X * Q := by
  rintro ⟨Q, hQ, hWQ⟩
  have hQt : Qᵀ ∈ Matrix.orthogonalGroup (Fin (2 * n)) ℝ :=
    Matrix.transpose_mem_unitaryGroup_iff.mpr hQ
  exact not_exists_orthogonal_conj_realifyFin_of_rank_one hX hW ⟨Qᵀ, hQt, by simpa using hWQ⟩

/-- Over a field, the outer product `Matrix.vecMulVec v w` of two nonzero vectors has rank `1`. -/
theorem rank_vecMulVec_of_ne_zero {m n R : Type*} [Fintype n] [Field R]
    {v : m → R} {w : n → R} (hv : v ≠ 0) (hw : w ≠ 0) :
    (Matrix.vecMulVec v w).rank = 1 := by
  refine le_antisymm (Matrix.rank_vecMulVec_le v w) ?_
  classical
  obtain ⟨i, hi⟩ : ∃ i, v i ≠ 0 := Function.ne_iff.mp hv
  obtain ⟨j, hj⟩ : ∃ j, w j ≠ 0 := Function.ne_iff.mp hw
  have hmem : (Matrix.vecMulVec v w *ᵥ Pi.single j 1) ∈
      LinearMap.range (Matrix.vecMulVec v w).mulVecLin := ⟨Pi.single j 1, rfl⟩
  have hne : Matrix.vecMulVec v w *ᵥ Pi.single j 1 ≠ 0 := by
    intro h0
    have hij : (Matrix.vecMulVec v w *ᵥ Pi.single j 1) i = 0 := congrFun h0 i
    rw [Matrix.mulVec, dotProduct_single, mul_one, Matrix.vecMulVec_apply] at hij
    exact mul_ne_zero hi hj hij
  exact Module.finrank_pos_iff_exists_ne_zero.mpr ⟨⟨_, hmem⟩, Subtype.coe_ne_coe.mp hne⟩

/-- Nonzero ACOPF voltage outer products $X = v v^*$ and $W = w w^\top$ are PSD rank-one matrices
and therefore cannot be orthogonally conjugate after realifying $X$. -/
theorem not_exists_orthogonal_conj_realify_vecMulVec
    {B : Type*} [Fintype B] [DecidableEq B]
    {v : B → ℂ} {w : B ⊕ B → ℝ} (hv : v ≠ 0) (hw : w ≠ 0) :
    (Matrix.vecMulVec v (star v)).PosSemidef ∧
    (Matrix.vecMulVec w w).PosSemidef ∧
    (Matrix.vecMulVec v (star v)).rank = 1 ∧
    (Matrix.vecMulVec w w).rank = 1 ∧
    ¬ ∃ Q ∈ Matrix.orthogonalGroup (B ⊕ B) ℝ,
      Matrix.vecMulVec w w = Q * (Matrix.vecMulVec v (star v)).realify * Qᵀ := by
  have hsv : star v ≠ 0 := star_ne_zero.mpr hv
  have hXr : (Matrix.vecMulVec v (star v)).rank = 1 := rank_vecMulVec_of_ne_zero hv hsv
  have hWr : (Matrix.vecMulVec w w).rank = 1 := rank_vecMulVec_of_ne_zero hw hw
  refine ⟨Matrix.posSemidef_vecMulVec_self_star v, ?_, hXr, hWr,
    not_exists_orthogonal_conj_realify_of_rank_one hXr hWr⟩
  simpa using Matrix.posSemidef_vecMulVec_self_star w

end Papers.arxiv_2510_21698
