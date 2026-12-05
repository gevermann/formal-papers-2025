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

public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.LinearAlgebra.Matrix.Permutation
public import TauCeti.Analysis.Matrix.PosSemidef.Basic

/-!
# Hermitian Contraction of Real SDP Matrices and Permuted Jabr Inequalities

This module formalizes the matrix-theoretic core of Section III of Daniel Bienstock and
Matias Villagra, *"Advanced Cutting-Plane Algorithms for ACOPF"* (`arXiv:2510.21698v1`):
given a symmetric real `(2n × 2n)` matrix `W` indexed by `B ⊕ B` (representing the real and
imaginary bus-voltage coordinate blocks `(e, f)`), its Hermitian `(n × n)` complex contraction
`X^W` (`assocHerm W`) preserves positive semidefiniteness, implies the classical complex and real
Jabr second-order cone inequalities on every `2 × 2` principal submatrix, and yields the family of
*permuted Jabr inequalities* across all row-column permutations of the `4 × 4` principal
submatrices `W_{k, m, k', m'}`.

## Main declarations

* `Papers.arxiv_2510_21698.assocHerm`: the complex `(B × B)` matrix `X^W` associated to a real
  `((B ⊕ B) × (B ⊕ B))` matrix `W`, with `(X^W)_{k m} = (W_{k m} + W_{k' m'}) +
  i (W_{k m'} - W_{m k'})`.
* `Papers.arxiv_2510_21698.isHermitian_assocHerm`: symmetry of `W` implies Hermitian symmetry
  of `assocHerm W`.
* `Papers.arxiv_2510_21698.assocHerm_quadForm_re` and
  `Papers.arxiv_2510_21698.assocHerm_quadForm_im_eq_zero`: real-valuedness and sum-of-two-real
  quadratic-form decomposition `yᴴ X^W y = aᵀ W a + bᵀ W b` for symmetric `W`.
* `Papers.arxiv_2510_21698.posSemidef_assocHerm` and
  `Papers.arxiv_2510_21698.posSemidef_transpose_assocHerm`: positive semidefiniteness of `W`
  implies positive semidefiniteness of `assocHerm W` and `(assocHerm W)ᵀ`.
* `Papers.arxiv_2510_21698.principalSubmatrix2`,
  `Papers.arxiv_2510_21698.posSemidef_principalSubmatrix2_assocHerm`, and
  `Papers.arxiv_2510_21698.posSemidef_principalSubmatrix2_assocHerm_iff`: `2 × 2` principal
  submatrices of `assocHerm W` and their trace/determinant rotated-cone characterization.
* `Papers.arxiv_2510_21698.jabr_assocHerm` and `Papers.arxiv_2510_21698.jabr_realPsd`:
  the Jabr second-order cone inequalities in complex (`X^W`) and real (`W`) coordinates.
* `Papers.arxiv_2510_21698.fourBusIdx`, `Papers.arxiv_2510_21698.principalSubmatrix4`,
  `Papers.arxiv_2510_21698.permMatrix_transpose_mul_self`,
  `Papers.arxiv_2510_21698.submatrix_perm_eq_conj_permMatrix`,
  `Papers.arxiv_2510_21698.submatrix_perm_eq_transpose_conj_permMatrix`,
  `Papers.arxiv_2510_21698.permuted_jabr_submatrix4`,
  `Papers.arxiv_2510_21698.permuted_jabr_fourBusIdx`, and
  `Papers.arxiv_2510_21698.permuted_jabr_realPsd`: permuted Jabr inequalities under arbitrary
  `S₄` permutations of `W_{k, m, k', m'}` and global permutations of `B ⊕ B`.
* `Papers.arxiv_2510_21698.exists_permuted_jabr_strict_distinct_witness` and
  `Papers.arxiv_2510_21698.exists_posSemidef_assocHerm_not_posSemidef`: explicit `B = Fin 2`
  witnesses demonstrating non-trivial tightness, distinctness of permuted Jabr cones, and strict
  irreversibility of `posSemidef_assocHerm`.

## Source correspondence

* Section III (`\label{section:SDP-C_SDP-R}`, `pscc2026.tex:680-773`):
  * Definition (`\label{definition:SDP-R_to_SDP-C}`, `pscc2026.tex:694-701`) ↔ `assocHerm`,
    `isHermitian_assocHerm`.
  * Quadratic-form real-valuedness (`\label{quadraticform_realvalued}`, `pscc2026.tex:624-626`) ↔
    `assocHerm_quadForm_im_eq_zero`.
  * Contraction PSD preservation (`\label{theorem:W_PSD_X^W_PSD}`, `pscc2026.tex:703-737`) ↔
    `posSemidef_assocHerm`, `posSemidef_transpose_assocHerm`.
  * Complex Jabr inequality (`\label{jabr_X}`, `pscc2026.tex:743-757`) ↔
    `posSemidef_principalSubmatrix2_assocHerm`, `posSemidef_principalSubmatrix2_assocHerm_iff`,
    `assocHerm_diag_re_nonneg`, `jabr_assocHerm`.
  * Real Jabr inequality (`\label{jabr_W}`, `pscc2026.tex:758-763`) ↔ `jabr_realPsd`.
  * Permuted Jabr inequalities (`\label{permuted_jabr_W}`, `pscc2026.tex:764-772`) ↔
    `permuted_jabr_submatrix4`, `permuted_jabr_fourBusIdx`, `permuted_jabr_realPsd`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2510_21698

open Matrix
open scoped ComplexOrder

/-! ### Associated Hermitian contraction of a real `(2n × 2n)` block matrix -/

/-- For a real block matrix `W` indexed by `B ⊕ B` (with `.inl k` indexing the real voltage
coordinate `k` and `.inr k` indexing the imaginary voltage coordinate `k'`), `assocHerm W` is the
associated complex `B × B` matrix `X^W` with entries
`(X^W)_{k m} = (W_{k m} + W_{k' m'}) + i (W_{k m'} - W_{m k'})`. -/
def assocHerm {B : Type*} (W : Matrix (B ⊕ B) (B ⊕ B) ℝ) : Matrix B B ℂ :=
  fun k m ↦ ⟨W (.inl k) (.inl m) + W (.inr k) (.inr m),
    W (.inl k) (.inr m) - W (.inl m) (.inr k)⟩

/-- Definitional unfolding of `assocHerm`. -/
theorem assocHerm_def {B : Type*} (W : Matrix (B ⊕ B) (B ⊕ B) ℝ) :
    assocHerm W = fun k m ↦ ⟨W (.inl k) (.inl m) + W (.inr k) (.inr m),
      W (.inl k) (.inr m) - W (.inl m) (.inr k)⟩ :=
  rfl

@[simp, grind =]
theorem assocHerm_apply {B : Type*} (W : Matrix (B ⊕ B) (B ⊕ B) ℝ) (k m : B) :
    assocHerm W k m = ⟨W (.inl k) (.inl m) + W (.inr k) (.inr m),
      W (.inl k) (.inr m) - W (.inl m) (.inr k)⟩ :=
  rfl

@[simp, grind =]
theorem assocHerm_re {B : Type*} (W : Matrix (B ⊕ B) (B ⊕ B) ℝ) (k m : B) :
    (assocHerm W k m).re = W (.inl k) (.inl m) + W (.inr k) (.inr m) :=
  rfl

@[simp, grind =]
theorem assocHerm_im {B : Type*} (W : Matrix (B ⊕ B) (B ⊕ B) ℝ) (k m : B) :
    (assocHerm W k m).im = W (.inl k) (.inr m) - W (.inl m) (.inr k) :=
  rfl

/-- Every diagonal entry of `assocHerm W` is real and equals `W_{k k} + W_{k' k'}`. -/
@[grind =]
theorem assocHerm_diag {B : Type*} (W : Matrix (B ⊕ B) (B ⊕ B) ℝ) (k : B) :
    assocHerm W k k = ((W (.inl k) (.inl k) + W (.inr k) (.inr k) : ℝ) : ℂ) := by
  apply Complex.ext <;> simp

theorem assocHerm_diag_re {B : Type*} (W : Matrix (B ⊕ B) (B ⊕ B) ℝ) (k : B) :
    (assocHerm W k k).re = W (.inl k) (.inl k) + W (.inr k) (.inr k) :=
  rfl

theorem assocHerm_diag_im {B : Type*} (W : Matrix (B ⊕ B) (B ⊕ B) ℝ) (k : B) :
    (assocHerm W k k).im = 0 :=
  sub_self _

/-- `assocHerm` maps the zero matrix to the zero matrix. -/
@[simp]
theorem assocHerm_zero {B : Type*} :
    assocHerm (0 : Matrix (B ⊕ B) (B ⊕ B) ℝ) = 0 := by
  apply Matrix.ext
  intro k m
  apply Complex.ext <;> simp

/-- `assocHerm` preserves matrix addition. -/
theorem assocHerm_add {B : Type*} (W₁ W₂ : Matrix (B ⊕ B) (B ⊕ B) ℝ) :
    assocHerm (W₁ + W₂) = assocHerm W₁ + assocHerm W₂ := by
  apply Matrix.ext
  intro k m
  apply Complex.ext <;>
    simp only [Matrix.add_apply, Complex.add_re, Complex.add_im, assocHerm_re, assocHerm_im] <;>
    ring

/-- `assocHerm` preserves matrix negation. -/
theorem assocHerm_neg {B : Type*} (W : Matrix (B ⊕ B) (B ⊕ B) ℝ) :
    assocHerm (-W) = -assocHerm W := by
  apply Matrix.ext
  intro k m
  apply Complex.ext <;>
    simp only [Matrix.neg_apply, Complex.neg_re, Complex.neg_im, assocHerm_re, assocHerm_im] <;>
    ring

/-- `assocHerm` preserves matrix subtraction. -/
theorem assocHerm_sub {B : Type*} (W₁ W₂ : Matrix (B ⊕ B) (B ⊕ B) ℝ) :
    assocHerm (W₁ - W₂) = assocHerm W₁ - assocHerm W₂ := by
  apply Matrix.ext
  intro k m
  apply Complex.ext <;>
    simp only [Matrix.sub_apply, Complex.sub_re, Complex.sub_im, assocHerm_re, assocHerm_im] <;>
    ring

/-- `assocHerm` commutes with real scalar multiplication. -/
theorem assocHerm_smul {B : Type*} (c : ℝ) (W : Matrix (B ⊕ B) (B ⊕ B) ℝ) :
    assocHerm (c • W) = c • assocHerm W := by
  apply Matrix.ext
  intro k m
  apply Complex.ext <;>
    simp only [Matrix.smul_apply, smul_eq_mul, Complex.real_smul, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, assocHerm_re, assocHerm_im] <;>
    ring

/-- `assocHerm` packaged as an `ℝ`-linear map from real `(B ⊕ B) × (B ⊕ B)` matrices to complex
`B × B` matrices. -/
def assocHermLinearMap (B : Type*) :
    Matrix (B ⊕ B) (B ⊕ B) ℝ →ₗ[ℝ] Matrix B B ℂ where
  toFun := assocHerm
  map_add' := assocHerm_add
  map_smul' := assocHerm_smul

@[simp]
theorem assocHermLinearMap_apply {B : Type*} (W : Matrix (B ⊕ B) (B ⊕ B) ℝ) :
    assocHermLinearMap B W = assocHerm W :=
  rfl

/-- Real part of the `(k, m)` entry of `(assocHerm W)ᵀ`. -/
@[simp]
theorem transpose_assocHerm_re {B : Type*} (W : Matrix (B ⊕ B) (B ⊕ B) ℝ) (k m : B) :
    ((assocHerm W)ᵀ k m).re = W (.inl m) (.inl k) + W (.inr m) (.inr k) :=
  rfl

/-- Imaginary part of the `(k, m)` entry of `(assocHerm W)ᵀ`, matching the real SDP sine variable
`W_{m k'} - W_{k m'}`. -/
@[simp]
theorem transpose_assocHerm_im {B : Type*} (W : Matrix (B ⊕ B) (B ⊕ B) ℝ) (k m : B) :
    ((assocHerm W)ᵀ k m).im = W (.inl m) (.inr k) - W (.inl k) (.inr m) :=
  rfl

/-- When `W` is symmetric, the real part of `((assocHerm W)ᵀ k m)` agrees with
`W_{k m} + W_{k' m'}`. -/
theorem transpose_assocHerm_re_of_isSymm {B : Type*} {W : Matrix (B ⊕ B) (B ⊕ B) ℝ}
    (hW : W.IsSymm) (k m : B) :
    ((assocHerm W)ᵀ k m).re = W (.inl k) (.inl m) + W (.inr k) (.inr m) := by
  change W (.inl m) (.inl k) + W (.inr m) (.inr k) = W (.inl k) (.inl m) + W (.inr k) (.inr m)
  rw [hW.apply (.inl k) (.inl m), hW.apply (.inr k) (.inr m)]

/-- If `W` is a real symmetric `(B ⊕ B) × (B ⊕ B)` matrix, then its complex contraction
`assocHerm W` is Hermitian. -/
theorem isHermitian_assocHerm {B : Type*} {W : Matrix (B ⊕ B) (B ⊕ B) ℝ} (hW : W.IsSymm) :
    (assocHerm W).IsHermitian := by
  apply Matrix.ext
  intro k m
  have h1 : W (.inl m) (.inl k) = W (.inl k) (.inl m) := hW.apply (.inl k) (.inl m)
  have h2 : W (.inr m) (.inr k) = W (.inr k) (.inr m) := hW.apply (.inr k) (.inr m)
  apply Complex.ext
  · simp only [conjTranspose_apply, Complex.star_def, Complex.conj_re, assocHerm_re, h1, h2]
  · simp only [conjTranspose_apply, Complex.star_def, Complex.conj_im, assocHerm_im]
    ring

/-- If `W` is symmetric, then `(assocHerm W)ᵀ` is also Hermitian. -/
theorem isHermitian_transpose_assocHerm {B : Type*} {W : Matrix (B ⊕ B) (B ⊕ B) ℝ}
    (hW : W.IsSymm) :
    (assocHerm W)ᵀ.IsHermitian :=
  (isHermitian_assocHerm hW).transpose

/-! ### Quadratic-form decomposition and PSD preservation -/

/-- For a real symmetric matrix `W`, the complex Hermitian quadratic form
`y ↦ star y ⬝ᵥ (assocHerm W *ᵥ y)` has zero imaginary part for every `y : B → ℂ`. -/
theorem assocHerm_quadForm_im_eq_zero {B : Type*} [Fintype B]
    {W : Matrix (B ⊕ B) (B ⊕ B) ℝ} (hW : W.IsSymm) (y : B → ℂ) :
    (star y ⬝ᵥ (assocHerm W *ᵥ y)).im = 0 := by
  have hHerm : (assocHerm W).IsHermitian := isHermitian_assocHerm hW
  have hself : star (star y ⬝ᵥ (assocHerm W *ᵥ y)) = star y ⬝ᵥ (assocHerm W *ᵥ y) := by
    rw [← star_dotProduct, star_mulVec, hHerm.eq, ← dotProduct_mulVec]
  exact Complex.conj_eq_iff_im.mp hself

/-- For a real symmetric matrix `W` and any complex vector `y : B → ℂ`, the real part of the
complex quadratic form `star y ⬝ᵥ (assocHerm W *ᵥ y)` decomposes into the sum of two real
quadratic forms `a ⬝ᵥ (W *ᵥ a) + b ⬝ᵥ (W *ᵥ b)`, where `a = (Re y, -Im y)` and
`b = (Im y, Re y)`. -/
theorem assocHerm_quadForm_re {B : Type*} [Fintype B]
    {W : Matrix (B ⊕ B) (B ⊕ B) ℝ} (hW : W.IsSymm) (y : B → ℂ) :
    let a : B ⊕ B → ℝ := Sum.elim (fun k ↦ (y k).re) (fun k ↦ -(y k).im)
    let b : B ⊕ B → ℝ := Sum.elim (fun k ↦ (y k).im) (fun k ↦ (y k).re)
    (star y ⬝ᵥ (assocHerm W *ᵥ y)).re = a ⬝ᵥ (W *ᵥ a) + b ⬝ᵥ (W *ᵥ b) := by
  intro a b
  have expand_real (v : B ⊕ B → ℝ) :
      v ⬝ᵥ (W *ᵥ v) = ∑ k : B, ∑ m : B,
        (v (.inl k) * (W (.inl k) (.inl m) * v (.inl m)) +
          v (.inl k) * (W (.inl k) (.inr m) * v (.inr m)) +
          (v (.inr k) * (W (.inr k) (.inl m) * v (.inl m)) +
            v (.inr k) * (W (.inr k) (.inr m) * v (.inr m)))) := by
    simp only [dotProduct, mulVec, Fintype.sum_sum_type, Finset.mul_sum, mul_add,
      ← Finset.sum_add_distrib]
  rw [expand_real a, expand_real b, ← Finset.sum_add_distrib]
  simp only [dotProduct, mulVec, Finset.mul_sum, Complex.re_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  have hkm : W (.inr k) (.inl m) = W (.inl m) (.inr k) := hW.apply (.inl m) (.inr k)
  simp only [a, b, Sum.elim_inl, Sum.elim_inr, Pi.star_apply, Complex.star_def,
    Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, assocHerm_re, assocHerm_im,
    hkm]
  ring

/-- If a real `(B ⊕ B) × (B ⊕ B)` matrix `W` is positive semidefinite, then its associated
complex `B × B` Hermitian matrix `assocHerm W` is positive semidefinite. -/
theorem posSemidef_assocHerm {B : Type*}
    {W : Matrix (B ⊕ B) (B ⊕ B) ℝ} (hW : W.PosSemidef) :
    (assocHerm W).PosSemidef := by
  have hSymm : W.IsSymm := by
    apply Matrix.ext
    intro i j
    simpa using hW.isHermitian.apply i j
  refine TauCeti.posSemidef_of_support_posSemidef (assocHerm W)
    (isHermitian_assocHerm hSymm) fun x ↦ ?_
  let e : x.support → B := Subtype.val
  let W' : Matrix (x.support ⊕ x.support) (x.support ⊕ x.support) ℝ :=
    W.submatrix (Sum.map e e) (Sum.map e e)
  have hW' : W'.PosSemidef := hW.submatrix (Sum.map e e)
  have hSymm' : W'.IsSymm := by
    apply Matrix.ext
    intro i j
    simpa using hW'.isHermitian.apply i j
  have hEq : (Matrix.of fun i j : x.support ↦ assocHerm W (i : B) (j : B)) = assocHerm W' := by
    apply Matrix.ext
    intro i j
    apply Complex.ext <;> simp [W', e]
  rw [hEq]
  refine PosSemidef.of_dotProduct_mulVec_nonneg (isHermitian_assocHerm hSymm') fun y ↦ ?_
  rw [Complex.nonneg_iff]
  refine ⟨?_, (assocHerm_quadForm_im_eq_zero hSymm' y).symm⟩
  rw [assocHerm_quadForm_re hSymm' y]
  let a : x.support ⊕ x.support → ℝ := Sum.elim (fun k ↦ (y k).re) (fun k ↦ -(y k).im)
  let b : x.support ⊕ x.support → ℝ := Sum.elim (fun k ↦ (y k).im) (fun k ↦ (y k).re)
  have ha : 0 ≤ a ⬝ᵥ (W' *ᵥ a) := by simpa using hW'.dotProduct_mulVec_nonneg a
  have hb : 0 ≤ b ⬝ᵥ (W' *ᵥ b) := by simpa using hW'.dotProduct_mulVec_nonneg b
  exact add_nonneg ha hb

/-- If `W` is positive semidefinite, then the transpose `(assocHerm W)ᵀ` (whose imaginary part
matches `s_{k m} = W_{m k'} - W_{k m'}`) is also positive semidefinite. -/
theorem posSemidef_transpose_assocHerm {B : Type*}
    {W : Matrix (B ⊕ B) (B ⊕ B) ℝ} (hW : W.PosSemidef) :
    (assocHerm W)ᵀ.PosSemidef :=
  (posSemidef_assocHerm hW).transpose

/-! ### `2 × 2` principal submatrices and Jabr inequalities -/

/-- The `2 × 2` principal submatrix of a complex `B × B` matrix `A` indexed by `(k, m)`. -/
def principalSubmatrix2 {B : Type*} (A : Matrix B B ℂ) (k m : B) : Matrix (Fin 2) (Fin 2) ℂ :=
  A.submatrix ![k, m] ![k, m]

/-- Definitional unfolding of `principalSubmatrix2`. -/
theorem principalSubmatrix2_def {B : Type*} (A : Matrix B B ℂ) (k m : B) :
    principalSubmatrix2 A k m = A.submatrix ![k, m] ![k, m] :=
  rfl

@[simp, grind =]
theorem principalSubmatrix2_apply {B : Type*} (A : Matrix B B ℂ) (k m : B) (i j : Fin 2) :
    principalSubmatrix2 A k m i j = A (![k, m] i) (![k, m] j) :=
  rfl

/-- Every `2 × 2` principal submatrix of `assocHerm W` is Hermitian whenever `W` is symmetric. -/
theorem isHermitian_principalSubmatrix2_assocHerm {B : Type*}
    {W : Matrix (B ⊕ B) (B ⊕ B) ℝ} (hW : W.IsSymm) (k m : B) :
    (principalSubmatrix2 (assocHerm W) k m).IsHermitian :=
  (isHermitian_assocHerm hW).submatrix ![k, m]

/-- Every `2 × 2` principal submatrix of `assocHerm W` is positive semidefinite whenever `W` is
positive semidefinite. -/
theorem posSemidef_principalSubmatrix2_assocHerm {B : Type*}
    {W : Matrix (B ⊕ B) (B ⊕ B) ℝ} (hW : W.PosSemidef) (k m : B) :
    (principalSubmatrix2 (assocHerm W) k m).PosSemidef :=
  (posSemidef_assocHerm hW).submatrix ![k, m]

private theorem posSemidef_fin_two_iff_re {H : Matrix (Fin 2) (Fin 2) ℂ} (hH : H.IsHermitian) :
    H.PosSemidef ↔
      0 ≤ (H 0 0).re ∧ 0 ≤ (H 1 1).re ∧
        (H 0 1).re ^ 2 + (H 0 1).im ^ 2 ≤ (H 0 0).re * (H 1 1).re := by
  have h10 : H 1 0 = star (H 0 1) := by
    simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hH.symm 1) 0
  have h00_im : (H 0 0).im = 0 := by
    simpa using congrArg Complex.im (hH.coe_re_apply_self 0).symm
  have h11_im : (H 1 1).im = 0 := by
    simpa using congrArg Complex.im (hH.coe_re_apply_self 1).symm
  refine ⟨fun hpsd ↦ ?_, fun ⟨h00, h11, hdet⟩ ↦ ?_⟩
  · have h00 : 0 ≤ (H 0 0).re := (Complex.nonneg_iff.mp (hpsd.diag_nonneg (i := 0))).1
    have h11 : 0 ≤ (H 1 1).re := (Complex.nonneg_iff.mp (hpsd.diag_nonneg (i := 1))).1
    have hdet : 0 ≤ (H.det).re := (Complex.nonneg_iff.mp hpsd.det_nonneg).1
    rw [Matrix.det_fin_two, h10, Complex.star_def, Complex.sub_re, Complex.mul_re,
      Complex.mul_re, h00_im, h11_im, Complex.conj_re, Complex.conj_im] at hdet
    exact ⟨h00, h11, by linarith⟩
  · refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hH fun x ↦ ?_
    rw [Complex.nonneg_iff]
    refine ⟨?_, ?_⟩
    · have hexp : (star x ⬝ᵥ (H *ᵥ x)).re =
          (H 0 0).re * ((x 0).re ^ 2 + (x 0).im ^ 2) +
          2 * ((H 0 1).re * ((x 0).re * (x 1).re + (x 0).im * (x 1).im) +
               (H 0 1).im * ((x 0).im * (x 1).re - (x 0).re * (x 1).im)) +
          (H 1 1).re * ((x 1).re ^ 2 + (x 1).im ^ 2) := by
        simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, Fin.isValue, Pi.star_apply,
          Complex.star_def, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
          Complex.conj_re, Complex.conj_im, h10, h00_im, h11_im]
        ring
      rw [hexp]
      rcases eq_or_lt_of_le h00 with h0 | hpos
      · have hr : (H 0 1).re = 0 := by nlinarith
        have hi : (H 0 1).im = 0 := by nlinarith
        rw [← h0, hr, hi]
        nlinarith [sq_nonneg (x 1).re, sq_nonneg (x 1).im]
      · have hmul : 0 ≤ (H 0 0).re * ((H 0 0).re * ((x 0).re ^ 2 + (x 0).im ^ 2) +
            2 * ((H 0 1).re * ((x 0).re * (x 1).re + (x 0).im * (x 1).im) +
                 (H 0 1).im * ((x 0).im * (x 1).re - (x 0).re * (x 1).im)) +
            (H 1 1).re * ((x 1).re ^ 2 + (x 1).im ^ 2)) := by
          have hid : (H 0 0).re * ((H 0 0).re * ((x 0).re ^ 2 + (x 0).im ^ 2) +
              2 * ((H 0 1).re * ((x 0).re * (x 1).re + (x 0).im * (x 1).im) +
                   (H 0 1).im * ((x 0).im * (x 1).re - (x 0).re * (x 1).im)) +
              (H 1 1).re * ((x 1).re ^ 2 + (x 1).im ^ 2)) =
            ((H 0 0).re * (x 0).re + (H 0 1).re * (x 1).re - (H 0 1).im * (x 1).im) ^ 2 +
            ((H 0 0).re * (x 0).im + (H 0 1).re * (x 1).im + (H 0 1).im * (x 1).re) ^ 2 +
            ((H 0 0).re * (H 1 1).re - ((H 0 1).re ^ 2 + (H 0 1).im ^ 2)) *
              ((x 1).re ^ 2 + (x 1).im ^ 2) := by ring
          rw [hid]
          nlinarith [sq_nonneg ((H 0 0).re * (x 0).re + (H 0 1).re * (x 1).re -
              (H 0 1).im * (x 1).im),
            sq_nonneg ((H 0 0).re * (x 0).im + (H 0 1).re * (x 1).im +
              (H 0 1).im * (x 1).re),
            sq_nonneg (x 1).re, sq_nonneg (x 1).im]
        exact nonneg_of_mul_nonneg_right hmul hpos
    · have hself : star (star x ⬝ᵥ (H *ᵥ x)) = star x ⬝ᵥ (H *ᵥ x) := by
        rw [← star_dotProduct, star_mulVec, hH.eq, ← dotProduct_mulVec]
      exact (Complex.conj_eq_iff_im.mp hself).symm

/-- For a real symmetric matrix `W` and indices `k, m : B`, the `2 × 2` principal submatrix
`principalSubmatrix2 (assocHerm W) k m` is positive semidefinite if and only if both diagonal
entries are nonnegative and the complex Jabr inequality holds. -/
theorem posSemidef_principalSubmatrix2_assocHerm_iff {B : Type*}
    {W : Matrix (B ⊕ B) (B ⊕ B) ℝ} (hW : W.IsSymm) (k m : B) :
    (principalSubmatrix2 (assocHerm W) k m).PosSemidef ↔
      0 ≤ (assocHerm W k k).re ∧ 0 ≤ (assocHerm W m m).re ∧
        ((assocHerm W k m).re) ^ 2 + ((assocHerm W k m).im) ^ 2 ≤
          (assocHerm W k k).re * (assocHerm W m m).re := by
  simpa using posSemidef_fin_two_iff_re (isHermitian_principalSubmatrix2_assocHerm hW k m)

/-- Every diagonal entry of `assocHerm W` has nonnegative real part when `W` is positive
semidefinite. -/
theorem assocHerm_diag_re_nonneg {B : Type*}
    {W : Matrix (B ⊕ B) (B ⊕ B) ℝ} (hW : W.PosSemidef) (k : B) :
    0 ≤ (assocHerm W k k).re :=
  (Complex.nonneg_iff.mp ((posSemidef_assocHerm hW).diag_nonneg (i := k))).1

/-- Complex Jabr second-order cone inequality for `assocHerm W`: when `W` is positive
semidefinite, `(Re X^W_{k m})² + (Im X^W_{k m})² ≤ Re X^W_{k k} · Re X^W_{m m}`. -/
theorem jabr_assocHerm {B : Type*}
    {W : Matrix (B ⊕ B) (B ⊕ B) ℝ} (hW : W.PosSemidef) (k m : B) :
    ((assocHerm W k m).re) ^ 2 + ((assocHerm W k m).im) ^ 2 ≤
      (assocHerm W k k).re * (assocHerm W m m).re := by
  have hSymm : W.IsSymm := Matrix.isHermitian_iff_isSymm.mp hW.isHermitian
  exact ((posSemidef_principalSubmatrix2_assocHerm_iff hSymm k m).mp
    (posSemidef_principalSubmatrix2_assocHerm hW k m)).2.2

/-- Real Jabr second-order cone inequality implied by `W ⪰ 0`: for every pair of buses `k, m : B`,
`(W_{k m} + W_{k' m'})² + (W_{m k'} - W_{k m'})² ≤ (W_{k k} + W_{k' k'}) (W_{m m} + W_{m' m'})`. -/
theorem jabr_realPsd {B : Type*}
    {W : Matrix (B ⊕ B) (B ⊕ B) ℝ} (hW : W.PosSemidef) (k m : B) :
    (W (.inl k) (.inl m) + W (.inr k) (.inr m)) ^ 2 +
      (W (.inl m) (.inr k) - W (.inl k) (.inr m)) ^ 2 ≤
      (W (.inl k) (.inl k) + W (.inr k) (.inr k)) *
        (W (.inl m) (.inl m) + W (.inr m) (.inr m)) := by
  have h := jabr_assocHerm hW k m
  simp only [assocHerm_re, assocHerm_im] at h
  linarith [show (W (.inl m) (.inr k) - W (.inl k) (.inr m)) ^ 2 =
    (W (.inl k) (.inr m) - W (.inl m) (.inr k)) ^ 2 by ring]

/-! ### `4 × 4` principal submatrices and permuted Jabr inequalities -/

/-- The four real/imaginary coordinate indices `(k, m, k', m')` in `B ⊕ B` associated to a pair
of buses `(k, m)`. -/
def fourBusIdx {B : Type*} (k m : B) : Fin 4 → B ⊕ B :=
  ![.inl k, .inl m, .inr k, .inr m]

/-- Definitional unfolding of `fourBusIdx`. -/
theorem fourBusIdx_def {B : Type*} (k m : B) :
    fourBusIdx k m = ![.inl k, .inl m, .inr k, .inr m] :=
  rfl

@[simp]
theorem fourBusIdx_zero {B : Type*} (k m : B) : fourBusIdx k m 0 = .inl k := rfl

@[simp]
theorem fourBusIdx_one {B : Type*} (k m : B) : fourBusIdx k m 1 = .inl m := rfl

@[simp]
theorem fourBusIdx_two {B : Type*} (k m : B) : fourBusIdx k m 2 = .inr k := rfl

@[simp]
theorem fourBusIdx_three {B : Type*} (k m : B) : fourBusIdx k m 3 = .inr m := rfl

/-- The `4 × 4` principal submatrix `W_{k, m, k', m'}` extracted along `fourBusIdx k m`. -/
def principalSubmatrix4 {B : Type*} (W : Matrix (B ⊕ B) (B ⊕ B) ℝ) (k m : B) :
    Matrix (Fin 4) (Fin 4) ℝ :=
  W.submatrix (fourBusIdx k m) (fourBusIdx k m)

/-- Definitional unfolding of `principalSubmatrix4`. -/
theorem principalSubmatrix4_def {B : Type*} (W : Matrix (B ⊕ B) (B ⊕ B) ℝ) (k m : B) :
    principalSubmatrix4 W k m = W.submatrix (fourBusIdx k m) (fourBusIdx k m) :=
  rfl

@[simp, grind =]
theorem principalSubmatrix4_apply {B : Type*} (W : Matrix (B ⊕ B) (B ⊕ B) ℝ)
    (k m : B) (i j : Fin 4) :
    principalSubmatrix4 W k m i j = W (fourBusIdx k m i) (fourBusIdx k m j) :=
  rfl

/-- The `4 × 4` principal submatrix `principalSubmatrix4 W k m` is positive semidefinite whenever
`W` is positive semidefinite. -/
theorem posSemidef_principalSubmatrix4 {B : Type*}
    {W : Matrix (B ⊕ B) (B ⊕ B) ℝ} (hW : W.PosSemidef) (k m : B) :
    (principalSubmatrix4 W k m).PosSemidef :=
  hW.submatrix (fourBusIdx k m)

/-- Every permutation matrix `σ.permMatrix ℝ` is orthogonal:
`(σ.permMatrix ℝ)ᵀ * σ.permMatrix ℝ = 1`. -/
theorem permMatrix_transpose_mul_self {n : Type*} [Fintype n] [DecidableEq n]
    (σ : Equiv.Perm n) :
    (σ.permMatrix ℝ)ᵀ * σ.permMatrix ℝ = 1 := by
  rw [Matrix.transpose_permMatrix, ← Matrix.permMatrix_mul, mul_inv_cancel, Matrix.permMatrix_one]

/-- Row-column permutation of any square real matrix `M` by `σ : Equiv.Perm n` coincides with
the orthogonal congruence `σ.permMatrix ℝ * M * (σ.permMatrix ℝ)ᵀ`. -/
theorem submatrix_perm_eq_conj_permMatrix {n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix n n ℝ) (σ : Equiv.Perm n) :
    M.submatrix σ σ = σ.permMatrix ℝ * M * (σ.permMatrix ℝ)ᵀ := by
  rw [Matrix.transpose_permMatrix]
  change M.submatrix σ σ = σ.toPEquiv.toMatrix * M * (σ⁻¹).toPEquiv.toMatrix
  rw [PEquiv.toMatrix_toPEquiv_mul, PEquiv.mul_toMatrix_toPEquiv, Matrix.submatrix_submatrix]
  rfl

/-- In terms of the orthogonal matrix `Q = (σ⁻¹).permMatrix ℝ`, row-column permutation of `M`
by `σ` equals `Qᵀ * M * Q`. -/
theorem submatrix_perm_eq_transpose_conj_permMatrix {n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix n n ℝ) (σ : Equiv.Perm n) :
    M.submatrix σ σ = ((σ⁻¹).permMatrix ℝ)ᵀ * M * (σ⁻¹).permMatrix ℝ := by
  simp only [submatrix_perm_eq_conj_permMatrix, Matrix.transpose_permMatrix, inv_inv]

/-- Any `4 × 4` real positive-semidefinite matrix satisfies the Jabr inequality along its four
coordinates `(0, 1, 2, 3)`. -/
private theorem jabr_fin4 {S : Matrix (Fin 4) (Fin 4) ℝ} (hS : S.PosSemidef) :
    (S 0 1 + S 2 3) ^ 2 + (S 0 3 - S 1 2) ^ 2 ≤
      (S 0 0 + S 2 2) * (S 1 1 + S 3 3) := by
  let idx2 : Fin 2 ⊕ Fin 2 → Fin 4 := Sum.elim ![0, 1] ![2, 3]
  have hW' : (S.submatrix idx2 idx2).PosSemidef := hS.submatrix idx2
  have h := jabr_realPsd hW' (0 : Fin 2) (1 : Fin 2)
  simp only [idx2, submatrix_apply, Sum.elim_inl, Sum.elim_inr, cons_val_zero, cons_val_one,
    cons_val_fin_one] at h
  linarith [show (S 0 3 - S 1 2) ^ 2 = (S 1 2 - S 0 3) ^ 2 by ring]

/-- Permuted Jabr inequality on the `4 × 4` principal submatrix `W_{k, m, k', m'}`: for every
row-column permutation `σ : Equiv.Perm (Fin 4)`, the permuted submatrix
`S = (principalSubmatrix4 W k m).submatrix σ σ` satisfies
`(S 0 1 + S 2 3)² + (S 0 3 - S 1 2)² ≤ (S 0 0 + S 2 2) (S 1 1 + S 3 3)`. -/
theorem permuted_jabr_submatrix4 {B : Type*}
    {W : Matrix (B ⊕ B) (B ⊕ B) ℝ} (hW : W.PosSemidef) (k m : B) (σ : Equiv.Perm (Fin 4)) :
    let S := (principalSubmatrix4 W k m).submatrix σ σ
    (S 0 1 + S 2 3) ^ 2 + (S 0 3 - S 1 2) ^ 2 ≤
      (S 0 0 + S 2 2) * (S 1 1 + S 3 3) :=
  jabr_fin4 ((posSemidef_principalSubmatrix4 hW k m).submatrix σ)

/-- Unfolded coordinate form of the permuted Jabr inequality `c_σ² + s_σ² ≤ r_σ t_σ` along
`idx = fourBusIdx k m` under any permutation `σ : Equiv.Perm (Fin 4)`. -/
theorem permuted_jabr_fourBusIdx {B : Type*}
    {W : Matrix (B ⊕ B) (B ⊕ B) ℝ} (hW : W.PosSemidef) (k m : B) (σ : Equiv.Perm (Fin 4)) :
    let idx := fourBusIdx k m
    (W (idx (σ 0)) (idx (σ 1)) + W (idx (σ 2)) (idx (σ 3))) ^ 2 +
      (W (idx (σ 0)) (idx (σ 3)) - W (idx (σ 1)) (idx (σ 2))) ^ 2 ≤
      (W (idx (σ 0)) (idx (σ 0)) + W (idx (σ 2)) (idx (σ 2))) *
        (W (idx (σ 1)) (idx (σ 1)) + W (idx (σ 3)) (idx (σ 3))) := by
  simpa only [principalSubmatrix4_apply, submatrix_apply] using permuted_jabr_submatrix4 hW k m σ

/-- Global permuted Jabr inequality: for any positive-semidefinite `W` indexed by `B ⊕ B`, any
permutation `σ : Equiv.Perm (B ⊕ B)`, and any `k, m : B`, the `σ`-permuted cosine, sine, and
diagonal-sum quantities satisfy `c_σ² + s_σ² ≤ r_σ t_σ`. -/
theorem permuted_jabr_realPsd {B : Type*}
    {W : Matrix (B ⊕ B) (B ⊕ B) ℝ} (hW : W.PosSemidef)
    (σ : Equiv.Perm (B ⊕ B)) (k m : B) :
    (W (σ (.inl k)) (σ (.inl m)) + W (σ (.inr k)) (σ (.inr m))) ^ 2 +
      (W (σ (.inl k)) (σ (.inr m)) - W (σ (.inl m)) (σ (.inr k))) ^ 2 ≤
      (W (σ (.inl k)) (σ (.inl k)) + W (σ (.inr k)) (σ (.inr k))) *
        (W (σ (.inl m)) (σ (.inl m)) + W (σ (.inr m)) (σ (.inr m))) := by
  have h := jabr_realPsd (hW.submatrix σ) k m
  simp only [submatrix_apply] at h
  linarith [show (W (σ (.inl k)) (σ (.inr m)) - W (σ (.inl m)) (σ (.inr k))) ^ 2 =
    (W (σ (.inl m)) (σ (.inr k)) - W (σ (.inl k)) (σ (.inr m))) ^ 2 by ring]

/-! ### Non-vacuity, tightness, and separation witnesses on `B = Fin 2` -/

private def witnessVecU : Fin 2 ⊕ Fin 2 → ℝ := Sum.elim ![1, 1] ![2, 3]

private def witnessVecV : Fin 2 ⊕ Fin 2 → ℝ := Sum.elim ![-1, 1] ![-3, 2]

private def permutedJabrWitnessMatrix : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ :=
  vecMulVec (star witnessVecU) witnessVecU + vecMulVec (star witnessVecV) witnessVecV

private theorem posSemidef_permutedJabrWitnessMatrix : permutedJabrWitnessMatrix.PosSemidef :=
  (posSemidef_vecMulVec_star_self witnessVecU).add (posSemidef_vecMulVec_star_self witnessVecV)

/-- Concrete `B = Fin 2` witness demonstrating that a non-identity permutation
`σ : Equiv.Perm (Fin 4)` on a positive-semidefinite matrix `W` produces a genuinely distinct,
tight rotated-cone bound (`104 = 104` with non-vanishing cosine and sine terms) where the
unpermuted Jabr inequality has strict slack (`4 < 225`). -/
theorem exists_permuted_jabr_strict_distinct_witness :
    ∃ (W : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ) (σ : Equiv.Perm (Fin 4)),
      W.PosSemidef ∧ σ ≠ 1 ∧
      let S₀ := principalSubmatrix4 W 0 1
      let S := S₀.submatrix σ σ
      (S₀ 0 1 + S₀ 2 3) ^ 2 + (S₀ 0 3 - S₀ 1 2) ^ 2 <
        (S₀ 0 0 + S₀ 2 2) * (S₀ 1 1 + S₀ 3 3) ∧
      0 < (S 0 1 + S 2 3) ^ 2 ∧
      0 < (S 0 3 - S 1 2) ^ 2 ∧
      (S 0 1 + S 2 3) ^ 2 + (S 0 3 - S 1 2) ^ 2 =
        (S 0 0 + S 2 2) * (S 1 1 + S 3 3) ∧
      (S 0 0 + S 2 2) * (S 1 1 + S 3 3) ≠
        (S₀ 0 0 + S₀ 2 2) * (S₀ 1 1 + S₀ 3 3) := by
  refine ⟨permutedJabrWitnessMatrix, Equiv.swap 1 2, posSemidef_permutedJabrWitnessMatrix, ?_, ?_⟩
  · intro h
    have h1 : (Equiv.swap (1 : Fin 4) 2) 1 = (1 : Fin 4) := by rw [h]; rfl
    revert h1
    decide
  · dsimp only
    have hswap0 : (Equiv.swap (1 : Fin 4) 2) 0 = 0 := by decide
    have hswap1 : (Equiv.swap (1 : Fin 4) 2) 1 = 2 := by decide
    have hswap2 : (Equiv.swap (1 : Fin 4) 2) 2 = 1 := by decide
    have hswap3 : (Equiv.swap (1 : Fin 4) 2) 3 = 3 := by decide
    simp only [submatrix_apply, hswap0, hswap1, hswap2, hswap3, principalSubmatrix4_apply,
      fourBusIdx_zero, fourBusIdx_one, fourBusIdx_two, fourBusIdx_three]
    simp only [permutedJabrWitnessMatrix, Matrix.add_apply, vecMulVec_apply, star_trivial]
    norm_num [witnessVecU, witnessVecV, Sum.elim_inl, Sum.elim_inr]

/-- There exists a real symmetric matrix `W` on `Fin 2 ⊕ Fin 2` whose complex Hermitian
contraction `assocHerm W` is positive semidefinite (so every unpermuted Jabr inequality holds),
yet `W` itself violates a permuted Jabr inequality and is therefore not positive semidefinite. -/
theorem exists_posSemidef_assocHerm_not_posSemidef :
    ∃ W : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ,
      W.IsSymm ∧ (assocHerm W).PosSemidef ∧ ¬ W.PosSemidef := by
  let P : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ := Matrix.of fun i j ↦
    if (i = .inl 0 ∧ j = .inr 0) ∨ (i = .inr 0 ∧ j = .inl 0) then 1 else 0
  let W : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ := permutedJabrWitnessMatrix + P
  have hPsymm : P.IsSymm := by
    apply Matrix.ext
    intro i j
    rcases i with i | i <;> rcases j with j | j <;> fin_cases i <;> fin_cases j <;> simp [P]
  have hWsymm0 : permutedJabrWitnessMatrix.IsSymm := by
    apply Matrix.ext
    intro i j
    simpa using posSemidef_permutedJabrWitnessMatrix.isHermitian.apply i j
  refine ⟨W, hWsymm0.add hPsymm, ?_, ?_⟩
  · have hEq : assocHerm P = 0 := by
      apply Matrix.ext
      intro k m
      fin_cases k <;> fin_cases m <;> (apply Complex.ext <;> simp [P])
    rw [show W = permutedJabrWitnessMatrix + P from rfl, assocHerm_add, hEq, add_zero]
    exact posSemidef_assocHerm posSemidef_permutedJabrWitnessMatrix
  · intro hPSD
    have hperm := permuted_jabr_submatrix4 hPSD 0 1 (Equiv.swap 1 2)
    dsimp only at hperm
    have hswap0 : (Equiv.swap (1 : Fin 4) 2) 0 = 0 := by decide
    have hswap1 : (Equiv.swap (1 : Fin 4) 2) 1 = 2 := by decide
    have hswap2 : (Equiv.swap (1 : Fin 4) 2) 2 = 1 := by decide
    have hswap3 : (Equiv.swap (1 : Fin 4) 2) 3 = 3 := by decide
    simp only [submatrix_apply, hswap0, hswap1, hswap2, hswap3, principalSubmatrix4_apply,
      fourBusIdx_zero, fourBusIdx_one, fourBusIdx_two, fourBusIdx_three] at hperm
    simp only [W, permutedJabrWitnessMatrix, Matrix.add_apply, vecMulVec_apply,
      star_trivial] at hperm
    norm_num [P, witnessVecU, witnessVecV, Sum.elim_inl, Sum.elim_inr] at hperm

end Papers.arxiv_2510_21698
