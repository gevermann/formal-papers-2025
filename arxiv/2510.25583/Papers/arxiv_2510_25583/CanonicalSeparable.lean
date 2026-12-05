module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kenta Kasai, "Systematic Non-Binary
   Extension of LDPC-CSS Codes Preserving Orthogonality", arXiv:2510.25583 (v2),
   https://arxiv.org/abs/2510.25583. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_25583.Defs

import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Projection
import Mathlib.RingTheory.Finiteness.Basic

/-!
# Canonical Separable Assignment and Codeword Preservation

This module formalizes Section 4 (`Canonical Feasible Assignment for Any Even Overlap`) of
`arXiv:2510.25583v2`. Over any field `F` of characteristic `2`, the canonical separable assignment
(CSA) sets nonzero entries to `α ^ (A i + C j)` in `HΓ` and `α ^ (B i' - C j)` in `HΔ`, yielding
constant overlap products `α ^ (A i + B i')` and CSS orthogonality for arbitrary even overlaps.

We also formalize the CSA distance limitation: its column exponents factor out via `α ^ (-C j)`
and `α ^ (C j)`, so every binary codeword `x ∈ ker HC` lifts to a same-support codeword
`csaLiftX α C x ∈ ker HΓ`, and by `ZMod 2`-linear subfield descent every non-stabilizer binary
operator stays outside the extended stabilizer row space. Thus CSA extensions never increase
`distX`, `distZ`, or `minDist` beyond the binary code.

## Main declarations

* `Papers.arxiv_2510_25583.csaMatrixX`, `Papers.arxiv_2510_25583.csaMatrixZ`,
  `Papers.arxiv_2510_25583.csaCSSCode`: CSA extension matrices and `CSSCode` packaging.
* `Papers.arxiv_2510_25583.isCSSPair_csaMatrix_of_even_overlap`,
  `Papers.arxiv_2510_25583.isSupportPreservingExtension_csaMatrix_of_isCSSPair`: arbitrary
  even-overlap orthogonality and `GaloisField 2 m` specialization.
* `Papers.arxiv_2510_25583.binaryToField`, `Papers.arxiv_2510_25583.csaLiftX`,
  `Papers.arxiv_2510_25583.csaLiftZ`: characteristic-`2` embedding and codeword lifts.
* `Papers.arxiv_2510_25583.csaLiftX_mem_checkedBy_iff`,
  `Papers.arxiv_2510_25583.csaLiftZ_mem_checkedBy_iff`,
  `Papers.arxiv_2510_25583.mem_generatedBy_of_map_mem_generatedBy`,
  `Papers.arxiv_2510_25583.csaLiftX_not_mem_generatedBy`,
  `Papers.arxiv_2510_25583.csaLiftZ_not_mem_generatedBy`: kernel preservation and row-space
  exclusion.
* `Papers.arxiv_2510_25583.distZ_csaCode_le`, `Papers.arxiv_2510_25583.distX_csaCode_le`,
  `Papers.arxiv_2510_25583.minDist_csaCode_le`, and `TauCeti.fourQubitCSSCode` witnesses.

## Source correspondence

Formalizes Section 4 (`\label{subsec:canonical_assignment}`, Definition 1
`\label{eq:canonical_assignment}`, compiled lines 547--628, excluding `%`-commented lines) of
`main.tex` (`arXiv:2510.25583v2`).
-/

public section

namespace Papers.arxiv_2510_25583

open Finset Matrix

variable {ι ρX ρZ R S F : Type*} {n : ℕ}

/-! ### 1. Canonical Separable Assignment and Even-Overlap Feasibility -/

section CanonicalSeparableAssignment

/-- Canonical separable `X`-type extension matrix with nonzero entries `α ^ (A i + C j).val`. -/
def csaMatrixX [Zero R] [DecidableEq R] [Field F]
    (HC : Matrix ρX ι R) (α : Fˣ) (A : ρX → ZMod n) (C : ι → ZMod n) : Matrix ρX ι F :=
  mulExtMatrix HC α (fun i j ↦ A i + C j)

/-- Canonical separable `Z`-type extension matrix with nonzero entries `α ^ (B i' - C j).val`. -/
def csaMatrixZ [Zero R] [DecidableEq R] [Field F]
    (HD : Matrix ρZ ι R) (α : Fˣ) (B : ρZ → ZMod n) (C : ι → ZMod n) : Matrix ρZ ι F :=
  mulExtMatrix HD α (fun i' j ↦ B i' - C j)

/-- Unfolding characterization of `csaMatrixX`. -/
theorem csaMatrixX_def [Zero R] [DecidableEq R] [Field F]
    (HC : Matrix ρX ι R) (α : Fˣ) (A : ρX → ZMod n) (C : ι → ZMod n) :
    csaMatrixX HC α A C = mulExtMatrix HC α (fun i j ↦ A i + C j) := by unfold csaMatrixX; rfl

/-- Unfolding characterization of `csaMatrixZ`. -/
theorem csaMatrixZ_def [Zero R] [DecidableEq R] [Field F]
    (HD : Matrix ρZ ι R) (α : Fˣ) (B : ρZ → ZMod n) (C : ι → ZMod n) :
    csaMatrixZ HD α B C = mulExtMatrix HD α (fun i' j ↦ B i' - C j) := by unfold csaMatrixZ; rfl

/-- Entrywise evaluation of `csaMatrixX`. -/
@[simp, grind =]
theorem csaMatrixX_apply [Zero R] [DecidableEq R] [Field F]
    (HC : Matrix ρX ι R) (α : Fˣ) (A : ρX → ZMod n) (C : ι → ZMod n) (i : ρX) (j : ι) :
    csaMatrixX HC α A C i j =
      if HC i j = 0 then 0 else ((unitPow α (A i + C j) : Fˣ) : F) := by
  rw [csaMatrixX_def, mulExtMatrix_apply]

/-- Entrywise evaluation of `csaMatrixZ`. -/
@[simp, grind =]
theorem csaMatrixZ_apply [Zero R] [DecidableEq R] [Field F]
    (HD : Matrix ρZ ι R) (α : Fˣ) (B : ρZ → ZMod n) (C : ι → ZMod n) (i' : ρZ) (j : ι) :
    csaMatrixZ HD α B C i' j =
      if HD i' j = 0 then 0 else ((unitPow α (B i' - C j) : Fˣ) : F) := by
  rw [csaMatrixZ_def, mulExtMatrix_apply]

/-- A zero entry of `HC` remains zero in `csaMatrixX HC α A C`. -/
theorem csaMatrixX_apply_of_eq_zero [Zero R] [DecidableEq R] [Field F] {HC : Matrix ρX ι R}
    (α : Fˣ) (A : ρX → ZMod n) (C : ι → ZMod n) {i : ρX} {j : ι} (h0 : HC i j = 0) :
    csaMatrixX HC α A C i j = 0 := by simp [h0]

/-- A nonzero entry `(i, j)` of `HC` maps to `unitPow α (A i + C j)` in `csaMatrixX`. -/
theorem csaMatrixX_apply_of_ne_zero [Zero R] [DecidableEq R] [Field F] {HC : Matrix ρX ι R}
    (α : Fˣ) (A : ρX → ZMod n) (C : ι → ZMod n) {i : ρX} {j : ι} (h0 : HC i j ≠ 0) :
    csaMatrixX HC α A C i j = ((unitPow α (A i + C j) : Fˣ) : F) := by simp [h0]

/-- A zero entry of `HD` remains zero in `csaMatrixZ HD α B C`. -/
theorem csaMatrixZ_apply_of_eq_zero [Zero R] [DecidableEq R] [Field F] {HD : Matrix ρZ ι R}
    (α : Fˣ) (B : ρZ → ZMod n) (C : ι → ZMod n) {i' : ρZ} {j : ι} (h0 : HD i' j = 0) :
    csaMatrixZ HD α B C i' j = 0 := by simp [h0]

/-- A nonzero entry `(i', j)` of `HD` maps to `unitPow α (B i' - C j)` in `csaMatrixZ`. -/
theorem csaMatrixZ_apply_of_ne_zero [Zero R] [DecidableEq R] [Field F] {HD : Matrix ρZ ι R}
    (α : Fˣ) (B : ρZ → ZMod n) (C : ι → ZMod n) {i' : ρZ} {j : ι} (h0 : HD i' j ≠ 0) :
    csaMatrixZ HD α B C i' j = ((unitPow α (B i' - C j) : Fˣ) : F) := by simp [h0]

/-- Negating the column exponent vector `C` converts `csaMatrixZ` to `csaMatrixX`. -/
theorem csaMatrixZ_eq_csaMatrixX [Zero R] [DecidableEq R] [Field F]
    (HD : Matrix ρZ ι R) (α : Fˣ) (B : ρZ → ZMod n) (C : ι → ZMod n) :
    csaMatrixZ HD α B C = csaMatrixX HD α B (-C) := by ext i' j; simp [sub_eq_add_neg]

/-- Negating the column exponent vector `C` converts `csaMatrixX` to `csaMatrixZ`. -/
theorem csaMatrixX_eq_csaMatrixZ [Zero R] [DecidableEq R] [Field F]
    (HC : Matrix ρX ι R) (α : Fˣ) (A : ρX → ZMod n) (C : ι → ZMod n) :
    csaMatrixX HC α A C = csaMatrixZ HC α A (-C) := by ext i j; simp [sub_eq_add_neg]

/-- `csaMatrixX HC α A C` has the same support as `HC`. -/
theorem sameSupport_csaMatrixX [Zero R] [DecidableEq R] [Field F]
    (HC : Matrix ρX ι R) (α : Fˣ) (A : ρX → ZMod n) (C : ι → ZMod n) :
    SameSupport HC (csaMatrixX HC α A C) := by
  rw [csaMatrixX_def]; exact sameSupport_mulExtMatrix HC α (fun i j ↦ A i + C j)

/-- `csaMatrixZ HD α B C` has the same support as `HD`. -/
theorem sameSupport_csaMatrixZ [Zero R] [DecidableEq R] [Field F]
    (HD : Matrix ρZ ι R) (α : Fˣ) (B : ρZ → ZMod n) (C : ι → ZMod n) :
    SameSupport HD (csaMatrixZ HD α B C) := by
  rw [csaMatrixZ_def]; exact sameSupport_mulExtMatrix HD α (fun i' j ↦ B i' - C j)

/-- On every shared column `j ∈ overlapSet HC HD i i'`, the CSA entry product
`γ_{i,j} * δ_{i',j}` equals `α ^ (A i + B i')`, independently of `j`. -/
theorem csaMatrix_mul_eq_of_mem_overlapSet [Fintype ι] [Zero R] [Zero S]
    [DecidableEq R] [DecidableEq S] [Field F] [NeZero n]
    {HC : Matrix ρX ι R} {HD : Matrix ρZ ι S} {α : Fˣ} (hα : α ^ n = 1)
    (A : ρX → ZMod n) (B : ρZ → ZMod n) (C : ι → ZMod n)
    {i : ρX} {i' : ρZ} {j : ι} (hj : j ∈ overlapSet HC HD i i') :
    csaMatrixX HC α A C i j * csaMatrixZ HD α B C i' j =
      ((unitPow α (A i + B i') : Fˣ) : F) := by
  obtain ⟨hc, hd⟩ := (mem_overlapSet_iff HC HD i i' j).mp hj
  rw [csaMatrixX_apply_of_ne_zero α A C hc, csaMatrixZ_apply_of_ne_zero α B C hd,
    ← Units.val_mul, ← unitPow_add hα]
  congr 2; ring

/-- The `(i, i')`-entry of `HΓ * HΔᵀ` under the CSA equals `|S_{i,i'}| * α ^ (A i + B i')`. -/
theorem csaMatrix_mul_transpose_apply [Fintype ι] [Zero R] [Zero S]
    [DecidableEq R] [DecidableEq S] [Field F] [NeZero n]
    {HC : Matrix ρX ι R} {HD : Matrix ρZ ι S} {α : Fˣ} (hα : α ^ n = 1)
    (A : ρX → ZMod n) (B : ρZ → ZMod n) (C : ι → ZMod n) (i : ρX) (i' : ρZ) :
    (csaMatrixX HC α A C * (csaMatrixZ HD α B C)ᵀ) i i' =
      ((overlapSet HC HD i i').card : F) * ((unitPow α (A i + B i') : Fˣ) : F) := by
  rw [mul_transpose_apply_eq_sum_overlapSet
    (sameSupport_csaMatrixX HC α A C) (sameSupport_csaMatrixZ HD α B C) i i']
  rw [Finset.sum_congr rfl (fun j hj ↦ csaMatrix_mul_eq_of_mem_overlapSet hα A B C hj),
    Finset.sum_const, nsmul_eq_mul]

/-- Over characteristic `2`, the CSA yields a CSS-orthogonal pair for any even-overlap pair. -/
theorem isCSSPair_csaMatrix_of_even_overlap [Fintype ι] [Zero R] [Zero S]
    [DecidableEq R] [DecidableEq S] [Field F] [CharP F 2] [NeZero n]
    {HC : Matrix ρX ι R} {HD : Matrix ρZ ι S} {α : Fˣ} (hα : α ^ n = 1)
    (A : ρX → ZMod n) (B : ρZ → ZMod n) (C : ι → ZMod n)
    (heven : ∀ i i', Even (overlapSet HC HD i i').card) :
    TauCeti.IsCSSPair (csaMatrixX HC α A C) (csaMatrixZ HD α B C) := by
  rw [isCSSPair_iff_sum_overlapSet_eq_zero
    (sameSupport_csaMatrixX HC α A C) (sameSupport_csaMatrixZ HD α B C)]
  intro i i'
  rw [← mul_transpose_apply_eq_sum_overlapSet
    (sameSupport_csaMatrixX HC α A C) (sameSupport_csaMatrixZ HD α B C) i i',
    csaMatrix_mul_transpose_apply hα A B C i i']
  obtain ⟨k, hk⟩ := heven i i'
  have hcast : ((overlapSet HC HD i i').card : F) = 0 := by
    rw [hk, Nat.cast_add]; exact (char_two_add_eq_zero_iff_eq (k : F) (k : F)).mpr rfl
  rw [hcast, zero_mul]

/-- Over characteristic `2`, the CSA gives a support-preserving extension for even overlaps. -/
theorem isSupportPreservingExtension_csaMatrix_of_even_overlap [Fintype ι] [Zero R]
    [DecidableEq R] [Field F] [CharP F 2] [NeZero n] {HC : Matrix ρX ι R} {HD : Matrix ρZ ι R}
    {α : Fˣ} (hα : α ^ n = 1) (A : ρX → ZMod n) (B : ρZ → ZMod n) (C : ι → ZMod n)
    (heven : ∀ i i', Even (overlapSet HC HD i i').card) :
    IsSupportPreservingExtension HC HD (csaMatrixX HC α A C) (csaMatrixZ HD α B C) := by
  rw [isSupportPreservingExtension_def]
  exact ⟨sameSupport_csaMatrixX HC α A C, sameSupport_csaMatrixZ HD α B C,
    isCSSPair_csaMatrix_of_even_overlap hα A B C heven⟩

/-- Any binary CSS pair `(HC, HD)` yields CSS-orthogonal CSA extensions over characteristic `2`. -/
theorem isCSSPair_csaMatrix_of_isCSSPair [Fintype ι] [Field F] [CharP F 2] [NeZero n]
    {HC : Matrix ρX ι (ZMod 2)} {HD : Matrix ρZ ι (ZMod 2)} {α : Fˣ} (hα : α ^ n = 1)
    (A : ρX → ZMod n) (B : ρZ → ZMod n) (C : ι → ZMod n) (hCSS : TauCeti.IsCSSPair HC HD) :
    TauCeti.IsCSSPair (csaMatrixX HC α A C) (csaMatrixZ HD α B C) :=
  isCSSPair_csaMatrix_of_even_overlap hα A B C ((isCSSPair_zmodTwo_iff_even_overlap HC HD).mp hCSS)

/-- Any binary CSS pair `(HC, HD)` admits a support-preserving CSA extension over characteristic
`2`. -/
theorem isSupportPreservingExtension_csaMatrix_of_isCSSPair [Fintype ι] [Field F] [CharP F 2]
    [NeZero n] {HC : Matrix ρX ι (ZMod 2)} {HD : Matrix ρZ ι (ZMod 2)} {α : Fˣ}
    (hα : α ^ n = 1) (A : ρX → ZMod n) (B : ρZ → ZMod n) (C : ι → ZMod n)
    (hCSS : TauCeti.IsCSSPair HC HD) :
    IsSupportPreservingExtension HC HD (csaMatrixX HC α A C) (csaMatrixZ HD α B C) :=
  isSupportPreservingExtension_csaMatrix_of_even_overlap hα A B C
    ((isCSSPair_zmodTwo_iff_even_overlap HC HD).mp hCSS)

/-- Package the CSA extension of a binary `TauCeti.CSSCode` as a `TauCeti.CSSCode` over `F`. -/
def csaCSSCode [Fintype ι] [Fintype ρX] [Fintype ρZ] [Field F] [CharP F 2] [NeZero n]
    (binCode : TauCeti.CSSCode (ZMod 2) ι ρX ρZ) (α : Fˣ) (hα : α ^ n = 1)
    (A : ρX → ZMod n) (B : ρZ → ZMod n) (C : ι → ZMod n) : TauCeti.CSSCode F ι ρX ρZ :=
  toCSSCodeOfExt (isSupportPreservingExtension_csaMatrix_of_isCSSPair hα A B C binCode.isCSSPair)

/-- Unfolding characterization of `csaCSSCode`. -/
theorem csaCSSCode_def [Fintype ι] [Fintype ρX] [Fintype ρZ] [Field F] [CharP F 2] [NeZero n]
    (binCode : TauCeti.CSSCode (ZMod 2) ι ρX ρZ) (α : Fˣ) (hα : α ^ n = 1)
    (A : ρX → ZMod n) (B : ρZ → ZMod n) (C : ι → ZMod n) :
    csaCSSCode binCode α hα A B C = toCSSCodeOfExt
      (isSupportPreservingExtension_csaMatrix_of_isCSSPair hα A B C binCode.isCSSPair) := by
  unfold csaCSSCode; rfl

/-- The `X` parity-check matrix of `csaCSSCode` is `csaMatrixX binCode.checkX α A C`. -/
@[simp]
theorem csaCSSCode_checkX [Fintype ι] [Fintype ρX] [Fintype ρZ] [Field F] [CharP F 2]
    [NeZero n] (binCode : TauCeti.CSSCode (ZMod 2) ι ρX ρZ) (α : Fˣ) (hα : α ^ n = 1)
    (A : ρX → ZMod n) (B : ρZ → ZMod n) (C : ι → ZMod n) :
    (csaCSSCode binCode α hα A B C).checkX = csaMatrixX binCode.checkX α A C := by
  unfold csaCSSCode; simp

/-- The `Z` parity-check matrix of `csaCSSCode` is `csaMatrixZ binCode.checkZ α B C`. -/
@[simp]
theorem csaCSSCode_checkZ [Fintype ι] [Fintype ρX] [Fintype ρZ] [Field F] [CharP F 2]
    [NeZero n] (binCode : TauCeti.CSSCode (ZMod 2) ι ρX ρZ) (α : Fˣ) (hα : α ^ n = 1)
    (A : ρX → ZMod n) (B : ρZ → ZMod n) (C : ι → ZMod n) :
    (csaCSSCode binCode α hα A B C).checkZ = csaMatrixZ binCode.checkZ α B C := by
  unfold csaCSSCode; simp

/-- Duality on `csaCSSCode` swaps `A` and `B` and negates `C`. -/
@[simp]
theorem csaCSSCode_dual [Fintype ι] [Fintype ρX] [Fintype ρZ] [Field F] [CharP F 2]
    [NeZero n] (binCode : TauCeti.CSSCode (ZMod 2) ι ρX ρZ) (α : Fˣ) (hα : α ^ n = 1)
    (A : ρX → ZMod n) (B : ρZ → ZMod n) (C : ι → ZMod n) :
    (csaCSSCode binCode α hα A B C).dual = csaCSSCode binCode.dual α hα B A (-C) := by
  ext i j <;> simp [sub_eq_add_neg]

/-- For `m ≠ 0`, the multiplicative group order `2 ^ m - 1` of `GaloisField 2 m` is nonzero. -/
theorem two_pow_sub_one_ne_zero (m : ℕ) [NeZero m] : 2 ^ m - 1 ≠ 0 := by
  have hm : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr (NeZero.ne m)
  have hpow : 2 ≤ 2 ^ m := (pow_one 2).symm.trans_le (Nat.pow_le_pow_right (by norm_num) hm)
  omega

/-- Over `GaloisField 2 m` (`m ≠ 0`), any primitive `(2 ^ m - 1)`-th root of unity yields a
support-preserving CSA extension of any binary CSS pair `(HC, HD)`. -/
theorem isSupportPreservingExtension_csaMatrix_galoisField [Fintype ι]
    (m : ℕ) [NeZero m] {HC : Matrix ρX ι (ZMod 2)} {HD : Matrix ρZ ι (ZMod 2)}
    {α : (GaloisField 2 m)ˣ} (hα : IsPrimitiveRoot α (2 ^ m - 1))
    (A : ρX → ZMod (2 ^ m - 1)) (B : ρZ → ZMod (2 ^ m - 1)) (C : ι → ZMod (2 ^ m - 1))
    (hCSS : TauCeti.IsCSSPair HC HD) :
    IsSupportPreservingExtension HC HD (csaMatrixX HC α A C) (csaMatrixZ HD α B C) := by
  have : NeZero (2 ^ m - 1) := ⟨two_pow_sub_one_ne_zero m⟩
  exact isSupportPreservingExtension_csaMatrix_of_isCSSPair hα.pow_eq_one A B C hCSS

/-- Every binary CSS pair `(HC, HD)` admits a support-preserving CSA extension over
`GaloisField 2 m` for any `m ≠ 0` and arbitrary exponent vectors `A, B, C`. -/
theorem exists_isSupportPreservingExtension_csa_galoisField [Fintype ι]
    (m : ℕ) [NeZero m] {HC : Matrix ρX ι (ZMod 2)} {HD : Matrix ρZ ι (ZMod 2)}
    (A : ρX → ZMod (2 ^ m - 1)) (B : ρZ → ZMod (2 ^ m - 1)) (C : ι → ZMod (2 ^ m - 1))
    (hCSS : TauCeti.IsCSSPair HC HD) :
    ∃ α : (GaloisField 2 m)ˣ, IsPrimitiveRoot α (2 ^ m - 1) ∧
      IsSupportPreservingExtension HC HD (csaMatrixX HC α A C) (csaMatrixZ HD α B C) := by
  obtain ⟨α, hα⟩ := exists_primitiveRoot_galoisField_two_pow m
  exact ⟨α, hα, isSupportPreservingExtension_csaMatrix_galoisField m hα A B C hCSS⟩

end CanonicalSeparableAssignment

/-! ### 2. Binary-to-Field Embedding and CSA Codeword Lifts -/

section BinaryEmbeddingAndLifts

/-- Canonical ring embedding `ZMod 2 →+* F` into any ring `F` of characteristic `2`. -/
def binaryToField (F : Type*) [Ring F] [CharP F 2] : ZMod 2 →+* F := ZMod.castHom dvd_rfl F

/-- Unfolding characterization of `binaryToField`. -/
theorem binaryToField_def (F : Type*) [Ring F] [CharP F 2] :
    binaryToField F = ZMod.castHom dvd_rfl F := by unfold binaryToField; rfl

/-- `binaryToField F` sends `0` to `0`. -/
@[simp]
theorem binaryToField_zero (F : Type*) [Ring F] [CharP F 2] : binaryToField F 0 = 0 := map_zero _

/-- `binaryToField F` sends `1` to `1`. -/
@[simp]
theorem binaryToField_one (F : Type*) [Ring F] [CharP F 2] : binaryToField F 1 = 1 := map_one _

/-- In a nontrivial ring of characteristic `2`, `binaryToField F b = 0` iff `b = 0`. -/
theorem binaryToField_eq_zero_iff (F : Type*) [Ring F] [CharP F 2] [Nontrivial F]
    (b : ZMod 2) : binaryToField F b = 0 ↔ b = 0 := by
  rcases (by decide : ∀ x : ZMod 2, x = 0 ∨ x = 1) b with rfl | rfl <;> simp

/-- `binaryToField F` is injective whenever `F` is nontrivial. -/
theorem binaryToField_injective (F : Type*) [Ring F] [CharP F 2] [Nontrivial F] :
    Function.Injective (binaryToField F) := (binaryToField F).injective

/-- Entrywise characterization of `csaMatrixX HC α A C` for a binary matrix `HC`. -/
theorem csaMatrixX_zmodTwo_apply [Field F] [CharP F 2] [NeZero n]
    (HC : Matrix ρX ι (ZMod 2)) {α : Fˣ} (hα : α ^ n = 1)
    (A : ρX → ZMod n) (C : ι → ZMod n) (i : ρX) (j : ι) :
    csaMatrixX HC α A C i j =
      ((unitPow α (A i) : Fˣ) : F) * binaryToField F (HC i j) *
        ((unitPow α (C j) : Fˣ) : F) := by
  rcases (by decide : ∀ b : ZMod 2, b = 0 ∨ b = 1) (HC i j) with h0 | h1
  · simp [h0]
  · simp [h1, unitPow_add hα]

/-- Entrywise characterization of `csaMatrixZ HD α B C` for a binary matrix `HD`. -/
theorem csaMatrixZ_zmodTwo_apply [Field F] [CharP F 2] [NeZero n]
    (HD : Matrix ρZ ι (ZMod 2)) {α : Fˣ} (hα : α ^ n = 1)
    (B : ρZ → ZMod n) (C : ι → ZMod n) (i' : ρZ) (j : ι) :
    csaMatrixZ HD α B C i' j =
      ((unitPow α (B i') : Fˣ) : F) * binaryToField F (HD i' j) *
        ((unitPow α (-C j) : Fˣ) : F) := by
  rw [csaMatrixZ_eq_csaMatrixX]; exact csaMatrixX_zmodTwo_apply HD hα B (-C) i' j

/-- CSA codeword lift `ξ_j = α ^ (-C j) * x_j` preserving `ker HC` and excluding `rowspace HD`. -/
def csaLiftX [Field F] [CharP F 2] (α : Fˣ) (C : ι → ZMod n) (x : ι → ZMod 2) : ι → F :=
  fun j ↦ ((unitPow α (-C j) : Fˣ) : F) * binaryToField F (x j)

/-- Dual CSA codeword lift `η_j = α ^ (C j) * z_j` preserving `ker HD` and excluding `rowspace HC`.
-/
def csaLiftZ [Field F] [CharP F 2] (α : Fˣ) (C : ι → ZMod n) (z : ι → ZMod 2) : ι → F :=
  fun j ↦ ((unitPow α (C j) : Fˣ) : F) * binaryToField F (z j)

/-- Unfolding characterization of `csaLiftX`. -/
theorem csaLiftX_def [Field F] [CharP F 2] (α : Fˣ) (C : ι → ZMod n) (x : ι → ZMod 2) :
    csaLiftX α C x = fun j ↦ ((unitPow α (-C j) : Fˣ) : F) * binaryToField F (x j) := by
  unfold csaLiftX; rfl

/-- Unfolding characterization of `csaLiftZ`. -/
theorem csaLiftZ_def [Field F] [CharP F 2] (α : Fˣ) (C : ι → ZMod n) (z : ι → ZMod 2) :
    csaLiftZ α C z = fun j ↦ ((unitPow α (C j) : Fˣ) : F) * binaryToField F (z j) := by
  unfold csaLiftZ; rfl

/-- Coordinatewise evaluation of `csaLiftX`. -/
@[simp, grind =]
theorem csaLiftX_apply [Field F] [CharP F 2] (α : Fˣ) (C : ι → ZMod n) (x : ι → ZMod 2)
    (j : ι) : csaLiftX α C x j = ((unitPow α (-C j) : Fˣ) : F) * binaryToField F (x j) := by
  unfold csaLiftX; rfl

/-- Coordinatewise evaluation of `csaLiftZ`. -/
@[simp, grind =]
theorem csaLiftZ_apply [Field F] [CharP F 2] (α : Fˣ) (C : ι → ZMod n) (z : ι → ZMod 2)
    (j : ι) : csaLiftZ α C z j = ((unitPow α (C j) : Fˣ) : F) * binaryToField F (z j) := by
  unfold csaLiftZ; rfl

/-- `csaLiftZ` reduces to `csaLiftX` upon negating `C`. -/
theorem csaLiftZ_eq_csaLiftX [Field F] [CharP F 2] (α : Fˣ) (C : ι → ZMod n)
    (z : ι → ZMod 2) : csaLiftZ α C z = csaLiftX α (-C) z := by ext j; simp

/-- `csaLiftX α C x` has the exact same support as `x`. -/
theorem csaLiftX_eq_zero_iff [Field F] [CharP F 2] (α : Fˣ) (C : ι → ZMod n)
    (x : ι → ZMod 2) (j : ι) : csaLiftX α C x j = 0 ↔ x j = 0 := by simp [Units.ne_zero]

/-- `csaLiftZ α C z` has the exact same support as `z`. -/
theorem csaLiftZ_eq_zero_iff [Field F] [CharP F 2] (α : Fˣ) (C : ι → ZMod n)
    (z : ι → ZMod 2) (j : ι) : csaLiftZ α C z j = 0 ↔ z j = 0 := by simp [Units.ne_zero]

/-- `csaLiftX α C x` preserves the Hamming weight of `x`. -/
@[simp]
theorem hammingNorm_csaLiftX [Fintype ι] [Field F] [CharP F 2] [DecidableEq F]
    (α : Fˣ) (C : ι → ZMod n) (x : ι → ZMod 2) :
    hammingNorm (csaLiftX α C x) = hammingNorm x := by
  refine hammingNorm_comp (fun j b ↦ ((unitPow α (-C j) : Fˣ) : F) * binaryToField F b) ?_ ?_
  · exact fun j _ _ h ↦ binaryToField_injective F (mul_left_cancel₀ (Units.ne_zero _) h)
  · intro j; simp

/-- `csaLiftZ α C z` preserves the Hamming weight of `z`. -/
@[simp]
theorem hammingNorm_csaLiftZ [Fintype ι] [Field F] [CharP F 2] [DecidableEq F]
    (α : Fˣ) (C : ι → ZMod n) (z : ι → ZMod 2) :
    hammingNorm (csaLiftZ α C z) = hammingNorm z := by
  rw [csaLiftZ_eq_csaLiftX, hammingNorm_csaLiftX]

/-- Syndrome factorization under `csaLiftX`:
`((csaMatrixX HC α A C) *ᵥ csaLiftX α C x) i = α ^ (A i) * binaryToField F ((HC *ᵥ x) i)`. -/
theorem csaMatrixX_mulVec_csaLiftX [Fintype ι] [Field F] [CharP F 2] [NeZero n]
    (HC : Matrix ρX ι (ZMod 2)) {α : Fˣ} (hα : α ^ n = 1)
    (A : ρX → ZMod n) (C : ι → ZMod n) (x : ι → ZMod 2) (i : ρX) :
    (csaMatrixX HC α A C *ᵥ csaLiftX α C x) i =
      ((unitPow α (A i) : Fˣ) : F) * binaryToField F ((HC *ᵥ x) i) := by
  simp only [Matrix.mulVec, dotProduct, csaMatrixX_zmodTwo_apply HC hα A C, csaLiftX_apply]
  have hinv : ∀ j : ι, ((unitPow α (C j) : Fˣ) : F) * ((unitPow α (-C j) : Fˣ) : F) = 1 :=
    fun j ↦ by rw [← Units.val_mul, ← unitPow_add hα, add_neg_cancel, unitPow_zero, Units.val_one]
  have hsum : (∑ j : ι, ((unitPow α (A i) : Fˣ) : F) * binaryToField F (HC i j) *
      ((unitPow α (C j) : Fˣ) : F) *
      (((unitPow α (-C j) : Fˣ) : F) * binaryToField F (x j))) =
      ∑ j : ι, ((unitPow α (A i) : Fˣ) : F) * binaryToField F (HC i j * x j) := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_mul]
    calc _ = ((unitPow α (A i) : Fˣ) : F) * (binaryToField F (HC i j) * binaryToField F (x j)) *
          (((unitPow α (C j) : Fˣ) : F) * ((unitPow α (-C j) : Fˣ) : F)) := by ring
      _ = _ := by rw [hinv j, mul_one]
  rw [hsum, ← Finset.mul_sum, ← map_sum]

/-- Dual syndrome factorization under `csaLiftZ`:
`((csaMatrixZ HD α B C) *ᵥ csaLiftZ α C z) i' = α ^ (B i') * binaryToField F ((HD *ᵥ z) i')`. -/
theorem csaMatrixZ_mulVec_csaLiftZ [Fintype ι] [Field F] [CharP F 2] [NeZero n]
    (HD : Matrix ρZ ι (ZMod 2)) {α : Fˣ} (hα : α ^ n = 1)
    (B : ρZ → ZMod n) (C : ι → ZMod n) (z : ι → ZMod 2) (i' : ρZ) :
    (csaMatrixZ HD α B C *ᵥ csaLiftZ α C z) i' =
      ((unitPow α (B i') : Fˣ) : F) * binaryToField F ((HD *ᵥ z) i') := by
  rw [csaMatrixZ_eq_csaMatrixX, csaLiftZ_eq_csaLiftX]
  exact csaMatrixX_mulVec_csaLiftX HD hα B (-C) z i'

/-- `csaLiftX α C x` lies in `(csaMatrixX HC α A C).checkedBy` iff `x ∈ HC.checkedBy`. -/
theorem csaLiftX_mem_checkedBy_iff [Fintype ι] [Field F] [CharP F 2] [NeZero n]
    (HC : Matrix ρX ι (ZMod 2)) {α : Fˣ} (hα : α ^ n = 1)
    (A : ρX → ZMod n) (C : ι → ZMod n) (x : ι → ZMod 2) :
    csaLiftX α C x ∈ (csaMatrixX HC α A C).checkedBy ↔ x ∈ HC.checkedBy := by
  rw [Matrix.mem_checkedBy_iff, Matrix.mem_checkedBy_iff]
  constructor
  · intro h; ext i
    have hi := congrFun h i
    rw [csaMatrixX_mulVec_csaLiftX HC hα A C x i, Pi.zero_apply,
      mul_eq_zero, binaryToField_eq_zero_iff] at hi
    exact hi.resolve_left (Units.ne_zero _)
  · intro h; ext i
    rw [Pi.zero_apply, csaMatrixX_mulVec_csaLiftX HC hα A C x i, congrFun h i,
      Pi.zero_apply, binaryToField_zero, mul_zero]

/-- Every binary codeword `x ∈ HC.checkedBy` lifts to `csaLiftX α C x ∈ HΓ.checkedBy`. -/
theorem csaLiftX_mem_checkedBy [Fintype ι] [Field F] [CharP F 2] [NeZero n]
    (HC : Matrix ρX ι (ZMod 2)) {α : Fˣ} (hα : α ^ n = 1)
    (A : ρX → ZMod n) (C : ι → ZMod n) {x : ι → ZMod 2} (hx : x ∈ HC.checkedBy) :
    csaLiftX α C x ∈ (csaMatrixX HC α A C).checkedBy :=
  (csaLiftX_mem_checkedBy_iff HC hα A C x).mpr hx

/-- `csaLiftZ α C z` lies in `(csaMatrixZ HD α B C).checkedBy` iff `z ∈ HD.checkedBy`. -/
theorem csaLiftZ_mem_checkedBy_iff [Fintype ι] [Field F] [CharP F 2] [NeZero n]
    (HD : Matrix ρZ ι (ZMod 2)) {α : Fˣ} (hα : α ^ n = 1)
    (B : ρZ → ZMod n) (C : ι → ZMod n) (z : ι → ZMod 2) :
    csaLiftZ α C z ∈ (csaMatrixZ HD α B C).checkedBy ↔ z ∈ HD.checkedBy := by
  rw [csaMatrixZ_eq_csaMatrixX, csaLiftZ_eq_csaLiftX]
  exact csaLiftX_mem_checkedBy_iff HD hα B (-C) z

/-- Every binary codeword `z ∈ HD.checkedBy` lifts to `csaLiftZ α C z ∈ HΔ.checkedBy`. -/
theorem csaLiftZ_mem_checkedBy [Fintype ι] [Field F] [CharP F 2] [NeZero n]
    (HD : Matrix ρZ ι (ZMod 2)) {α : Fˣ} (hα : α ^ n = 1)
    (B : ρZ → ZMod n) (C : ι → ZMod n) {z : ι → ZMod 2} (hz : z ∈ HD.checkedBy) :
    csaLiftZ α C z ∈ (csaMatrixZ HD α B C).checkedBy :=
  (csaLiftZ_mem_checkedBy_iff HD hα B C z).mpr hz

end BinaryEmbeddingAndLifts

/-! ### 3. Subfield Descent, Row-Space Exclusion, and Distance Upper Bounds -/

section RowSpaceDescentAndDistanceBounds

private theorem exists_binaryToField_retraction (F : Type*) [Field F] [CharP F 2] :
    ∃ π : F →+ ZMod 2,
      (∀ (b : ZMod 2) (x : F), π (binaryToField F b * x) = b * π x) ∧
      (∀ b : ZMod 2, π (binaryToField F b) = b) := by
  let instAlg : Algebra (ZMod 2) F := (binaryToField F).toAlgebra
  let i : ZMod 2 →ₗ[ZMod 2] F := Algebra.linearMap (ZMod 2) F
  have hi : Function.Injective i := binaryToField_injective F
  obtain ⟨q, hq⟩ := Submodule.exists_isCompl (LinearMap.range i)
  let π : F →ₗ[ZMod 2] ZMod 2 := LinearMap.linearProjOfIsCompl q i hi hq
  exact ⟨π.toAddMonoidHom, fun b x ↦ π.map_smul b x,
    fun b ↦ LinearMap.linearProjOfIsCompl_apply_left q i hi hq b⟩

/-- Subfield descent for row spaces: if the `F`-image of a binary vector `v` lies in the `F`-row
space of `H.map (binaryToField F)`, then `v` already lies in the binary row space `H.generatedBy`.
-/
theorem mem_generatedBy_of_map_mem_generatedBy [Fintype ρX] [Field F] [CharP F 2]
    (H : Matrix ρX ι (ZMod 2)) {v : ι → ZMod 2}
    (hv : (fun j ↦ binaryToField F (v j)) ∈ (H.map (binaryToField F)).generatedBy) :
    v ∈ H.generatedBy := by
  rw [Matrix.mem_generatedBy_iff] at hv ⊢
  obtain ⟨a, ha⟩ := hv
  obtain ⟨π, hsmul, hret⟩ := exists_binaryToField_retraction F
  refine ⟨fun i ↦ π (a i), ?_⟩
  ext j
  calc ((fun i ↦ π (a i)) ᵥ* H) j
      = ∑ i : ρX, π (binaryToField F (H i j) * a i) :=
          Finset.sum_congr rfl fun i _ ↦ by rw [mul_comm, hsmul]
    _ = π ((a ᵥ* H.map (binaryToField F)) j) := by
          rw [← map_sum]; congr 1; simp [Matrix.vecMul, dotProduct, mul_comm]
    _ = v j := by rw [congrFun ha j]; exact hret (v j)

/-- A binary vector `v` lies in `H.generatedBy` iff its `F`-image lies in
`(H.map (binaryToField F)).generatedBy`. -/
theorem mem_generatedBy_map_iff [Fintype ρX] [Field F] [CharP F 2]
    (H : Matrix ρX ι (ZMod 2)) (v : ι → ZMod 2) :
    (fun j ↦ binaryToField F (v j)) ∈ (H.map (binaryToField F)).generatedBy ↔
      v ∈ H.generatedBy := by
  refine ⟨mem_generatedBy_of_map_mem_generatedBy H, fun hv ↦ ?_⟩
  obtain ⟨a, ha⟩ := Matrix.mem_generatedBy_iff.mp hv
  refine Matrix.mem_generatedBy_iff.mpr ⟨fun i ↦ binaryToField F (a i), ?_⟩
  ext j
  calc ((fun i ↦ binaryToField F (a i)) ᵥ* H.map (binaryToField F)) j
      = binaryToField F ((a ᵥ* H) j) := by simp [Matrix.vecMul, dotProduct, map_sum, map_mul]
    _ = binaryToField F (v j) := by rw [congrFun ha j]

private theorem vecMul_csaMatrixZ [Fintype ρZ] [Field F] [CharP F 2] [NeZero n]
    (HD : Matrix ρZ ι (ZMod 2)) {α : Fˣ} (hα : α ^ n = 1)
    (B : ρZ → ZMod n) (C : ι → ZMod n) (a : ρZ → F) (j : ι) :
    (a ᵥ* csaMatrixZ HD α B C) j = ((unitPow α (-C j) : Fˣ) : F) *
      ((fun i' ↦ a i' * ((unitPow α (B i') : Fˣ) : F)) ᵥ* HD.map (binaryToField F)) j := by
  simp only [Matrix.vecMul, dotProduct, Matrix.map_apply,
    csaMatrixZ_zmodTwo_apply HD hα B C, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i' _ ↦ by ring

/-- `csaLiftX α C x` lies in `(csaMatrixZ HD α B C).generatedBy` iff `x ∈ HD.generatedBy`. -/
theorem csaLiftX_mem_generatedBy_iff [Fintype ρZ] [Field F] [CharP F 2] [NeZero n]
    (HD : Matrix ρZ ι (ZMod 2)) {α : Fˣ} (hα : α ^ n = 1)
    (B : ρZ → ZMod n) (C : ι → ZMod n) (x : ι → ZMod 2) :
    csaLiftX α C x ∈ (csaMatrixZ HD α B C).generatedBy ↔ x ∈ HD.generatedBy := by
  rw [← mem_generatedBy_map_iff (F := F) HD x, Matrix.mem_generatedBy_iff,
    Matrix.mem_generatedBy_iff]
  constructor
  · rintro ⟨a, ha⟩
    refine ⟨fun i' ↦ a i' * ((unitPow α (B i') : Fˣ) : F), funext fun j ↦ ?_⟩
    have hmul := vecMul_csaMatrixZ HD hα B C a j
    rw [congrFun ha j, csaLiftX_apply] at hmul
    exact (mul_left_cancel₀ (Units.ne_zero _) hmul).symm
  · rintro ⟨a, ha⟩
    refine ⟨fun i' ↦ a i' * ((unitPow α (-B i') : Fˣ) : F), funext fun j ↦ ?_⟩
    have hinv : ∀ i' : ρZ, a i' * ((unitPow α (-B i') : Fˣ) : F) *
        ((unitPow α (B i') : Fˣ) : F) = a i' := fun i' ↦ by
      rw [mul_assoc, ← Units.val_mul, ← unitPow_add hα, neg_add_cancel, unitPow_zero,
        Units.val_one, mul_one]
    rw [vecMul_csaMatrixZ HD hα B C _ j]
    simp_rw [hinv]
    rw [congrFun ha j, csaLiftX_apply]

/-- Non-stabilizer binary vectors remain outside `(csaMatrixZ HD α B C).generatedBy`. -/
theorem csaLiftX_not_mem_generatedBy [Fintype ρZ] [Field F] [CharP F 2] [NeZero n]
    (HD : Matrix ρZ ι (ZMod 2)) {α : Fˣ} (hα : α ^ n = 1)
    (B : ρZ → ZMod n) (C : ι → ZMod n) {x : ι → ZMod 2} (hx : x ∉ HD.generatedBy) :
    csaLiftX α C x ∉ (csaMatrixZ HD α B C).generatedBy := by
  rwa [csaLiftX_mem_generatedBy_iff HD hα B C x]

/-- `csaLiftZ α C z` lies in `(csaMatrixX HC α A C).generatedBy` iff `z ∈ HC.generatedBy`. -/
theorem csaLiftZ_mem_generatedBy_iff [Fintype ρX] [Field F] [CharP F 2] [NeZero n]
    (HC : Matrix ρX ι (ZMod 2)) {α : Fˣ} (hα : α ^ n = 1)
    (A : ρX → ZMod n) (C : ι → ZMod n) (z : ι → ZMod 2) :
    csaLiftZ α C z ∈ (csaMatrixX HC α A C).generatedBy ↔ z ∈ HC.generatedBy := by
  rw [csaMatrixX_eq_csaMatrixZ, csaLiftZ_eq_csaLiftX]
  exact csaLiftX_mem_generatedBy_iff HC hα A (-C) z

/-- Non-stabilizer binary vectors remain outside `(csaMatrixX HC α A C).generatedBy`. -/
theorem csaLiftZ_not_mem_generatedBy [Fintype ρX] [Field F] [CharP F 2] [NeZero n]
    (HC : Matrix ρX ι (ZMod 2)) {α : Fˣ} (hα : α ^ n = 1)
    (A : ρX → ZMod n) (C : ι → ZMod n) {z : ι → ZMod 2} (hz : z ∉ HC.generatedBy) :
    csaLiftZ α C z ∉ (csaMatrixX HC α A C).generatedBy := by
  rwa [csaLiftZ_mem_generatedBy_iff HC hα A C z]

/-- Every binary logical operator `x ∈ HC.checkedBy \ HD.generatedBy` lifts via `csaLiftX` to a
same-support, same-weight logical operator in `(csaMatrixX HC α A C).checkedBy \
(csaMatrixZ HD α B C).generatedBy`. -/
theorem csaLiftX_logical [Fintype ι] [Fintype ρZ] [Field F] [CharP F 2] [DecidableEq F]
    [NeZero n] (HC : Matrix ρX ι (ZMod 2)) (HD : Matrix ρZ ι (ZMod 2))
    {α : Fˣ} (hα : α ^ n = 1) (A : ρX → ZMod n) (B : ρZ → ZMod n) (C : ι → ZMod n)
    {x : ι → ZMod 2} (hxC : x ∈ HC.checkedBy) (hxD : x ∉ HD.generatedBy) :
    (∀ j, csaLiftX α C x j = 0 ↔ x j = 0) ∧ hammingNorm (csaLiftX α C x) = hammingNorm x ∧
      csaLiftX α C x ∈ (csaMatrixX HC α A C).checkedBy ∧
      csaLiftX α C x ∉ (csaMatrixZ HD α B C).generatedBy :=
  ⟨csaLiftX_eq_zero_iff α C x, hammingNorm_csaLiftX α C x,
    csaLiftX_mem_checkedBy HC hα A C hxC, csaLiftX_not_mem_generatedBy HD hα B C hxD⟩

/-- Dual logical operator preservation under `csaLiftZ` for `z ∈ HD.checkedBy \ HC.generatedBy`.
-/
theorem csaLiftZ_logical [Fintype ι] [Fintype ρX] [Field F] [CharP F 2] [DecidableEq F]
    [NeZero n] (HC : Matrix ρX ι (ZMod 2)) (HD : Matrix ρZ ι (ZMod 2))
    {α : Fˣ} (hα : α ^ n = 1) (A : ρX → ZMod n) (B : ρZ → ZMod n) (C : ι → ZMod n)
    {z : ι → ZMod 2} (hzD : z ∈ HD.checkedBy) (hzC : z ∉ HC.generatedBy) :
    (∀ j, csaLiftZ α C z j = 0 ↔ z j = 0) ∧ hammingNorm (csaLiftZ α C z) = hammingNorm z ∧
      csaLiftZ α C z ∈ (csaMatrixZ HD α B C).checkedBy ∧
      csaLiftZ α C z ∉ (csaMatrixX HC α A C).generatedBy :=
  ⟨csaLiftZ_eq_zero_iff α C z, hammingNorm_csaLiftZ α C z,
    csaLiftZ_mem_checkedBy HD hα B C hzD, csaLiftZ_not_mem_generatedBy HC hα A C hzC⟩

/-- Membership equivalence for `csaLiftX` in `(csaCSSCode binCode α hα A B C).codeZ`. -/
theorem csaLiftX_mem_codeZ_iff [Fintype ι] [Fintype ρX] [Fintype ρZ] [Field F] [CharP F 2]
    [NeZero n] (binCode : TauCeti.CSSCode (ZMod 2) ι ρX ρZ) (α : Fˣ) (hα : α ^ n = 1)
    (A : ρX → ZMod n) (B : ρZ → ZMod n) (C : ι → ZMod n) (z : ι → ZMod 2) :
    csaLiftX α C z ∈ (csaCSSCode binCode α hα A B C).codeZ ↔ z ∈ binCode.codeZ := by
  rw [TauCeti.CSSCode.codeZ_def, TauCeti.CSSCode.codeZ_def, csaCSSCode_checkX]
  exact csaLiftX_mem_checkedBy_iff binCode.checkX hα A C z

/-- Membership equivalence for `csaLiftX` in `(csaCSSCode binCode α hα A B C).stabZ`. -/
theorem csaLiftX_mem_stabZ_iff [Fintype ι] [Fintype ρX] [Fintype ρZ] [Field F] [CharP F 2]
    [NeZero n] (binCode : TauCeti.CSSCode (ZMod 2) ι ρX ρZ) (α : Fˣ) (hα : α ^ n = 1)
    (A : ρX → ZMod n) (B : ρZ → ZMod n) (C : ι → ZMod n) (z : ι → ZMod 2) :
    csaLiftX α C z ∈ (csaCSSCode binCode α hα A B C).stabZ ↔ z ∈ binCode.stabZ := by
  rw [TauCeti.CSSCode.stabZ_def, TauCeti.CSSCode.stabZ_def, csaCSSCode_checkZ]
  exact csaLiftX_mem_generatedBy_iff binCode.checkZ hα B C z

/-- Membership equivalence for `csaLiftZ` in `(csaCSSCode binCode α hα A B C).codeX`. -/
theorem csaLiftZ_mem_codeX_iff [Fintype ι] [Fintype ρX] [Fintype ρZ] [Field F] [CharP F 2]
    [NeZero n] (binCode : TauCeti.CSSCode (ZMod 2) ι ρX ρZ) (α : Fˣ) (hα : α ^ n = 1)
    (A : ρX → ZMod n) (B : ρZ → ZMod n) (C : ι → ZMod n) (x : ι → ZMod 2) :
    csaLiftZ α C x ∈ (csaCSSCode binCode α hα A B C).codeX ↔ x ∈ binCode.codeX := by
  rw [TauCeti.CSSCode.codeX_def, TauCeti.CSSCode.codeX_def, csaCSSCode_checkZ]
  exact csaLiftZ_mem_checkedBy_iff binCode.checkZ hα B C x

/-- Membership equivalence for `csaLiftZ` in `(csaCSSCode binCode α hα A B C).stabX`. -/
theorem csaLiftZ_mem_stabX_iff [Fintype ι] [Fintype ρX] [Fintype ρZ] [Field F] [CharP F 2]
    [NeZero n] (binCode : TauCeti.CSSCode (ZMod 2) ι ρX ρZ) (α : Fˣ) (hα : α ^ n = 1)
    (A : ρX → ZMod n) (B : ρZ → ZMod n) (C : ι → ZMod n) (x : ι → ZMod 2) :
    csaLiftZ α C x ∈ (csaCSSCode binCode α hα A B C).stabX ↔ x ∈ binCode.stabX := by
  rw [TauCeti.CSSCode.stabX_def, TauCeti.CSSCode.stabX_def, csaCSSCode_checkX]
  exact csaLiftZ_mem_generatedBy_iff binCode.checkX hα A C x

private theorem checkedBy_map_le_generatedBy_map_of_le [Fintype ι] [Fintype ρZ]
    [Field F] [CharP F 2] {HC : Matrix ρX ι (ZMod 2)} {HD : Matrix ρZ ι (ZMod 2)}
    (hle : HC.checkedBy ≤ HD.generatedBy) :
    (HC.map (binaryToField F)).checkedBy ≤ (HD.map (binaryToField F)).generatedBy := by
  classical
  let instAlg : Algebra (ZMod 2) F := (binaryToField F).toAlgebra
  intro v hv; rw [Matrix.mem_checkedBy_iff] at hv
  let V : Submodule (ZMod 2) F := Submodule.span (ZMod 2) (Set.range v)
  have : Module.Finite (ZMod 2) V := Module.Finite.span_of_finite (ZMod 2) (Set.finite_range v)
  let b := Module.finBasis (ZMod 2) V
  let y : Fin (Module.finrank (ZMod 2) V) → ι → ZMod 2 :=
    fun k j ↦ b.repr ⟨v j, Submodule.subset_span (Set.mem_range_self j)⟩ k
  have hv_decomp : ∀ j : ι, v j = ∑ k, binaryToField F (y k j) * ((b k : V) : F) := fun j ↦ by
    have hval := congrArg (fun x : V ↦ (x : F))
      (b.sum_repr ⟨v j, Submodule.subset_span (Set.mem_range_self j)⟩)
    rw [Submodule.coe_sum] at hval; simp only [SetLike.val_smul, Algebra.smul_def] at hval
    exact hval.symm
  have hy_mem : ∀ k, y k ∈ HC.checkedBy := fun k ↦ by
    rw [Matrix.mem_checkedBy_iff]; ext i; rw [Pi.zero_apply]
    have hsum : ∑ k', (HC *ᵥ y k') i • b k' = 0 := by
      apply Subtype.ext; rw [ZeroMemClass.coe_zero, Submodule.coe_sum]
      simp_rw [SetLike.val_smul, Algebra.smul_def]
      calc ∑ k', binaryToField F ((HC *ᵥ y k') i) * ((b k' : V) : F)
          = ∑ k', ∑ j : ι, binaryToField F (HC i j) *
              (binaryToField F (y k' j) * ((b k' : V) : F)) := Finset.sum_congr rfl fun k' _ ↦ by
              simp [Matrix.mulVec, dotProduct, map_sum, map_mul, Finset.sum_mul, mul_assoc]
        _ = ∑ j : ι, binaryToField F (HC i j) *
              ∑ k', binaryToField F (y k' j) * ((b k' : V) : F) := by
              rw [Finset.sum_comm]
              exact Finset.sum_congr rfl fun j _ ↦ (Finset.mul_sum _ _ _).symm
        _ = ((HC.map (binaryToField F)) *ᵥ v) i := by
              simp only [Matrix.mulVec, dotProduct, Matrix.map_apply]
              exact Finset.sum_congr rfl fun j _ ↦ by rw [hv_decomp j]
        _ = 0 := congrFun hv i
    exact Fintype.linearIndependent_iff.mp b.linearIndependent (fun k' ↦ (HC *ᵥ y k') i) hsum k
  choose a ha using fun k ↦ Matrix.mem_generatedBy_iff.mp (hle (hy_mem k))
  rw [Matrix.mem_generatedBy_iff]
  refine ⟨fun i' ↦ ∑ k, binaryToField F (a k i') * ((b k : V) : F), funext fun j ↦ ?_⟩
  simp only [Matrix.vecMul, dotProduct, Matrix.map_apply, Finset.sum_mul]; rw [Finset.sum_comm]
  calc ∑ k, ∑ i' : ρZ, binaryToField F (a k i') * ((b k : V) : F) * binaryToField F (HD i' j)
      = ∑ k, (∑ i' : ρZ, binaryToField F (a k i' * HD i' j)) * ((b k : V) : F) :=
          Finset.sum_congr rfl fun k _ ↦ by
            rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun i' _ ↦ by rw [map_mul]; ring
    _ = ∑ k, binaryToField F (y k j) * ((b k : V) : F) :=
          Finset.sum_congr rfl fun k _ ↦ by rw [← map_sum]; congr 2; exact congrFun (ha k) j
    _ = v j := (hv_decomp j).symm

private theorem csa_checkedBy_le_generatedBy_of_le [Fintype ι] [Fintype ρZ]
    [Field F] [CharP F 2] [NeZero n] {HC : Matrix ρX ι (ZMod 2)} {HD : Matrix ρZ ι (ZMod 2)}
    {α : Fˣ} (hα : α ^ n = 1) (A : ρX → ZMod n) (B : ρZ → ZMod n) (C : ι → ZMod n)
    (hle : HC.checkedBy ≤ HD.generatedBy) :
    (csaMatrixX HC α A C).checkedBy ≤ (csaMatrixZ HD α B C).generatedBy := by
  intro v hv; rw [Matrix.mem_checkedBy_iff] at hv
  let w : ι → F := fun j ↦ ((unitPow α (C j) : Fˣ) : F) * v j
  have hw : w ∈ (HC.map (binaryToField F)).checkedBy := by
    rw [Matrix.mem_checkedBy_iff]; ext i
    have hscale : ((unitPow α (A i) : Fˣ) : F) * ((HC.map (binaryToField F)) *ᵥ w) i =
        (csaMatrixX HC α A C *ᵥ v) i := by
      simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, csaMatrixX_zmodTwo_apply HC hα A C,
        w, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    rw [congrFun hv i, Pi.zero_apply] at hscale
    exact (mul_eq_zero.mp hscale).resolve_left (Units.ne_zero _)
  obtain ⟨a, ha⟩ := Matrix.mem_generatedBy_iff.mp (checkedBy_map_le_generatedBy_map_of_le hle hw)
  rw [Matrix.mem_generatedBy_iff]
  refine ⟨fun i' ↦ a i' * ((unitPow α (-B i') : Fˣ) : F), funext fun j ↦ ?_⟩
  have hcinv : ((unitPow α (-C j) : Fˣ) : F) * ((unitPow α (C j) : Fˣ) : F) = 1 := by
    rw [← Units.val_mul, ← unitPow_add hα, neg_add_cancel, unitPow_zero, Units.val_one]
  have hbinv : ∀ i' : ρZ, a i' * ((unitPow α (-B i') : Fˣ) : F) *
      ((unitPow α (B i') : Fˣ) : F) = a i' := fun i' ↦ by
    rw [mul_assoc, ← Units.val_mul, ← unitPow_add hα, neg_add_cancel, unitPow_zero,
      Units.val_one, mul_one]
  rw [vecMul_csaMatrixZ HD hα B C _ j]
  simp_rw [hbinv]
  rw [congrFun ha j]
  simp only [w, ← mul_assoc, hcinv, one_mul]

/-- The `Z`-distance of any CSA extension `csaCSSCode binCode α hα A B C` is at most
`binCode.distZ`. -/
theorem distZ_csaCode_le [Fintype ι] [Fintype ρX] [Fintype ρZ] [Field F] [CharP F 2]
    [DecidableEq F] [NeZero n] (binCode : TauCeti.CSSCode (ZMod 2) ι ρX ρZ)
    (α : Fˣ) (hα : α ^ n = 1) (A : ρX → ZMod n) (B : ρZ → ZMod n) (C : ι → ZMod n) :
    (csaCSSCode binCode α hα A B C).distZ ≤ binCode.distZ := by
  by_cases hK : 0 < binCode.logicalQubits
  · obtain ⟨z, hzC, hzS, hwt⟩ := binCode.exists_logicalZ_hammingNorm_eq_distZ hK
    have hzC' := (csaLiftX_mem_codeZ_iff binCode α hα A B C z).mpr hzC
    have hzS' : csaLiftX α C z ∉ (csaCSSCode binCode α hα A B C).stabZ := by
      rwa [csaLiftX_mem_stabZ_iff binCode α hα A B C z]
    exact ((csaCSSCode binCode α hα A B C).distZ_le hzC' hzS').trans_eq
      ((hammingNorm_csaLiftX α C z).trans hwt)
  · have hadd := Submodule.finrank_quotient_add_finrank (binCode.stabZ.comap binCode.codeZ.subtype)
    rw [binCode.finrank_logicalZ_quotient] at hadd
    have htop := Submodule.eq_top_iff_finrank_eq.mpr (by omega :
      Module.finrank (ZMod 2) (binCode.stabZ.comap binCode.codeZ.subtype) =
        Module.finrank (ZMod 2) binCode.codeZ)
    have hle : binCode.codeZ ≤ binCode.stabZ := fun z hz ↦ by
      have hmem : (⟨z, hz⟩ : binCode.codeZ) ∈ binCode.stabZ.comap binCode.codeZ.subtype := by
        rw [htop]; trivial
      exact hmem
    have hle' : (csaCSSCode binCode α hα A B C).codeZ ≤
        (csaCSSCode binCode α hα A B C).stabZ := by
      rw [TauCeti.CSSCode.codeZ_def, TauCeti.CSSCode.stabZ_def,
        csaCSSCode_checkX, csaCSSCode_checkZ]
      exact csa_checkedBy_le_generatedBy_of_le hα A B C hle
    have hempty : {d : ℕ | ∃ z ∈ (csaCSSCode binCode α hα A B C).codeZ,
        z ∉ (csaCSSCode binCode α hα A B C).stabZ ∧ hammingNorm z = d} = ∅ := by
      ext d; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨z, hzC, hzS, _⟩; exact hzS (hle' hzC)
    rw [TauCeti.CSSCode.distZ_def, hempty, Nat.sInf_empty]; exact Nat.zero_le _

/-- The `X`-distance of any CSA extension `csaCSSCode binCode α hα A B C` is at most
`binCode.distX`. -/
theorem distX_csaCode_le [Fintype ι] [Fintype ρX] [Fintype ρZ] [Field F] [CharP F 2]
    [DecidableEq F] [NeZero n] (binCode : TauCeti.CSSCode (ZMod 2) ι ρX ρZ)
    (α : Fˣ) (hα : α ^ n = 1) (A : ρX → ZMod n) (B : ρZ → ZMod n) (C : ι → ZMod n) :
    (csaCSSCode binCode α hα A B C).distX ≤ binCode.distX := by
  rw [← (csaCSSCode binCode α hα A B C).dual_distZ, csaCSSCode_dual, ← binCode.dual_distZ]
  exact distZ_csaCode_le binCode.dual α hα B A (-C)

/-- The quantum minimum distance of any CSA extension `csaCSSCode binCode α hα A B C` never
exceeds `binCode.minDist`. -/
theorem minDist_csaCode_le [Fintype ι] [Fintype ρX] [Fintype ρZ] [Field F] [CharP F 2]
    [DecidableEq F] [NeZero n] (binCode : TauCeti.CSSCode (ZMod 2) ι ρX ρZ)
    (α : Fˣ) (hα : α ^ n = 1) (A : ρX → ZMod n) (B : ρZ → ZMod n) (C : ι → ZMod n) :
    (csaCSSCode binCode α hα A B C).minDist ≤ binCode.minDist := by
  rw [TauCeti.CSSCode.minDist_def, TauCeti.CSSCode.minDist_def]
  exact min_le_min (distX_csaCode_le binCode α hα A B C) (distZ_csaCode_le binCode α hα A B C)

/-- Non-vacuity witness on `TauCeti.fourQubitCSSCode`: any CSA extension encodes at least `2`
logical qubits and has positive minimum distance bounded above by `2`. -/
theorem fourQubitCSSCode_csa_minDist_le [Field F] [CharP F 2] [DecidableEq F] [NeZero n]
    (α : Fˣ) (hα : α ^ n = 1) (A : Fin 1 → ZMod n) (B : Fin 1 → ZMod n) (C : Fin 4 → ZMod n) :
    2 ≤ (csaCSSCode TauCeti.fourQubitCSSCode α hα A B C).logicalQubits ∧
      0 < (csaCSSCode TauCeti.fourQubitCSSCode α hα A B C).minDist ∧
      (csaCSSCode TauCeti.fourQubitCSSCode α hα A B C).minDist ≤ 2 := by
  let Q := csaCSSCode TauCeti.fourQubitCSSCode α hα A B C
  have hrx : Q.checkX.rank ≤ 1 := by simpa using Matrix.rank_le_card_height Q.checkX
  have hrz : Q.checkZ.rank ≤ 1 := by simpa using Matrix.rank_le_card_height Q.checkZ
  have hK : 2 ≤ Q.logicalQubits := by
    rw [TauCeti.CSSCode.logicalQubits_def]; simp only [Fintype.card_fin]; omega
  exact ⟨hK, Q.minDist_pos (by omega),
    (minDist_csaCode_le TauCeti.fourQubitCSSCode α hα A B C).trans_eq
      TauCeti.fourQubitCSSCode_minDist⟩

/-- Concrete finite-field witness over `GaloisField 2 m` (`m ≠ 0`, e.g., `m = 2` or `m = 8`):
there exists a primitive element `α` whose CSA extension of `TauCeti.fourQubitCSSCode` is
support-preserving, encodes at least `2` logical qubits, and satisfies `0 < minDist ≤ 2`. -/
theorem exists_csa_fourQubitCSSCode_galoisField (m : ℕ) [NeZero m]
    (A : Fin 1 → ZMod (2 ^ m - 1)) (B : Fin 1 → ZMod (2 ^ m - 1))
    (C : Fin 4 → ZMod (2 ^ m - 1)) :
    ∃ α : (GaloisField 2 m)ˣ, IsPrimitiveRoot α (2 ^ m - 1) ∧
      ∃ hα : α ^ (2 ^ m - 1) = 1,
        let _ : NeZero (2 ^ m - 1) := ⟨two_pow_sub_one_ne_zero m⟩
        let _ : DecidableEq (GaloisField 2 m) := Classical.decEq _
        let Q := csaCSSCode TauCeti.fourQubitCSSCode α hα A B C
        IsSupportPreservingExtension TauCeti.fourQubitCSSCode.checkX
          TauCeti.fourQubitCSSCode.checkZ Q.checkX Q.checkZ ∧
          2 ≤ Q.logicalQubits ∧ 0 < Q.minDist ∧ Q.minDist ≤ 2 := by
  have : NeZero (2 ^ m - 1) := ⟨two_pow_sub_one_ne_zero m⟩
  let _ : DecidableEq (GaloisField 2 m) := Classical.decEq _
  obtain ⟨α, hα⟩ := exists_primitiveRoot_galoisField_two_pow m
  refine ⟨α, hα, hα.pow_eq_one, ?_⟩
  dsimp only
  refine ⟨?_, fourQubitCSSCode_csa_minDist_le α hα.pow_eq_one A B C⟩
  rw [csaCSSCode_checkX, csaCSSCode_checkZ]
  exact isSupportPreservingExtension_csaMatrix_galoisField m hα A B C
    TauCeti.fourQubitCSSCode.isCSSPair

end RowSpaceDescentAndDistanceBounds

end Papers.arxiv_2510_25583
