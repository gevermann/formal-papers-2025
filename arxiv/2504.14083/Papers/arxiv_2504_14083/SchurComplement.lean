module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Sean Molesky, Pengning Chao, Alessio Amaolo, and Alejandro W. Rodriguez,
"Inferring Structure via Duality for Photonic Inverse Design", arXiv:2504.14083 (staged source),
https://arxiv.org/abs/2504.14083. Original paper copyright (c) 2025 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Analysis.Matrix.Order

/-!
# Continuity of Parametric Extrema and Block Schur Complements

Formalization of the continuity lemma for parametric suprema/infima over compact sets and the
block Schur complement factorizations, determinant formulas, and Hermitian definiteness /
semidefiniteness equivalences from the appendices of Molesky, Chao, Amaolo, and Rodriguez,
*Inferring Structure via Duality for Photonic Inverse Design* (`arXiv:2504.14083`).

## Main declarations

- **Parametric extremum continuity (`Optimization`)**:
  - `Optimization.continuous_sSup_of_isCompact`, `Optimization.continuous_sInf_of_isCompact`:
    continuity of `x ↦ sSup ((fun c ↦ f (x, c)) '' K)` and
    `x ↦ sInf ((fun c ↦ f (x, c)) '' K)` for continuous `f : X × C → ℝ` and compact `K : Set C`.
  - `Optimization.continuous_sSup_of_compactSpace`, `Optimization.continuous_sInf_of_compactSpace`:
    compact-space specializations for `sSup (Set.range fun c ↦ f (x, c))` and `sInf`.
- **Commutative-ring block Schur factorizations and determinants (`Matrix`)**:
  - `Matrix.fromBlocks_eq_shear_mul_upper₁₁`, `Matrix.fromBlocks_eq_ldu₁₁`,
    `Matrix.fromBlocks_eq_udl₂₂`: `(1,1)` shear-upper, `(1,1)` LDU, and `(2,2)` UDL block Schur
    factorizations for `fromBlocks A C B D` under `IsUnit A` or `IsUnit D`.
  - `Matrix.det_fromBlocks_eq_mul_schur₁₁`, `Matrix.det_fromBlocks_eq_mul_schur₂₂`: Schur
    determinant factorizations around an invertible `(1,1)` or `(2,2)` block.
- **Hermitian definiteness, semidefiniteness, and Loewner-order Schur equivalences (`Matrix`)**:
  - `Matrix.posDef_fromBlocks_iff_schur₁₁`, `Matrix.posDef_fromBlocks_iff_schur₁₁_of_isUnit`,
    `Matrix.posDef_fromBlocks_iff_schur₂₂`, `Matrix.posDef_fromBlocks_iff_schur₂₂_of_isUnit`:
    positive-definiteness Schur complement characterizations for Hermitian `2 × 2` block matrices.
  - `Matrix.posSemidef_fromBlocks_iff_schur₁₁`, `Matrix.posSemidef_fromBlocks_iff_schur₂₂`:
    positive-semidefiniteness Schur complement characterizations when the pivot block is positive
    definite.
  - `Matrix.neg_posSemidef_fromBlocks_iff_schur₁₁`, `Matrix.neg_posDef_fromBlocks_iff_schur₁₁`,
    `Matrix.fromBlocks_nonneg_iff_schur₁₁`, `Matrix.fromBlocks_nonneg_iff_schur₂₂`,
    `Matrix.fromBlocks_nonpos_iff_schur₁₁`: negated and Loewner-order block Schur equivalences
    matching homogeneous quadratic-program semidefinite constraints.

## Source correspondence

Corresponds to `verlan.tex`, Section `Appendices`:
- Appendix `\S Continuity Lemma` (`Lemma A`):
  `Optimization.continuous_sSup_of_isCompact`, `Optimization.continuous_sInf_of_isCompact`,
  `Optimization.continuous_sSup_of_compactSpace`, `Optimization.continuous_sInf_of_compactSpace`.
- Appendix `\S Schur Complement`:
  `Matrix.fromBlocks_eq_shear_mul_upper₁₁`, `Matrix.fromBlocks_eq_ldu₁₁`,
  `Matrix.fromBlocks_eq_udl₂₂`, `Matrix.det_fromBlocks_eq_mul_schur₁₁`,
  `Matrix.det_fromBlocks_eq_mul_schur₂₂`, `Matrix.posDef_fromBlocks_iff_schur₁₁`,
  `Matrix.posDef_fromBlocks_iff_schur₁₁_of_isUnit`, `Matrix.posDef_fromBlocks_iff_schur₂₂`,
  `Matrix.posDef_fromBlocks_iff_schur₂₂_of_isUnit`, `Matrix.posSemidef_fromBlocks_iff_schur₁₁`,
  `Matrix.posSemidef_fromBlocks_iff_schur₂₂`.
- Appendix `\S Equivalence with Semi-Definite Relaxation`:
  `Matrix.neg_posSemidef_fromBlocks_iff_schur₁₁`, `Matrix.neg_posDef_fromBlocks_iff_schur₁₁`,
  `Matrix.fromBlocks_nonpos_iff_schur₁₁`.

## Formalization Notes

Statement discrepancies for `verlan.tex`:
- In Appendix `\S Continuity Lemma` (proof of `Lemma A`), the argument writes `(x, c) \in X` and
  `N_c^{(x, c)}` in place of `(x, c) \in X \times C` and `N_x^{(x, c)}`, and writes
  `\inf_{c \in C} f(x, c) = \sup_{c \in C} -f(x, c)` with a missing outer minus sign in place of
  `-\sup_{c \in C} (-f(x, c))`.
- In Appendix `\S Schur Complement`, line 643 writes that the block matrix is "positive
  semi-definite iff `A \succ 0` and `D - B A^{-1} C \succ 0`", which characterizes positive
  *definiteness* under Hermitian symmetry `C = Bᴴ`; for positive *semidefiniteness* given
  `A \succ 0`, the exact characterization is `D - B A^{-1} Bᴴ \succeq 0`
  (`Matrix.posSemidef_fromBlocks_iff_schur₁₁`), whereas a block matrix can also be positive
  semidefinite with singular `A \succeq 0` (e.g. `A = 0`, `B = 0`, `D \succeq 0`).
-/

@[expose] public section

namespace Papers.arxiv_2504_14083

namespace Optimization

section Continuity

/-- Continuity of parametric suprema over a compact set: if `f : X × C → ℝ` is continuous and
`K : Set C` is compact, then `x ↦ sSup ((fun c ↦ f (x, c)) '' K)` is continuous on `X`. -/
theorem continuous_sSup_of_isCompact {X C : Type*} [TopologicalSpace X] [TopologicalSpace C]
    {f : X × C → ℝ} {K : Set C} (hK : IsCompact K) (hf : Continuous f) :
    Continuous fun x ↦ sSup ((fun c ↦ f (x, c)) '' K) :=
  hK.continuous_sSup (f := Function.curry f) hf

/-- Continuity of parametric infima over a compact set: if `f : X × C → ℝ` is continuous and
`K : Set C` is compact, then `x ↦ sInf ((fun c ↦ f (x, c)) '' K)` is continuous on `X`. -/
theorem continuous_sInf_of_isCompact {X C : Type*} [TopologicalSpace X] [TopologicalSpace C]
    {f : X × C → ℝ} {K : Set C} (hK : IsCompact K) (hf : Continuous f) :
    Continuous fun x ↦ sInf ((fun c ↦ f (x, c)) '' K) :=
  hK.continuous_sInf (f := Function.curry f) hf

/-- Continuity of parametric suprema over a compact space: if `f : X × C → ℝ` is continuous and
`C` is compact, then `x ↦ sSup (Set.range fun c ↦ f (x, c))` is continuous on `X`. -/
theorem continuous_sSup_of_compactSpace {X C : Type*} [TopologicalSpace X] [TopologicalSpace C]
    [CompactSpace C] {f : X × C → ℝ} (hf : Continuous f) :
    Continuous fun x ↦ sSup (Set.range fun c ↦ f (x, c)) := by
  simpa only [← Set.image_univ] using continuous_sSup_of_isCompact isCompact_univ hf

/-- Continuity of parametric infima over a compact space: if `f : X × C → ℝ` is continuous and
`C` is compact, then `x ↦ sInf (Set.range fun c ↦ f (x, c))` is continuous on `X`. -/
theorem continuous_sInf_of_compactSpace {X C : Type*} [TopologicalSpace X] [TopologicalSpace C]
    [CompactSpace C] {f : X × C → ℝ} (hf : Continuous f) :
    Continuous fun x ↦ sInf (Set.range fun c ↦ f (x, c)) := by
  simpa only [← Set.image_univ] using continuous_sInf_of_isCompact isCompact_univ hf

end Continuity

end Optimization

open _root_.Matrix

namespace Matrix

section CommRingSchur

variable {m n R : Type*} [CommRing R] [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]

/-- Block lower-shear times upper-triangular Schur factorization around an invertible `(1,1)`
block `A`: `fromBlocks A C B D` equals
`fromBlocks 1 0 (B * A⁻¹) 1 * fromBlocks A C 0 (D - B * A⁻¹ * C)`. -/
theorem fromBlocks_eq_shear_mul_upper₁₁ {A : Matrix m m R} {C : Matrix m n R}
    {B : Matrix n m R} {D : Matrix n n R} (hA : IsUnit A) :
    fromBlocks A C B D =
      fromBlocks 1 0 (B * A⁻¹) 1 * fromBlocks A C 0 (D - B * A⁻¹ * C) := by
  have hAdet : IsUnit A.det := (isUnit_iff_isUnit_det A).mp hA
  simp only [fromBlocks_multiply, Matrix.one_mul, Matrix.zero_mul, Matrix.mul_zero, add_zero,
    Matrix.mul_assoc, nonsing_inv_mul A hAdet, Matrix.mul_one, add_sub_cancel]

/-- Block `(1,1)` LDU Schur factorization around an invertible `(1,1)` block `A`. -/
theorem fromBlocks_eq_ldu₁₁ {A : Matrix m m R} {C : Matrix m n R}
    {B : Matrix n m R} {D : Matrix n n R} (hA : IsUnit A) :
    fromBlocks A C B D =
      fromBlocks 1 0 (B * A⁻¹) 1 * fromBlocks A 0 0 (D - B * A⁻¹ * C) *
        fromBlocks 1 (A⁻¹ * C) 0 1 := by
  obtain ⟨hinv⟩ := hA.nonempty_invertible
  simpa only [invOf_eq_nonsing_inv] using fromBlocks_eq_of_invertible₁₁ A C B D

/-- Block `(2,2)` UDL Schur factorization around an invertible `(2,2)` block `D`. -/
theorem fromBlocks_eq_udl₂₂ {A : Matrix m m R} {C : Matrix m n R}
    {B : Matrix n m R} {D : Matrix n n R} (hD : IsUnit D) :
    fromBlocks A C B D =
      fromBlocks 1 (C * D⁻¹) 0 1 * fromBlocks (A - C * D⁻¹ * B) 0 0 D *
        fromBlocks 1 0 (D⁻¹ * B) 1 := by
  obtain ⟨hinv⟩ := hD.nonempty_invertible
  simpa only [invOf_eq_nonsing_inv] using fromBlocks_eq_of_invertible₂₂ A C B D

/-- Schur determinant factorization around an invertible `(1,1)` block `A`:
`(fromBlocks A C B D).det = A.det * (D - B * A⁻¹ * C).det`. -/
theorem det_fromBlocks_eq_mul_schur₁₁ {A : Matrix m m R} {C : Matrix m n R}
    {B : Matrix n m R} {D : Matrix n n R} (hA : IsUnit A) :
    (fromBlocks A C B D).det = A.det * (D - B * A⁻¹ * C).det := by
  rw [fromBlocks_eq_shear_mul_upper₁₁ hA, det_mul, det_fromBlocks_zero₁₂, det_one, det_one,
    mul_one, one_mul, det_fromBlocks_zero₂₁]

/-- Schur determinant factorization around an invertible `(2,2)` block `D`:
`(fromBlocks A C B D).det = D.det * (A - C * D⁻¹ * B).det`. -/
theorem det_fromBlocks_eq_mul_schur₂₂ {A : Matrix m m R} {C : Matrix m n R}
    {B : Matrix n m R} {D : Matrix n n R} (hD : IsUnit D) :
    (fromBlocks A C B D).det = D.det * (A - C * D⁻¹ * B).det := by
  obtain ⟨hinv⟩ := hD.nonempty_invertible
  simpa only [invOf_eq_nonsing_inv] using det_fromBlocks₂₂ A C B D

end CommRingSchur

section HermitianSchur

open scoped ComplexOrder MatrixOrder

private lemma posDef_fromBlocks_zero_iff {m n R : Type*} [Ring R] [PartialOrder R] [StarRing R]
    [AddLeftMono R] [Finite m] [Finite n] {A : Matrix m m R} {D : Matrix n n R} :
    (fromBlocks A 0 0 D).PosDef ↔ A.PosDef ∧ D.PosDef := by
  classical
  let instFm : Fintype m := Fintype.ofFinite m
  let instFn : Fintype n := Fintype.ofFinite n
  refine ⟨fun h ↦ ⟨?_, ?_⟩, fun ⟨hA, hD⟩ ↦ posDef_iff_dotProduct_mulVec.mpr ⟨?_, fun z hz ↦ ?_⟩⟩
  · convert h.submatrix Sum.inl_injective
    ext i j
    simp
  · convert h.submatrix Sum.inr_injective
    ext i j
    simp
  · exact isHermitian_fromBlocks_iff.mpr ⟨hA.1, by simp, by simp, hD.1⟩
  · have hsum :
        star z ⬝ᵥ (fromBlocks A 0 0 D) *ᵥ z =
          star (z ∘ Sum.inl) ⬝ᵥ A *ᵥ (z ∘ Sum.inl) +
            star (z ∘ Sum.inr) ⬝ᵥ D *ᵥ (z ∘ Sum.inr) := by
      simp only [fromBlocks_mulVec, dotProduct_block, Matrix.zero_mulVec, add_zero, zero_add]
      rfl
    rw [hsum]
    by_cases hl : z ∘ Sum.inl = 0
    · have hr : z ∘ Sum.inr ≠ 0 := by
        intro hr
        apply hz
        ext (i | j)
        · exact congrFun hl i
        · exact congrFun hr j
      rw [add_comm]
      exact add_pos_of_pos_of_nonneg (hD.dotProduct_mulVec_pos hr)
        (hA.posSemidef.dotProduct_mulVec_nonneg _)
    · exact add_pos_of_pos_of_nonneg (hA.dotProduct_mulVec_pos hl)
        (hD.posSemidef.dotProduct_mulVec_nonneg _)

private lemma posDef_submatrix_equiv {m n R : Type*} [Ring R] [PartialOrder R] [StarRing R]
    {M : Matrix n n R} (e : m ≃ n) :
    (M.submatrix e e).PosDef ↔ M.PosDef :=
  ⟨fun h ↦ by simpa using h.submatrix e.symm.injective, fun h ↦ h.submatrix e.injective⟩

private lemma posDef_fromBlocks_iff_schur₁₁_of_isHermitian {m n K : Type*}
    [Field K] [PartialOrder K] [StarRing K] [AddLeftMono K]
    [Fintype m] [Finite n] [DecidableEq m]
    {A : Matrix m m K} {B : Matrix m n K} {D : Matrix n n K}
    (hHermA : A.IsHermitian) (hA : IsUnit A) :
    (fromBlocks A B Bᴴ D).PosDef ↔ A.PosDef ∧ (D - Bᴴ * A⁻¹ * B).PosDef := by
  classical
  let instFn : Fintype n := Fintype.ofFinite n
  let U : Matrix (m ⊕ n) (m ⊕ n) K := fromBlocks 1 (A⁻¹ * B) 0 1
  have hU : IsUnit U := isUnit_fromBlocks_zero₂₁.mpr ⟨isUnit_one, isUnit_one⟩
  have hUstar : star U = fromBlocks 1 0 (Bᴴ * A⁻¹) 1 := by
    rw [star_eq_conjTranspose]
    simp [U, fromBlocks_conjTranspose, hHermA.inv.eq]
  have hcongr :
      fromBlocks A B Bᴴ D = star U * fromBlocks A 0 0 (D - Bᴴ * A⁻¹ * B) * U := by
    rw [hUstar]
    exact fromBlocks_eq_ldu₁₁ hA
  rw [hcongr, Matrix.IsUnit.posDef_star_left_conjugate_iff hU, posDef_fromBlocks_zero_iff]

section PosDefSchur

variable {m n K : Type*} [Field K] [PartialOrder K] [StarRing K] [AddLeftMono K]

/-- A Hermitian `2 × 2` block matrix with invertible `(1,1)` block `A` is positive definite if and
only if `A` and the Schur complement `D - Bᴴ * A⁻¹ * B` are positive definite. -/
theorem posDef_fromBlocks_iff_schur₁₁_of_isUnit [Fintype m] [Finite n] [DecidableEq m]
    {A : Matrix m m K} {B : Matrix m n K} {D : Matrix n n K} (hA : IsUnit A) :
    (fromBlocks A B Bᴴ D).PosDef ↔ A.PosDef ∧ (D - Bᴴ * A⁻¹ * B).PosDef := by
  refine ⟨fun h ↦ ?_, fun ⟨hpA, hS⟩ ↦ ?_⟩
  · have hHermA : A.IsHermitian := (isHermitian_fromBlocks_iff.mp h.isHermitian).1
    exact (posDef_fromBlocks_iff_schur₁₁_of_isHermitian hHermA hA).mp h
  · exact (posDef_fromBlocks_iff_schur₁₁_of_isHermitian hpA.isHermitian hA).mpr ⟨hpA, hS⟩

/-- When the `(1,1)` block `A` is positive definite, `fromBlocks A B Bᴴ D` is positive definite if
and only if the Schur complement `D - Bᴴ * A⁻¹ * B` is positive definite. -/
theorem posDef_fromBlocks_iff_schur₁₁ [Fintype m] [Finite n] [DecidableEq m]
    {A : Matrix m m K} {B : Matrix m n K} {D : Matrix n n K} (hA : A.PosDef) :
    (fromBlocks A B Bᴴ D).PosDef ↔ (D - Bᴴ * A⁻¹ * B).PosDef := by
  simpa [hA] using posDef_fromBlocks_iff_schur₁₁_of_isUnit hA.isUnit (B := B) (D := D)

/-- A Hermitian `2 × 2` block matrix with invertible `(2,2)` block `D` is positive definite if and
only if `D` and the Schur complement `A - B * D⁻¹ * Bᴴ` are positive definite. -/
theorem posDef_fromBlocks_iff_schur₂₂_of_isUnit [Finite m] [Fintype n] [DecidableEq n]
    {A : Matrix m m K} {B : Matrix m n K} {D : Matrix n n K} (hD : IsUnit D) :
    (fromBlocks A B Bᴴ D).PosDef ↔ D.PosDef ∧ (A - B * D⁻¹ * Bᴴ).PosDef := by
  rw [← posDef_submatrix_equiv (Equiv.sumComm n m), Equiv.sumComm_apply,
    fromBlocks_submatrix_sum_swap_sum_swap]
  have hswap : fromBlocks D Bᴴ B A = fromBlocks D Bᴴ (Bᴴ)ᴴ A := by
    simp only [conjTranspose_conjTranspose]
  rw [hswap, posDef_fromBlocks_iff_schur₁₁_of_isUnit hD, conjTranspose_conjTranspose]

/-- When the `(2,2)` block `D` is positive definite, `fromBlocks A B Bᴴ D` is positive definite if
and only if the Schur complement `A - B * D⁻¹ * Bᴴ` is positive definite. -/
theorem posDef_fromBlocks_iff_schur₂₂ [Finite m] [Fintype n] [DecidableEq n]
    {A : Matrix m m K} {B : Matrix m n K} {D : Matrix n n K} (hD : D.PosDef) :
    (fromBlocks A B Bᴴ D).PosDef ↔ (A - B * D⁻¹ * Bᴴ).PosDef := by
  simpa [hD] using posDef_fromBlocks_iff_schur₂₂_of_isUnit hD.isUnit (A := A) (B := B)

end PosDefSchur

section PosSemidefSchur

variable {m n K : Type*} [Field K] [PartialOrder K] [StarRing K] [StarOrderedRing K]

/-- When the `(1,1)` block `A` is positive definite, `fromBlocks A B Bᴴ D` is positive semidefinite
if and only if the Schur complement `D - Bᴴ * A⁻¹ * B` is positive semidefinite. -/
theorem posSemidef_fromBlocks_iff_schur₁₁ [Fintype m] [Finite n] [DecidableEq m]
    {A : Matrix m m K} {B : Matrix m n K} {D : Matrix n n K} (hA : A.PosDef) :
    (fromBlocks A B Bᴴ D).PosSemidef ↔ (D - Bᴴ * A⁻¹ * B).PosSemidef := by
  obtain ⟨hinv⟩ := hA.isUnit.nonempty_invertible
  exact hA.fromBlocks₁₁ B D

/-- When the `(2,2)` block `D` is positive definite, `fromBlocks A B Bᴴ D` is positive semidefinite
if and only if the Schur complement `A - B * D⁻¹ * Bᴴ` is positive semidefinite. -/
theorem posSemidef_fromBlocks_iff_schur₂₂ [Finite m] [Fintype n] [DecidableEq n]
    {A : Matrix m m K} {B : Matrix m n K} {D : Matrix n n K} (hD : D.PosDef) :
    (fromBlocks A B Bᴴ D).PosSemidef ↔ (A - B * D⁻¹ * Bᴴ).PosSemidef := by
  obtain ⟨hinv⟩ := hD.isUnit.nonempty_invertible
  exact hD.fromBlocks₂₂ A B

end PosSemidefSchur

private lemma neg_fromBlocks_neg_eq {m n R : Type*} [CommRing R] [StarRing R]
    (A : Matrix m m R) (B : Matrix m n R) (C : Matrix n n R) :
    -fromBlocks (-A) B Bᴴ C = fromBlocks A (-B) (-B)ᴴ (-C) := by
  simp only [fromBlocks_neg, neg_neg, conjTranspose_neg]

private lemma neg_schur_neg_eq {m n R : Type*} [CommRing R] [StarRing R] [Fintype m]
    [DecidableEq m] (A : Matrix m m R) (B : Matrix m n R) (C : Matrix n n R) :
    -C - (-B)ᴴ * A⁻¹ * (-B) = -(C + Bᴴ * A⁻¹ * B) := by
  simp only [conjTranspose_neg, Matrix.neg_mul, Matrix.mul_neg, neg_neg, sub_eq_add_neg, neg_add]

section NegSchur

variable {m n K : Type*} [Field K] [PartialOrder K] [StarRing K] [Fintype m] [Finite n]
  [DecidableEq m]

/-- Negated Hermitian block Schur characterization (semidefinite case): when `A` is positive
definite, `-fromBlocks (-A) B Bᴴ C` is positive semidefinite if and only if
`-(C + Bᴴ * A⁻¹ * B)` is positive semidefinite. -/
theorem neg_posSemidef_fromBlocks_iff_schur₁₁ [StarOrderedRing K]
    {A : Matrix m m K} {B : Matrix m n K} {C : Matrix n n K} (hA : A.PosDef) :
    (-fromBlocks (-A) B Bᴴ C).PosSemidef ↔ (-(C + Bᴴ * A⁻¹ * B)).PosSemidef := by
  rw [neg_fromBlocks_neg_eq, posSemidef_fromBlocks_iff_schur₁₁ hA, neg_schur_neg_eq]

/-- Negated Hermitian block Schur characterization (definite case): when `A` is positive definite,
`-fromBlocks (-A) B Bᴴ C` is positive definite if and only if `-(C + Bᴴ * A⁻¹ * B)` is positive
definite. -/
theorem neg_posDef_fromBlocks_iff_schur₁₁ [AddLeftMono K]
    {A : Matrix m m K} {B : Matrix m n K} {C : Matrix n n K} (hA : A.PosDef) :
    (-fromBlocks (-A) B Bᴴ C).PosDef ↔ (-(C + Bᴴ * A⁻¹ * B)).PosDef := by
  rw [neg_fromBlocks_neg_eq, posDef_fromBlocks_iff_schur₁₁ hA, neg_schur_neg_eq]

end NegSchur

section LoewnerSchur

variable {m n 𝕜 : Type*} [RCLike 𝕜]

/-- Loewner-order positive-semidefinite Schur equivalence around a positive-definite `(1,1)` block
`A`: `0 ≤ fromBlocks A B Bᴴ D` if and only if `0 ≤ D - Bᴴ * A⁻¹ * B`. -/
theorem fromBlocks_nonneg_iff_schur₁₁ [Fintype m] [Finite n] [DecidableEq m]
    {A : Matrix m m 𝕜} {B : Matrix m n 𝕜} {D : Matrix n n 𝕜} (hA : A.PosDef) :
    (0 : Matrix (m ⊕ n) (m ⊕ n) 𝕜) ≤ fromBlocks A B Bᴴ D ↔ 0 ≤ D - Bᴴ * A⁻¹ * B := by
  rw [nonneg_iff_posSemidef, nonneg_iff_posSemidef, posSemidef_fromBlocks_iff_schur₁₁ hA]

/-- Loewner-order positive-semidefinite Schur equivalence around a positive-definite `(2,2)` block
`D`: `0 ≤ fromBlocks A B Bᴴ D` if and only if `0 ≤ A - B * D⁻¹ * Bᴴ`. -/
theorem fromBlocks_nonneg_iff_schur₂₂ [Finite m] [Fintype n] [DecidableEq n]
    {A : Matrix m m 𝕜} {B : Matrix m n 𝕜} {D : Matrix n n 𝕜} (hD : D.PosDef) :
    (0 : Matrix (m ⊕ n) (m ⊕ n) 𝕜) ≤ fromBlocks A B Bᴴ D ↔ 0 ≤ A - B * D⁻¹ * Bᴴ := by
  rw [nonneg_iff_posSemidef, nonneg_iff_posSemidef, posSemidef_fromBlocks_iff_schur₂₂ hD]

/-- Loewner-order negative-semidefinite Schur equivalence matching homogeneous QCQP constraints:
when `A` is positive definite, `fromBlocks (-A) B Bᴴ C ≤ 0` if and only if
`C + Bᴴ * A⁻¹ * B ≤ 0`. -/
theorem fromBlocks_nonpos_iff_schur₁₁ [Fintype m] [Finite n] [DecidableEq m]
    {A : Matrix m m 𝕜} {B : Matrix m n 𝕜} {C : Matrix n n 𝕜} (hA : A.PosDef) :
    fromBlocks (-A) B Bᴴ C ≤ (0 : Matrix (m ⊕ n) (m ⊕ n) 𝕜) ↔ C + Bᴴ * A⁻¹ * B ≤ 0 := by
  rw [Matrix.le_iff, Matrix.le_iff, zero_sub, zero_sub, neg_posSemidef_fromBlocks_iff_schur₁₁ hA]

end LoewnerSchur

end HermitianSchur

end Matrix

end Papers.arxiv_2504_14083
