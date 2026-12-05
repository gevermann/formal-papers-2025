module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cláudia Mendes Araújo, Faustino A. Maciala,
   and Pedro Patrício, "On generalized inverses of matrices associated with certain graph
   classes", arXiv:2510.23529 (arXiv:2510.23529v1), https://arxiv.org/abs/2510.23529v1, DOI:
   https://doi.org/10.1007/s00009-026-03059-6. Original paper copyright (c) 2025 Cláudia Mendes
   Araújo, Faustino A. Maciala, and Pedro Patrício, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5 of CC
   BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by or
   affiliation with the original authors or copyright holders is implied. See
   Papers/arxiv_2510_23529/README.md.
-/

public import Papers.arxiv_2510_23529.Preliminaries

import Mathlib.LinearAlgebra.Matrix.Charpoly.Minpoly

/-!
# Drazin and Group Inverses for $D$-Linked Stars Digraphs

Formalization of Section 4.1 ( / ) of
`generalized_inverses.tex` (`arXiv:2510.23529v1`):

1. **Group invertibility and explicit group inverse**: equivalence of
   `IsGroupInvertible (linkedStarsBlockMatrix A x y)`,
   `IsUnit (linkedDiagRow x * linkedDiagCol y)`, and `∀ i, x i ⬝ᵥ y i ≠ 0`, together with the
   closed-form group inverse `linkedStarsGroupInv A x y`.
2. **Drazin index under orthogonality**:
   the identity `drazinIndex (linkedStarsBlockMatrix A x y) = drazinIndex A + 2` on nonempty
   vertex sets (`[Nonempty ι]`) covering `drazinIndex A = 0` and `1 ≤ drazinIndex A` (including
   nilpotent `A`), alongside the empty-index boundary check
   `drazinIndex_linkedStarsBlockMatrix_fin_zero`.
3. **Non-vacuity benchmark witnesses over `ℚ`**: explicit `Fin 2 × Fin 2` witnesses for
   non-diagonal group invertibility and for Drazin indices `0 ↦ 2`, `1 ↦ 3`, and `2 ↦ 4`.

## Main declarations

- `isUnit_linkedStarsFactorR_mul_linkedStarsFactorL_iff`,
  `isUnit_linkedDiagRow_mul_linkedDiagCol_iff`, `linkedStarsGroupInv`, `linkedStarsGroupInv_def`,
  `toBlocks₁₁_linkedStarsGroupInv`, `toBlocks₁₂_linkedStarsGroupInv`,
  `toBlocks₂₁_linkedStarsGroupInv`, `toBlocks₂₂_linkedStarsGroupInv`,
  `linkedStarsBlockMatrix_groupInvertible_tfae`, `isDrazinInverseOf_linkedStarsGroupInv`,
  `isDrazinInverseOf_linkedStarsGroupInv_of_forall_dotProduct_ne_zero`,
  `drazinInverse_linkedStarsBlockMatrix_of_isUnit`,
  `drazinInverse_linkedStarsBlockMatrix_of_forall_dotProduct_ne_zero`,
  `drazinInverse_linkedStarsBlockMatrix_of_isGroupInvertible`.
- `drazinIndex_linkedStarsBlockMatrix_fin_zero`,
  `drazinIndex_linkedStarsBlockMatrix_eq_add_two`.
- `linkedStarsGroupInv_finTwo_witness`, `linkedStarsDrazinIndex_finTwo_unit_witness`,
  `linkedStarsDrazinIndex_finTwo_groupInv_witness`,
  `linkedStarsDrazinIndex_finTwo_indexTwo_witness`.

## Source correspondence

- ,
  (`generalized_inverses.tex`, `arXiv:2510.23529v1`):
  - : `isUnit_linkedStarsFactorR_mul_linkedStarsFactorL_iff`,
    `isUnit_linkedDiagRow_mul_linkedDiagCol_iff`, `linkedStarsBlockMatrix_groupInvertible_tfae`,
    `linkedStarsGroupInv`, `isDrazinInverseOf_linkedStarsGroupInv`,
    `drazinInverse_linkedStarsBlockMatrix_of_isUnit`,
    `drazinInverse_linkedStarsBlockMatrix_of_forall_dotProduct_ne_zero`.
  - : `drazinIndex_linkedStarsBlockMatrix_eq_add_two`.

## Formalization Notes

None (following standard graph-theoretic convention for graphs on $n \ge 1$ vertices
$v_1, \dots, v_n$,  takes `[Nonempty ι]`, and the formal proof handles
both $i(A) = 0$ and nilpotent $A$ with $\deg g = 0$ uniformly).
-/

@[expose] public section

namespace Papers.arxiv_2510_23529

open Matrix Polynomial

/-! ### 1. Group invertibility and explicit group inverse -/

section GroupInvertibility

section BlockInverseHelpers

private lemma fromBlocks_one_zero_mul_explicit_inv
    {ι K : Type*} [CommRing K] [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι K) {BC : Matrix ι ι K} (hBC : IsUnit BC) :
    fromBlocks A 1 BC 0 * fromBlocks 0 BC⁻¹ 1 (-(A * BC⁻¹)) = 1 ∧
      fromBlocks 0 BC⁻¹ 1 (-(A * BC⁻¹)) * fromBlocks A 1 BC 0 = 1 := by
  have hdet : IsUnit BC.det := (Matrix.isUnit_iff_isUnit_det BC).mp hBC
  have h1 : BC * BC⁻¹ = 1 := Matrix.mul_nonsing_inv BC hdet
  have h2 : BC⁻¹ * BC = 1 := Matrix.nonsing_inv_mul BC hdet
  constructor
  · rw [Matrix.fromBlocks_multiply, ← Matrix.fromBlocks_one]
    simp only [Matrix.mul_zero, Matrix.zero_mul, Matrix.one_mul, Matrix.mul_neg,
      neg_zero, add_zero, zero_add, add_neg_cancel, h1]
  · rw [Matrix.fromBlocks_multiply, ← Matrix.fromBlocks_one]
    simp only [Matrix.mul_zero, Matrix.zero_mul, Matrix.one_mul, Matrix.neg_mul,
      Matrix.mul_assoc, h2, Matrix.mul_one, add_zero, zero_add, add_neg_cancel]

private lemma isUnit_fromBlocks_one_zero_iff
    {ι K : Type*} [CommRing K] [Fintype ι] [DecidableEq ι]
    (A BC : Matrix ι ι K) :
    IsUnit (fromBlocks A (1 : Matrix ι ι K) BC 0) ↔ IsUnit BC := by
  refine ⟨fun ⟨u, hu⟩ ↦ ?_, fun hBC ↦ ?_⟩
  · let U : Matrix (ι ⊕ ι) (ι ⊕ ι) K := ↑u⁻¹
    have hmulR : fromBlocks A (1 : Matrix ι ι K) BC 0 * U = 1 := by
      rw [← hu]; exact Units.mul_inv u
    have hmulL : U * fromBlocks A (1 : Matrix ι ι K) BC 0 = 1 := by
      rw [← hu]; exact Units.inv_mul u
    rw [← Matrix.fromBlocks_toBlocks U, Matrix.fromBlocks_multiply,
      ← Matrix.fromBlocks_one] at hmulR hmulL
    have hR22 : BC * U.toBlocks₁₂ = 1 := by
      have h := congrArg Matrix.toBlocks₂₂ hmulR
      simpa only [Matrix.toBlocks_fromBlocks₂₂, Matrix.zero_mul, add_zero] using h
    have hL12 : U.toBlocks₁₁ = 0 := by
      have h := congrArg Matrix.toBlocks₁₂ hmulL
      simpa only [Matrix.toBlocks_fromBlocks₁₂, Matrix.mul_one, Matrix.mul_zero, add_zero] using h
    have hL11 : U.toBlocks₁₂ * BC = 1 := by
      have h := congrArg Matrix.toBlocks₁₁ hmulL
      simpa only [Matrix.toBlocks_fromBlocks₁₁, hL12, Matrix.zero_mul, zero_add] using h
    exact ⟨⟨BC, U.toBlocks₁₂, hR22, hL11⟩, rfl⟩
  · obtain ⟨hR, hL⟩ := fromBlocks_one_zero_mul_explicit_inv A hBC
    exact ⟨⟨fromBlocks A 1 BC 0, fromBlocks 0 BC⁻¹ 1 (-(A * BC⁻¹)), hR, hL⟩, rfl⟩

end BlockInverseHelpers

section FactorUnits

variable {ι : Type*} {ρ : ι → Type*} {K : Type*}
  [Field K] [Fintype ι] [DecidableEq ι] [∀ i, Fintype (ρ i)]

/-- Invertibility of the swapped full-rank factor product
`linkedStarsFactorR x * linkedStarsFactorL A y` is equivalent to invertibility of
`linkedDiagRow x * linkedDiagCol y`. -/
theorem isUnit_linkedStarsFactorR_mul_linkedStarsFactorL_iff
    (A : Matrix ι ι K) (x y : ∀ i : ι, ρ i → K) :
    IsUnit (linkedStarsFactorR x * linkedStarsFactorL A y) ↔
      IsUnit (linkedDiagRow x * linkedDiagCol y) := by
  rw [linkedStarsFactorR_mul_linkedStarsFactorL]
  exact isUnit_fromBlocks_one_zero_iff A (linkedDiagRow x * linkedDiagCol y)

/-- Invertibility of `linkedDiagRow x * linkedDiagCol y` is equivalent to nonvanishing of every
dot product `x i ⬝ᵥ y i`. -/
theorem isUnit_linkedDiagRow_mul_linkedDiagCol_iff (x y : ∀ i : ι, ρ i → K) :
    IsUnit (linkedDiagRow x * linkedDiagCol y) ↔ ∀ i, x i ⬝ᵥ y i ≠ 0 := by
  rw [linkedDiagRow_mul_linkedDiagCol]
  refine ⟨fun ⟨u, hu⟩ i hzero ↦ ?_, fun hne ↦ ?_⟩
  · have hmul : (Matrix.diagonal fun k ↦ x k ⬝ᵥ y k) * (↑u⁻¹ : Matrix ι ι K) = 1 := by
      rw [← hu]; exact Units.mul_inv u
    have hent := congrFun (congrFun hmul i) i
    rw [Matrix.diagonal_mul, Matrix.one_apply_eq, hzero, zero_mul] at hent
    exact zero_ne_one hent
  · refine ⟨⟨Matrix.diagonal fun i ↦ x i ⬝ᵥ y i,
      Matrix.diagonal fun i ↦ (x i ⬝ᵥ y i)⁻¹, ?_, ?_⟩, rfl⟩
    · rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
      exact congrArg Matrix.diagonal (funext fun i ↦ mul_inv_cancel₀ (hne i))
    · rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
      exact congrArg Matrix.diagonal (funext fun i ↦ inv_mul_cancel₀ (hne i))

/-- Explicit group inverse formula for `linkedStarsBlockMatrix A x y` when
`linkedDiagRow x * linkedDiagCol y` is invertible. -/
noncomputable def linkedStarsGroupInv (A : Matrix ι ι K) (x y : ∀ i : ι, ρ i → K) :
    Matrix (ι ⊕ Σ i : ι, ρ i) (ι ⊕ Σ i : ι, ρ i) K :=
  let BC := linkedDiagRow x * linkedDiagCol y
  fromBlocks 0 (BC⁻¹ * linkedDiagRow x) (linkedDiagCol y * BC⁻¹)
    (-(linkedDiagCol y * BC⁻¹ * A * BC⁻¹ * linkedDiagRow x))

/-- Definitional unfolding of `linkedStarsGroupInv`. -/
theorem linkedStarsGroupInv_def (A : Matrix ι ι K) (x y : ∀ i : ι, ρ i → K) :
    linkedStarsGroupInv A x y =
      let BC := linkedDiagRow x * linkedDiagCol y
      fromBlocks 0 (BC⁻¹ * linkedDiagRow x) (linkedDiagCol y * BC⁻¹)
        (-(linkedDiagCol y * BC⁻¹ * A * BC⁻¹ * linkedDiagRow x)) := rfl

@[simp, grind =] theorem toBlocks₁₁_linkedStarsGroupInv (A : Matrix ι ι K)
    (x y : ∀ i : ι, ρ i → K) : (linkedStarsGroupInv A x y).toBlocks₁₁ = 0 := rfl
@[simp, grind =] theorem toBlocks₁₂_linkedStarsGroupInv (A : Matrix ι ι K)
    (x y : ∀ i : ι, ρ i → K) :
    (linkedStarsGroupInv A x y).toBlocks₁₂ =
      (linkedDiagRow x * linkedDiagCol y)⁻¹ * linkedDiagRow x := rfl
@[simp, grind =] theorem toBlocks₂₁_linkedStarsGroupInv (A : Matrix ι ι K)
    (x y : ∀ i : ι, ρ i → K) :
    (linkedStarsGroupInv A x y).toBlocks₂₁ =
      linkedDiagCol y * (linkedDiagRow x * linkedDiagCol y)⁻¹ := rfl
@[simp, grind =] theorem toBlocks₂₂_linkedStarsGroupInv (A : Matrix ι ι K)
    (x y : ∀ i : ι, ρ i → K) :
    (linkedStarsGroupInv A x y).toBlocks₂₂ =
      -(linkedDiagCol y * (linkedDiagRow x * linkedDiagCol y)⁻¹ * A *
        (linkedDiagRow x * linkedDiagCol y)⁻¹ * linkedDiagRow x) := rfl

end FactorUnits

section GroupInvMain

variable {ι : Type*} {ρ : ι → Type*} {K : Type*}
  [Field K] [Fintype ι] [DecidableEq ι] [∀ i, Fintype (ρ i)] [∀ i, DecidableEq (ρ i)]

/-- Three-way equivalence for group invertibility of `linkedStarsBlockMatrix A x y` when all
vectors `x i` and `y i` are strictly nonzero. -/
theorem linkedStarsBlockMatrix_groupInvertible_tfae
    (A : Matrix ι ι K) {x y : ∀ i : ι, ρ i → K}
    (hx : ∀ i, IsStrictlyNonzero (x i)) (hy : ∀ i, IsStrictlyNonzero (y i)) :
    List.TFAE
      [IsGroupInvertible (linkedStarsBlockMatrix A x y),
       IsUnit (linkedDiagRow x * linkedDiagCol y),
       ∀ i, x i ⬝ᵥ y i ≠ 0] := by
  obtain ⟨L, hL⟩ := exists_left_inv_linkedStarsFactorL A (fun i ↦ (hy i).ne_zero)
  obtain ⟨R₀, hR₀⟩ := exists_right_inv_linkedStarsFactorR (fun i ↦ (hx i).ne_zero)
  have h12 : IsGroupInvertible (linkedStarsBlockMatrix A x y) ↔
      IsUnit (linkedDiagRow x * linkedDiagCol y) := by
    rw [← linkedStarsFactorL_mul_linkedStarsFactorR,
      isGroupInvertible_mul_iff_isUnit_of_left_inv_of_right_inv_rect hL hR₀,
      isUnit_linkedStarsFactorR_mul_linkedStarsFactorL_iff]
  have h23 : IsUnit (linkedDiagRow x * linkedDiagCol y) ↔ ∀ i, x i ⬝ᵥ y i ≠ 0 :=
    isUnit_linkedDiagRow_mul_linkedDiagCol_iff x y
  tfae_have 1 ↔ 2 := h12
  tfae_have 2 ↔ 3 := h23
  tfae_finish

/-- When `linkedDiagRow x * linkedDiagCol y` is a unit, `linkedStarsGroupInv A x y` is the
index-`1` Drazin (group) inverse of `linkedStarsBlockMatrix A x y`. -/
theorem isDrazinInverseOf_linkedStarsGroupInv
    {A : Matrix ι ι K} {x y : ∀ i : ι, ρ i → K}
    (hBC : IsUnit (linkedDiagRow x * linkedDiagCol y)) :
    IsDrazinInverseOf (linkedStarsBlockMatrix A x y) (linkedStarsGroupInv A x y) 1 := by
  let BC := linkedDiagRow x * linkedDiagCol y
  let F := linkedStarsFactorL A y
  let G := linkedStarsFactorR x
  let V : Matrix (ι ⊕ ι) (ι ⊕ ι) K := fromBlocks 0 BC⁻¹ 1 (-(A * BC⁻¹))
  obtain ⟨hR, hL⟩ := fromBlocks_one_zero_mul_explicit_inv A hBC
  have hGF : G * F = fromBlocks A 1 BC 0 := linkedStarsFactorR_mul_linkedStarsFactorL A x y
  have hcomm : Commute (G * F) V := by rw [hGF]; exact hR.trans hL.symm
  have hVGF : V * (G * F) = 1 := by rw [hGF]; exact hL
  have hu : IsDrazinInverseOf (G * F) V 0 :=
    ⟨hcomm, by rw [hVGF, Matrix.one_mul], by rw [pow_zero, Matrix.one_mul, hVGF]⟩
  have hmul : F * V ^ 2 * G = linkedStarsGroupInv A x y := by
    have hFV : F * V = fromBlocks 1 0 0 (linkedDiagCol y * BC⁻¹) := by
      dsimp only [F, V]
      rw [linkedStarsFactorL_def, Matrix.fromBlocks_multiply]
      simp only [Matrix.mul_zero, Matrix.zero_mul, Matrix.one_mul, Matrix.mul_neg,
        neg_zero, add_zero, zero_add, add_neg_cancel]
    have hVG : V * G = fromBlocks 0 (BC⁻¹ * linkedDiagRow x) 1 (-(A * BC⁻¹ * linkedDiagRow x)) := by
      dsimp only [G, V]
      rw [linkedStarsFactorR_def, Matrix.fromBlocks_multiply]
      simp only [Matrix.mul_zero, Matrix.mul_one, Matrix.neg_mul, add_zero, zero_add]
    calc F * V ^ 2 * G = (F * V) * (V * G) := by rw [sq]; simp only [Matrix.mul_assoc]
      _ = linkedStarsGroupInv A x y := by
          rw [hFV, hVG, linkedStarsGroupInv_def, Matrix.fromBlocks_multiply]
          simp only [Matrix.mul_zero, Matrix.zero_mul, Matrix.one_mul, Matrix.mul_one,
            Matrix.mul_neg, neg_zero, add_zero, zero_add, Matrix.mul_assoc]
          rfl
  rw [← linkedStarsFactorL_mul_linkedStarsFactorR, ← hmul]
  simpa only [zero_add] using IsDrazinInverseOf.mul_swap_rect hu

/-- When `∀ i, x i ⬝ᵥ y i ≠ 0`, `linkedStarsGroupInv A x y` is the index-`1` Drazin (group)
inverse of `linkedStarsBlockMatrix A x y`. -/
theorem isDrazinInverseOf_linkedStarsGroupInv_of_forall_dotProduct_ne_zero
    {A : Matrix ι ι K} {x y : ∀ i : ι, ρ i → K}
    (hxy : ∀ i, x i ⬝ᵥ y i ≠ 0) :
    IsDrazinInverseOf (linkedStarsBlockMatrix A x y) (linkedStarsGroupInv A x y) 1 :=
  isDrazinInverseOf_linkedStarsGroupInv
    ((isUnit_linkedDiagRow_mul_linkedDiagCol_iff x y).mpr hxy)

/-- Closed-form group inverse of `linkedStarsBlockMatrix A x y` when
`linkedDiagRow x * linkedDiagCol y` is invertible. -/
theorem drazinInverse_linkedStarsBlockMatrix_of_isUnit
    {A : Matrix ι ι K} {x y : ∀ i : ι, ρ i → K}
    (hBC : IsUnit (linkedDiagRow x * linkedDiagCol y)) :
    drazinInverse (linkedStarsBlockMatrix A x y) = linkedStarsGroupInv A x y :=
  (isDrazinInverseOf_linkedStarsGroupInv hBC).eq_drazinInverse.symm

/-- Closed-form group inverse of `linkedStarsBlockMatrix A x y` when `∀ i, x i ⬝ᵥ y i ≠ 0`. -/
theorem drazinInverse_linkedStarsBlockMatrix_of_forall_dotProduct_ne_zero
    {A : Matrix ι ι K} {x y : ∀ i : ι, ρ i → K}
    (hxy : ∀ i, x i ⬝ᵥ y i ≠ 0) :
    drazinInverse (linkedStarsBlockMatrix A x y) = linkedStarsGroupInv A x y :=
  (isDrazinInverseOf_linkedStarsGroupInv_of_forall_dotProduct_ne_zero hxy).eq_drazinInverse.symm

/-- Closed-form group inverse of `linkedStarsBlockMatrix A x y` under strict nonzeroness and
group invertibility. -/
theorem drazinInverse_linkedStarsBlockMatrix_of_isGroupInvertible
    {A : Matrix ι ι K} {x y : ∀ i : ι, ρ i → K}
    (hx : ∀ i, IsStrictlyNonzero (x i)) (hy : ∀ i, IsStrictlyNonzero (y i))
    (hM : IsGroupInvertible (linkedStarsBlockMatrix A x y)) :
    drazinInverse (linkedStarsBlockMatrix A x y) = linkedStarsGroupInv A x y :=
  drazinInverse_linkedStarsBlockMatrix_of_isUnit
    (((linkedStarsBlockMatrix_groupInvertible_tfae A hx hy).out 1 2).mp hM)

end GroupInvMain

end GroupInvertibility

/-! ### 2. Drazin index under orthogonality -/

section DrazinIndexOrthogonal

/-- Sharpness of `[Nonempty ι]` in `drazinIndex_linkedStarsBlockMatrix_eq_add_two`: on `ι = Fin 0`,
all quantified vector hypotheses hold vacuously, yet `linkedStarsBlockMatrix A x y` is the `0 × 0`
unit matrix with Drazin index `0 ≠ 2`. -/
theorem drazinIndex_linkedStarsBlockMatrix_fin_zero :
    let ρ : Fin 0 → Type := Fin.elim0
    let _ : ∀ i, Fintype (ρ i) := fun i ↦ i.elim0
    let _ : ∀ i, DecidableEq (ρ i) := fun i ↦ i.elim0
    let A : Matrix (Fin 0) (Fin 0) ℚ := 0
    let x : ∀ i : Fin 0, ρ i → ℚ := fun i ↦ i.elim0
    let y : ∀ i : Fin 0, ρ i → ℚ := fun i ↦ i.elim0
    (∀ i, IsStrictlyNonzero (x i)) ∧ (∀ i, IsStrictlyNonzero (y i)) ∧
      (∀ i, x i ⬝ᵥ y i = 0) ∧ drazinIndex (linkedStarsBlockMatrix A x y) = 0 ∧
      drazinIndex A + 2 = 2 ∧ drazinIndex (linkedStarsBlockMatrix A x y) ≠ drazinIndex A + 2 := by
  intro ρ instF instD A x y
  have hM1 : linkedStarsBlockMatrix A x y = 1 := by
    ext u; rcases u with i | ⟨i, _⟩ <;> exact i.elim0
  have hA1 : A = 1 := by ext i; exact i.elim0
  refine ⟨fun i ↦ i.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0, ?_, ?_, ?_⟩
  · rw [hM1, drazinIndex_one]
  · rw [hA1, drazinIndex_one]
  · rw [hM1, hA1, drazinIndex_one]; decide

section IndexHelpers

private lemma pow_succ_fromBlocks_one_zero
    {ι K : Type*} [CommRing K] [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι K) (j : ℕ) :
    (fromBlocks A (1 : Matrix ι ι K) (0 : Matrix ι ι K) 0) ^ (j + 1) =
      fromBlocks (A ^ (j + 1)) (A ^ j) 0 0 := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ, ih, Matrix.fromBlocks_multiply]
    simp only [Matrix.mul_zero, Matrix.zero_mul, Matrix.mul_one, add_zero, ← pow_succ]

private lemma pow_succ_mul_aeval_fromBlocks_one_zero
    {ι K : Type*} [CommRing K] [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι K) (m : ℕ) (p : K[X]) :
    (fromBlocks A (1 : Matrix ι ι K) (0 : Matrix ι ι K) 0) ^ (m + 1) *
      aeval (fromBlocks A (1 : Matrix ι ι K) (0 : Matrix ι ι K) 0) p =
      fromBlocks (A ^ (m + 1) * aeval A p) (A ^ m * aeval A p) 0 0 := by
  let M' : Matrix (ι ⊕ ι) (ι ⊕ ι) K := fromBlocks A 1 0 0
  change M' ^ (m + 1) * aeval M' p =
    fromBlocks (A ^ (m + 1) * aeval A p) (A ^ m * aeval A p) 0 0
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add, Matrix.mul_add, hp, hq, Matrix.fromBlocks_add, map_add,
      Matrix.mul_add, Matrix.mul_add, add_zero]
  | monomial n a =>
    rw [aeval_monomial, aeval_monomial, ← Algebra.smul_def, ← Algebra.smul_def,
      Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_smul, ← pow_add,
      show m + 1 + n = m + n + 1 by omega, pow_succ_fromBlocks_one_zero A (m + n),
      Matrix.fromBlocks_smul, smul_zero, ← pow_add A (m + 1) n, ← pow_add A m n,
      show m + 1 + n = m + n + 1 by omega]

private lemma pow_add_two_fromBlocks_of_mul_eq_zero
    {ι α K : Type*} [CommRing K] [Fintype ι] [Fintype α] [DecidableEq ι] [DecidableEq α]
    (A : Matrix ι ι K) {B : Matrix ι α K} {C : Matrix α ι K} (hBC : B * C = 0) (j : ℕ) :
    (fromBlocks A B C 0) ^ (j + 2) =
      fromBlocks (A ^ (j + 2)) (A ^ (j + 1) * B) (C * A ^ (j + 1)) (C * A ^ j * B) := by
  induction j with
  | zero =>
    rw [sq, Matrix.fromBlocks_multiply]
    simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, hBC, pow_zero, pow_one,
      Matrix.mul_one, ← sq, zero_pow two_ne_zero]
  | succ j ih =>
    rw [pow_succ, ih, Matrix.fromBlocks_multiply]
    have hBC1 : A ^ (j + 1) * B * C = 0 := by rw [Matrix.mul_assoc, hBC, Matrix.mul_zero]
    have hBC2 : C * A ^ j * B * C = 0 := by rw [Matrix.mul_assoc, hBC, Matrix.mul_zero]
    simp only [Matrix.mul_zero, add_zero, hBC1, hBC2]
    congr 1
    rw [Matrix.mul_assoc, ← pow_succ]

private lemma pow_add_two_mul_aeval_fromBlocks_of_mul_eq_zero
    {ι α K : Type*} [CommRing K] [Fintype ι] [Fintype α] [DecidableEq ι] [DecidableEq α]
    (A : Matrix ι ι K) {B : Matrix ι α K} {C : Matrix α ι K} (hBC : B * C = 0)
    (m : ℕ) (p : K[X]) :
    (fromBlocks A B C 0) ^ (m + 2) * aeval (fromBlocks A B C 0) p =
      fromBlocks
        (A ^ (m + 2) * aeval A p)
        (A ^ (m + 1) * aeval A p * B)
        (C * (A ^ (m + 1) * aeval A p))
        (C * (A ^ m * aeval A p) * B) := by
  let M : Matrix (ι ⊕ α) (ι ⊕ α) K := fromBlocks A B C 0
  change M ^ (m + 2) * aeval M p = _
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add, Matrix.mul_add, hp, hq, Matrix.fromBlocks_add, map_add]
    simp only [Matrix.mul_add, Matrix.add_mul]
  | monomial n a =>
    rw [aeval_monomial, aeval_monomial, ← Algebra.smul_def, ← Algebra.smul_def,
      Matrix.mul_smul, ← pow_add, show m + 2 + n = (m + n) + 2 by omega,
      pow_add_two_fromBlocks_of_mul_eq_zero A hBC (m + n), Matrix.fromBlocks_smul]
    simp only [Matrix.mul_smul, Matrix.smul_mul, ← pow_add,
      show m + 2 + n = m + n + 2 by omega, show m + 1 + n = m + n + 1 by omega]

private lemma dvd_of_dvd_X_pow_mul_field
    {K : Type*} [Field K] {h g : K[X]} (hh0 : h.eval 0 ≠ 0) :
    ∀ n : ℕ, h ∣ X ^ n * g → h ∣ g := by
  intro n hdvd
  induction n with
  | zero => simpa only [pow_zero, one_mul] using hdvd
  | succ n ih =>
    apply ih
    obtain ⟨q, hq⟩ := hdvd
    have hX : (X : K[X]) ∣ h * q := ⟨X ^ n * g, by rw [← hq, pow_succ', mul_assoc]⟩
    rcases Polynomial.prime_X.dvd_or_dvd hX with hh | ⟨q', rfl⟩
    · exact absurd ((coeff_zero_eq_eval_zero h).symm.trans (Polynomial.X_dvd_iff.mp hh)) hh0
    · refine ⟨q', mul_left_cancel₀ Polynomial.X_ne_zero ?_⟩
      calc X * (X ^ n * g) = X ^ (n + 1) * g := by rw [← mul_assoc, ← pow_succ']
        _ = h * (X * q') := hq
        _ = X * (h * q') := by rw [mul_left_comm]

private lemma drazinIndex_fromBlocks_one_zero_le_one_of_isUnit
    {ι K : Type*} [CommRing K] [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι K} (hA : IsUnit A) :
    drazinIndex (fromBlocks A (1 : Matrix ι ι K) (0 : Matrix ι ι K) 0) ≤ 1 := by
  let Ainv : Matrix ι ι K := ↑hA.unit⁻¹
  have h1 : A * Ainv = 1 := Units.mul_inv hA.unit
  have h2 : Ainv * A = 1 := Units.inv_mul hA.unit
  let M' : Matrix (ι ⊕ ι) (ι ⊕ ι) K := fromBlocks A 1 0 0
  let Y : Matrix (ι ⊕ ι) (ι ⊕ ι) K := fromBlocks Ainv (Ainv ^ 2) 0 0
  have hMY : M' * Y = fromBlocks 1 Ainv 0 0 := by
    rw [Matrix.fromBlocks_multiply]
    simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, sq, ← Matrix.mul_assoc, h1,
      Matrix.one_mul]
  have hYM : Y * M' = fromBlocks 1 Ainv 0 0 := by
    rw [Matrix.fromBlocks_multiply]
    simp only [Matrix.mul_zero, Matrix.zero_mul, Matrix.mul_one, add_zero, h2]
  have hYMY : Y * M' * Y = Y := by
    rw [hYM, Matrix.fromBlocks_multiply]
    simp only [Matrix.one_mul, Matrix.mul_zero, Matrix.zero_mul, add_zero]; rfl
  have hMYM : M' ^ 1 * Y * M' = M' ^ 1 := by
    rw [pow_one, hMY, Matrix.fromBlocks_multiply]
    simp only [Matrix.one_mul, Matrix.mul_one, Matrix.mul_zero, Matrix.zero_mul, add_zero]; rfl
  exact IsDrazinInverseOf.drazinIndex_le ⟨hMY.trans hYM.symm, hYMY, hMYM⟩

end IndexHelpers

/-- **Drazin-index formula for orthogonal $D$-linked stars**: when `ι` is nonempty, `x i` and
`y i` are strictly nonzero, and `x i ⬝ᵥ y i = 0` for all `i`, the Drazin index of
`linkedStarsBlockMatrix A x y` equals `drazinIndex A + 2`. -/
theorem drazinIndex_linkedStarsBlockMatrix_eq_add_two
    {ι : Type*} {ρ : ι → Type*} {K : Type*}
    [Field K] [Fintype ι] [Nonempty ι] [DecidableEq ι]
    [∀ i, Fintype (ρ i)] [∀ i, DecidableEq (ρ i)]
    (A : Matrix ι ι K) {x y : ∀ i : ι, ρ i → K}
    (hx : ∀ i, IsStrictlyNonzero (x i))
    (hy : ∀ i, IsStrictlyNonzero (y i))
    (hxy : ∀ i, x i ⬝ᵥ y i = 0) :
    drazinIndex (linkedStarsBlockMatrix A x y) = drazinIndex A + 2 := by
  let M := linkedStarsBlockMatrix A x y
  let F := linkedStarsFactorL A y
  let G := linkedStarsFactorR x
  let B := linkedDiagRow x
  let C := linkedDiagCol y
  have hBC : B * C = 0 := by
    rw [linkedDiagRow_mul_linkedDiagCol]; ext i j; by_cases hij : i = j <;> simp [hij, hxy]
  have hFG : F * G = M := linkedStarsFactorL_mul_linkedStarsFactorR A x y
  have hGF : G * F = fromBlocks A 1 0 0 := by rw [linkedStarsFactorR_mul_linkedStarsFactorL, hBC]
  have hM_le : drazinIndex M ≤ drazinIndex (G * F) + 1 := by
    rw [← hFG]; exact drazinIndex_mul_le_succ_rect (Matrix.isDrazinInvertible_of_field (G * F))
  have hnot_grp : ¬ IsGroupInvertible M := by
    have hiff : IsGroupInvertible M ↔ ∀ i, x i ⬝ᵥ y i ≠ 0 :=
      (linkedStarsBlockMatrix_groupInvertible_tfae A hx hy).out 1 3
    rw [hiff]; intro hne; obtain ⟨i₀⟩ := ‹Nonempty ι›; exact hne i₀ (hxy i₀)
  rcases hidx : drazinIndex A with _ | k₀
  · have hA_unit : IsUnit A := (Matrix.drazinIndex_eq_zero_iff_isUnit_of_field A).mp hidx
    have hGF_le : drazinIndex (G * F) ≤ 1 := by
      rw [hGF]; exact drazinIndex_fromBlocks_one_zero_le_one_of_isUnit hA_unit
    have hM_le2 : drazinIndex M ≤ 2 := hM_le.trans (Nat.succ_le_succ hGF_le)
    have hM_not_le1 : ¬ drazinIndex M ≤ 1 :=
      mt (Matrix.isGroupInvertible_iff_drazinIndex_le_one_of_field M).mpr hnot_grp
    change drazinIndex M = 0 + 2; omega
  · set k := k₀ + 1
    set μ := minpoly K A
    set g := μ /ₘ X ^ k
    have hμ_ne : μ ≠ 0 := minpoly.ne_zero (Matrix.isIntegral A)
    have hfac : μ = X ^ k * g := by simpa only [hidx] using minpoly_eq_X_pow_mul_of_drazinIndex A
    have hg0 : g.eval 0 ≠ 0 := by
      dsimp only [g]; rw [← hidx, Matrix.drazinIndex_eq_minpoly_rootMultiplicity_zero A]
      simpa only [C_0, sub_zero] using eval_divByMonic_pow_rootMultiplicity_ne_zero (p := μ) 0 hμ_ne
    have hAk_g : A ^ k * aeval A g = 0 := by
      have h0 := minpoly.aeval K A
      rwa [show minpoly K A = X ^ k * g from hfac, map_mul, map_pow, aeval_X] at h0
    have hAk0_g : A ^ k₀ * aeval A g ≠ 0 := fun hzero ↦ by
      have hle := Matrix.drazinIndex_le_of_pow_mul_aeval_eq_zero hg0 hzero; omega
    have hGF_k1 : (G * F) ^ (k + 1) * aeval (G * F) g = 0 := by
      rw [hGF, pow_succ_mul_aeval_fromBlocks_one_zero, hAk_g,
        show A ^ (k + 1) * aeval A g = A * (A ^ k * aeval A g) by rw [pow_succ', Matrix.mul_assoc],
        hAk_g, Matrix.mul_zero]
      simp
    have hGF_k : (G * F) ^ k * aeval (G * F) g ≠ 0 := by
      rw [hGF]; change (fromBlocks A 1 0 0) ^ (k₀ + 1) * aeval (fromBlocks A 1 0 0) g ≠ 0
      rw [pow_succ_mul_aeval_fromBlocks_one_zero]
      exact fun hzero ↦ hAk0_g (congrArg Matrix.toBlocks₁₂ hzero)
    have hGF_idx : drazinIndex (G * F) = k + 1 :=
      Matrix.drazinIndex_eq_succ_of_pow_mul_aeval_eq_zero hg0 hGF_k1 hGF_k
    have hM_le2 : drazinIndex M ≤ k + 2 := by rw [hGF_idx] at hM_le; exact hM_le
    change drazinIndex M = k + 2
    refine le_antisymm hM_le2 ?_
    by_contra! hlt
    have hle : drazinIndex M ≤ k + 1 := Nat.lt_succ_iff.mp hlt
    set h := minpoly K M /ₘ X ^ drazinIndex M
    have hM_fac : minpoly K M = X ^ drazinIndex M * h := minpoly_eq_X_pow_mul_of_drazinIndex M
    have hh0 : h.eval 0 ≠ 0 := by
      dsimp only [h]; rw [Matrix.drazinIndex_eq_minpoly_rootMultiplicity_zero M]
      simpa only [C_0, sub_zero] using eval_divByMonic_pow_rootMultiplicity_ne_zero
        (p := minpoly K M) 0 (minpoly.ne_zero (Matrix.isIntegral M))
    have hmin_GF : minpoly K (G * F) ∣ X ^ (k + 1) * g :=
      minpoly.dvd K (G * F) (by simpa only [map_mul, map_pow, aeval_X] using hGF_k1)
    have hmin_M : minpoly K M ∣ X ^ (k + 2) * g := by
      have hd1 : minpoly K (F * G) ∣ X * minpoly K (G * F) := minpoly_mul_dvd_X_mul_minpoly F G
      rw [hFG] at hd1
      refine hd1.trans (dvd_trans (mul_dvd_mul_left X hmin_GF) ?_)
      rw [← mul_assoc, ← pow_succ']
    have hh_dvd_g : h ∣ g := dvd_of_dvd_X_pow_mul_field hh0 (k + 2)
      ((dvd_mul_left h (X ^ drazinIndex M)).trans (hM_fac ▸ hmin_M))
    have hmin_M_dvd : minpoly K M ∣ X ^ (k + 1) * g := by
      rw [hM_fac]; exact mul_dvd_mul (pow_dvd_pow X hle) hh_dvd_g
    have hM_ann : M ^ (k + 1) * aeval M g = 0 := by
      obtain ⟨q, hq⟩ := hmin_M_dvd
      have hzero : aeval M (X ^ (k + 1) * g) = 0 := by
        rw [hq, map_mul, minpoly.aeval, zero_mul]
      simpa only [map_mul, map_pow, aeval_X] using hzero
    have hM_block : (fromBlocks A B C 0) ^ (k₀ + 2) * aeval (fromBlocks A B C 0) g = 0 := by
      change (fromBlocks A B C 0) ^ (k + 1) * aeval (fromBlocks A B C 0) g = 0
      rwa [← linkedStarsBlockMatrix_def]
    rw [pow_add_two_mul_aeval_fromBlocks_of_mul_eq_zero A hBC k₀ g] at hM_block
    have h22 : C * (A ^ k₀ * aeval A g) * B = 0 := congrArg Matrix.toBlocks₂₂ hM_block
    obtain ⟨Bplus, hBplus⟩ := exists_right_inv_linkedDiagRow (fun i ↦ (hx i).ne_zero)
    obtain ⟨Cplus, hCplus⟩ := exists_left_inv_linkedDiagCol (fun i ↦ (hy i).ne_zero)
    have hkill : A ^ k₀ * aeval A g = 0 := by
      calc A ^ k₀ * aeval A g
          = (Cplus * C) * (A ^ k₀ * aeval A g) * (B * Bplus) := by
            rw [hCplus, hBplus, Matrix.one_mul, Matrix.mul_one]
        _ = Cplus * (C * (A ^ k₀ * aeval A g) * B) * Bplus := by simp only [Matrix.mul_assoc]
        _ = 0 := by rw [h22, Matrix.mul_zero, Matrix.zero_mul]
    exact hAk0_g hkill

end DrazinIndexOrthogonal

/-! ### 3. Non-vacuity benchmark witnesses over `ℚ` -/

section BenchmarkWitnesses

/-- Non-vacuity witness for group invertibility on `Fin 2 × Fin 2` over `ℚ` with a non-diagonal
base matrix `A` (`A 0 1 = 2 ≠ 0`). -/
theorem linkedStarsGroupInv_finTwo_witness :
    let A : Matrix (Fin 2) (Fin 2) ℚ :=
      Matrix.of fun i j ↦ if i = j then 1 else if i = 0 then 2 else 0
    let x : ∀ _ : Fin 2, Fin 2 → ℚ := fun i r ↦ if i = 0 then 1 else if r = 0 then 1 else -1
    let y : ∀ _ : Fin 2, Fin 2 → ℚ := fun i r ↦ if i = 0 then 1 else if r = 0 then 2 else 1
    A 0 1 ≠ 0 ∧ (∀ i, IsStrictlyNonzero (x i)) ∧ (∀ i, IsStrictlyNonzero (y i)) ∧
      (∀ i, x i ⬝ᵥ y i ≠ 0) ∧ IsGroupInvertible (linkedStarsBlockMatrix A x y) ∧
      drazinInverse (linkedStarsBlockMatrix A x y) = linkedStarsGroupInv A x y := by
  intro A x y
  have hx : ∀ i, IsStrictlyNonzero (x i) := fun i ↦
    isStrictlyNonzero_of_forall_ne_zero fun r ↦ by fin_cases i <;> fin_cases r <;> norm_num [x]
  have hy : ∀ i, IsStrictlyNonzero (y i) := fun i ↦
    isStrictlyNonzero_of_forall_ne_zero fun r ↦ by fin_cases i <;> fin_cases r <;> norm_num [y]
  have hxy : ∀ i, x i ⬝ᵥ y i ≠ 0 := fun i ↦ by
    fin_cases i <;> simp [dotProduct, Fin.sum_univ_two, x, y]; norm_num
  refine ⟨by norm_num [A], hx, hy, hxy, ?_,
    drazinInverse_linkedStarsBlockMatrix_of_forall_dotProduct_ne_zero hxy⟩
  exact (((linkedStarsBlockMatrix_groupInvertible_tfae A hx hy).out 3 1)).mp hxy

/-- Non-vacuity witness on `Fin 2 × Fin 2` over `ℚ` for `drazinIndex A = 0` (`A = 1`), yielding
`drazinIndex (linkedStarsBlockMatrix A x y) = 2`. -/
theorem linkedStarsDrazinIndex_finTwo_unit_witness :
    let A : Matrix (Fin 2) (Fin 2) ℚ := 1
    let x : ∀ _ : Fin 2, Fin 2 → ℚ := fun _ _ ↦ 1
    let y : ∀ _ : Fin 2, Fin 2 → ℚ := fun _ r ↦ if r = 0 then 1 else -1
    (∀ i, IsStrictlyNonzero (x i)) ∧
      (∀ i, IsStrictlyNonzero (y i)) ∧
      (∀ i, x i ⬝ᵥ y i = 0) ∧
      drazinIndex A = 0 ∧
      drazinIndex (linkedStarsBlockMatrix A x y) = 2 := by
  intro A x y
  have hx : ∀ i, IsStrictlyNonzero (x i) := fun i ↦
    isStrictlyNonzero_of_forall_ne_zero fun r ↦ by norm_num [x]
  have hy : ∀ i, IsStrictlyNonzero (y i) := fun i ↦
    isStrictlyNonzero_of_forall_ne_zero fun r ↦ by fin_cases r <;> norm_num [y]
  have hxy : ∀ i, x i ⬝ᵥ y i = 0 := fun i ↦ by simp [dotProduct, Fin.sum_univ_two, x, y]
  refine ⟨hx, hy, hxy, drazinIndex_one, ?_⟩
  rw [drazinIndex_linkedStarsBlockMatrix_eq_add_two A hx hy hxy, drazinIndex_one]

/-- Non-vacuity witness on `Fin 2 × Fin 2` over `ℚ` for `drazinIndex A = 1`
(`A = Matrix.diagonal ![1, 0]`), yielding `drazinIndex (linkedStarsBlockMatrix A x y) = 3`. -/
theorem linkedStarsDrazinIndex_finTwo_groupInv_witness :
    let A : Matrix (Fin 2) (Fin 2) ℚ := Matrix.diagonal ![1, 0]
    let x : ∀ _ : Fin 2, Fin 2 → ℚ := fun _ r ↦ if r = 0 then 1 else 2
    let y : ∀ _ : Fin 2, Fin 2 → ℚ := fun _ r ↦ if r = 0 then 2 else -1
    (∀ i, IsStrictlyNonzero (x i)) ∧
      (∀ i, IsStrictlyNonzero (y i)) ∧
      (∀ i, x i ⬝ᵥ y i = 0) ∧
      drazinIndex A = 1 ∧
      drazinIndex (linkedStarsBlockMatrix A x y) = 3 := by
  intro A x y
  have hx : ∀ i, IsStrictlyNonzero (x i) := fun i ↦
    isStrictlyNonzero_of_forall_ne_zero fun r ↦ by fin_cases r <;> norm_num [x]
  have hy : ∀ i, IsStrictlyNonzero (y i) := fun i ↦
    isStrictlyNonzero_of_forall_ne_zero fun r ↦ by fin_cases r <;> norm_num [y]
  have hxy : ∀ i, x i ⬝ᵥ y i = 0 := fun i ↦ by
    simp [dotProduct, Fin.sum_univ_two, x, y]
  have hidem : IsIdempotentElem A := by
    rw [IsIdempotentElem, show A = Matrix.diagonal ![1, 0] from rfl, Matrix.diagonal_mul_diagonal]
    ext i j; fin_cases i <;> fin_cases j <;> simp
  have hnot_u : ¬ IsUnit A := by
    rintro ⟨u, hu⟩
    have hmul : A * (↑u⁻¹ : Matrix (Fin 2) (Fin 2) ℚ) = 1 := by rw [← hu]; exact Units.mul_inv u
    have hent := congrFun (congrFun hmul 1) 1
    simp [A, Matrix.mul_apply] at hent
  have hidx : drazinIndex A = 1 :=
    le_antisymm ((Matrix.isGroupInvertible_iff_drazinIndex_le_one_of_field A).mp
      hidem.isGroupInvertible) ((Matrix.one_le_drazinIndex_iff_not_isUnit A).mpr hnot_u)
  refine ⟨hx, hy, hxy, hidx, ?_⟩
  rw [drazinIndex_linkedStarsBlockMatrix_eq_add_two A hx hy hxy, hidx]

/-- Non-vacuity witness on `Fin 2 × Fin 2` over `ℚ` for `drazinIndex A = 2`
(`A = Matrix.of fun i j : Fin 2 ↦ if i = 0 ∧ j = 1 then 1 else 0`), yielding
`drazinIndex (linkedStarsBlockMatrix A x y) = 4`. -/
theorem linkedStarsDrazinIndex_finTwo_indexTwo_witness :
    let A : Matrix (Fin 2) (Fin 2) ℚ :=
      Matrix.of fun i j : Fin 2 ↦ if i = 0 ∧ j = 1 then 1 else 0
    let x : ∀ _ : Fin 2, Fin 2 → ℚ := fun i _ ↦ if i = 0 then 1 else 2
    let y : ∀ _ : Fin 2, Fin 2 → ℚ := fun i r ↦ if r = 0 then (if i = 0 then 1 else 3) else
      (if i = 0 then -1 else -3)
    (∀ i, IsStrictlyNonzero (x i)) ∧
      (∀ i, IsStrictlyNonzero (y i)) ∧
      (∀ i, x i ⬝ᵥ y i = 0) ∧
      drazinIndex A = 2 ∧
      drazinIndex (linkedStarsBlockMatrix A x y) = 4 := by
  intro A x y
  have hx : ∀ i, IsStrictlyNonzero (x i) := fun i ↦
    isStrictlyNonzero_of_forall_ne_zero fun r ↦ by fin_cases i <;> norm_num [x]
  have hy : ∀ i, IsStrictlyNonzero (y i) := fun i ↦
    isStrictlyNonzero_of_forall_ne_zero fun r ↦ by fin_cases i <;> fin_cases r <;> norm_num [y]
  have hxy : ∀ i, x i ⬝ᵥ y i = 0 := fun i ↦ by
    fin_cases i <;> simp [dotProduct, Fin.sum_univ_two, x, y]
  have hsq : A ^ 2 = 0 := by
    rw [sq]; ext i j; fin_cases i <;> fin_cases j <;> simp [A, Matrix.mul_apply]
  have hle2 : drazinIndex A ≤ 2 := (IsDrazinInverseOf.zero_of_pow_eq_zero hsq).drazinIndex_le
  have hnot_le1 : ¬ drazinIndex A ≤ 1 := by
    intro hle1
    rcases (Matrix.isGroupInvertible_iff_drazinIndex_le_one_of_field A).mpr hle1 with ⟨X, hX⟩
    have hA2X : A ^ 2 * X = A := by simpa only [pow_one] using hX.pow_succ_mul_eq_pow le_rfl
    rw [hsq, Matrix.zero_mul] at hA2X
    have hent := congrFun (congrFun hA2X.symm 0) 1
    simp [A] at hent
  have hidx : drazinIndex A = 2 := le_antisymm hle2 (by omega)
  refine ⟨hx, hy, hxy, hidx, ?_⟩
  rw [drazinIndex_linkedStarsBlockMatrix_eq_add_two A hx hy hxy, hidx]

end BenchmarkWitnesses

end Papers.arxiv_2510_23529
