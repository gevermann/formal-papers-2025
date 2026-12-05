module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Anjali, Akhil Prakash, Amita, and
Neeraj Kumar Tomar, "Idempotent & Nilpotent Operators and Matrices in Bicomplex Space",
arXiv:2509.00784 (v1, 2025-08-31), The Mathematics Education, Vol. LIX, No. 2, June 2025,
doi:10.5281/zenodo.17051736, https://arxiv.org/abs/2509.00784.
Original paper copyright (c) 2025 Anjali, Akhil Prakash, Amita, and Neeraj Kumar Tomar,
licensed under Creative Commons Attribution 4.0 International (CC BY 4.0)
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors or
licensor is implied. See README.md. -/

public import Papers.arxiv_2509_00784.Defs

/-!
# Preliminaries on Bicomplex Coordinates, Idempotents, and Matrices

This module formalizes the first part of Section 2 ("Preliminaries and Notations") of Anjali,
Akhil Prakash, Amita, and Neeraj Kumar Tomar, *"Idempotent & Nilpotent Operators and Matrices in
Bicomplex Space"* (`arXiv:2509.00784v1`), covering bicomplex coordinates, the 4-element idempotent
classification, the proof that $\mathbb{C}_2$ is not a field, and bicomplex matrix decompositions.

## Main declarations

- `Papers.arxiv_2509_00784.eq_complexPart_sum`, `Papers.arxiv_2509_00784.complexPart_unique`,
  `Papers.arxiv_2509_00784.eq_realPart_sum`, `Papers.arxiv_2509_00784.realPart_unique`:
  uniqueness and reconstruction for complex 2-component and real 4-component coordinates.
- `Papers.arxiv_2509_00784.idem_decomp`, `Papers.arxiv_2509_00784.idem_decomp_unique`,
  `Papers.arxiv_2509_00784.eq_idem_complexPart_sum`,
  `Papers.arxiv_2509_00784.isIdempotentElem_bicomplex_iff`,
  `Papers.arxiv_2509_00784.setOf_isIdempotentElem_bicomplex`,
  `Papers.arxiv_2509_00784.not_isField_bicomplex`, `idem₁_ne_zero`, `idem₂_ne_zero`,
  `idem₁_ne_one`, `idem₂_ne_one`, `idem₁_ne_idem₂`:
  idempotent representation, distinctness/nontriviality of $e_1, e_2$, 4-element idempotent
  classification, and non-field proof.
- `Papers.arxiv_2509_00784.finrank_bicomplexMatrix`,
  `Papers.arxiv_2509_00784.idemMatrix_matrixMinus_matrixPlus`,
  `Papers.arxiv_2509_00784.matrix_idem_decomp_unique`,
  `Papers.arxiv_2509_00784.matrixIdemEquiv`,
  `Papers.arxiv_2509_00784.sqMatrixIdemAlgEquiv`:
  bicomplex matrix decomposition $A = e_1 A^- + e_2 A^+$ and linear/algebra equivalences.

## Source correspondence

- `\label{section12}`, `\label{eq0}`: `eq_realPart_sum`, `realPart_unique`, `eq_complexPart_sum`,
  `complexPart_unique`, `idem₁_eq_half`, `idem₂_eq_half`, `idem₁_ne_zero`, `idem₂_ne_zero`,
  `idem₁_ne_one`, `idem₂_ne_one`, `idem₁_ne_idem₂`, `isIdempotentElem_bicomplex_iff`,
  `setOf_isIdempotentElem_bicomplex`, `not_isField_bicomplex`, `idem₁_pow`, `idem₂_pow`,
  `idem_decomp`, `idem_decomp_unique`, `bicomplex_eq_iff`, `idemMinus_eq_sub`, `idemPlus_eq_add`,
  `eq_idem_complexPart_sum`.
- `\label{matrix def}`: `finrank_bicomplexMatrix`, `idemMatrix_apply`,
  `idemMatrix_matrixMinus_matrixPlus`, `matrix_idem_decomp_unique`, `matrixIdemEquiv`,
  `sqMatrixIdemAlgEquiv`.
- `\label{equality matrix}`, `\label{equal}`: `matrix_eq_iff`, `idemMatrix_eq_iff`,
  `matrix_mul_eq_idemMatrix`, `idemMatrix_mul`, `matrix_add_eq_idemMatrix`, `idemMatrix_add`,
  `matrix_bicomplex_smul_eq`, `matrix_bicomplex_smul_eq_idemMatrix`, `idemMatrix_pow`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2509_00784

open scoped Papers.arxiv_2509_00784

/-! ### 1. Bicomplex units, real and complex coordinates, and idempotent representation -/

private lemma algebraMap_complex_eq_real_add_unit₁ (z : ℂ) :
    algebraMap ℂ (Multicomplex ℝ 2) z =
      algebraMap ℝ (Multicomplex ℝ 2) z.re + unit₁ * algebraMap ℝ (Multicomplex ℝ 2) z.im := by
  conv_lhs => rw [← Complex.re_add_im z]
  rw [map_add, map_mul, algebraMap_complex_I, mul_comm unit₁]; rfl

private lemma reSucc_unit₁ : unit₁.reSucc = Multicomplex.unit ℝ 1 0 := by
  change (Multicomplex.unit ℝ 2 (0 : Fin 1).castSucc).reSucc = _
  rw [Multicomplex.unit_castSucc, Multicomplex.reSucc_stepHom]

private lemma imSucc_unit₁ : unit₁.imSucc = 0 := by
  change (Multicomplex.unit ℝ 2 (0 : Fin 1).castSucc).imSucc = _
  rw [Multicomplex.unit_castSucc, Multicomplex.imSucc_stepHom]

private lemma reSucc_unit₂ : unit₂.reSucc = 0 := by
  change (Multicomplex.unit ℝ 2 (Fin.last 1)).reSucc = _
  rw [Multicomplex.unit_last, Multicomplex.reSucc_omegaSucc]

private lemma imSucc_unit₂ : unit₂.imSucc = 1 := by
  change (Multicomplex.unit ℝ 2 (Fin.last 1)).imSucc = _
  rw [Multicomplex.unit_last, Multicomplex.imSucc_omegaSucc]

private lemma reSucc_algebraMap_complex (z : ℂ) :
    (algebraMap ℂ (Multicomplex ℝ 2) z).reSucc = Multicomplex.equivComplex.symm z := by
  apply Multicomplex.equivComplex.injective
  rw [AlgEquiv.apply_symm_apply, algebraMap_complex_eq_real_add_unit₁]
  simp only [Multicomplex.reSucc_mul, reSucc_unit₁, imSucc_unit₁, Multicomplex.reSucc_algebraMap,
    Multicomplex.imSucc_algebraMap, zero_mul, sub_zero, map_add, map_mul,
    Multicomplex.equivComplex_unit, AlgEquiv.commutes, mul_comm Complex.I]
  exact Complex.re_add_im z

private lemma imSucc_algebraMap_complex (z : ℂ) :
    (algebraMap ℂ (Multicomplex ℝ 2) z).imSucc = 0 := by
  rw [algebraMap_complex_eq_real_add_unit₁]
  simp only [map_add, Multicomplex.imSucc_mul, reSucc_unit₁, imSucc_unit₁,
    Multicomplex.reSucc_algebraMap, Multicomplex.imSucc_algebraMap, mul_zero, zero_mul, add_zero]

@[simp] theorem complexPart₁_algebraMap (z : ℂ) :
    complexPart₁ (algebraMap ℂ (Multicomplex ℝ 2) z) = z := by
  rw [complexPart₁_def, reSucc_algebraMap_complex, AlgEquiv.apply_symm_apply]

@[simp] theorem complexPart₂_algebraMap (z : ℂ) :
    complexPart₂ (algebraMap ℂ (Multicomplex ℝ 2) z) = 0 := by
  rw [complexPart₂_def, imSucc_algebraMap_complex, map_zero]

@[simp] theorem complexPart₁_add (ξ η : Multicomplex ℝ 2) :
    complexPart₁ (ξ + η) = complexPart₁ ξ + complexPart₁ η := by
  rw [complexPart₁_def, Multicomplex.reSucc_add, map_add, ← complexPart₁_def, ← complexPart₁_def]

@[simp] theorem complexPart₂_add (ξ η : Multicomplex ℝ 2) :
    complexPart₂ (ξ + η) = complexPart₂ ξ + complexPart₂ η := by
  rw [complexPart₂_def, Multicomplex.imSucc_add, map_add, ← complexPart₂_def, ← complexPart₂_def]

@[simp] theorem complexPart₁_unit₂_mul_algebraMap (z : ℂ) :
    complexPart₁ (unit₂ * algebraMap ℂ (Multicomplex ℝ 2) z) = 0 := by
  rw [complexPart₁_def, Multicomplex.reSucc_mul, reSucc_unit₂, imSucc_unit₂,
    imSucc_algebraMap_complex, zero_mul, mul_zero, sub_zero, map_zero]

@[simp] theorem complexPart₂_unit₂_mul_algebraMap (z : ℂ) :
    complexPart₂ (unit₂ * algebraMap ℂ (Multicomplex ℝ 2) z) = z := by
  rw [complexPart₂_def, Multicomplex.imSucc_mul, reSucc_unit₂, imSucc_unit₂,
    reSucc_algebraMap_complex, imSucc_algebraMap_complex, zero_mul, one_mul, zero_add,
    AlgEquiv.apply_symm_apply]

/-- Complex 2-component decomposition $\xi = z_1 + i_2 z_2$ of a bicomplex number. -/
theorem eq_complexPart_sum (ξ : Multicomplex ℝ 2) :
    ξ = algebraMap ℂ (Multicomplex ℝ 2) (complexPart₁ ξ) +
      unit₂ * algebraMap ℂ (Multicomplex ℝ 2) (complexPart₂ ξ) := by
  apply Multicomplex.succ_ext
  · rw [Multicomplex.reSucc_add, Multicomplex.reSucc_mul, reSucc_algebraMap_complex,
      imSucc_algebraMap_complex, reSucc_unit₂, imSucc_unit₂, zero_mul, mul_zero, sub_zero,
      add_zero, complexPart₁_def, AlgEquiv.symm_apply_apply]
  · rw [Multicomplex.imSucc_add, Multicomplex.imSucc_mul, reSucc_algebraMap_complex,
      imSucc_algebraMap_complex, reSucc_unit₂, imSucc_unit₂, zero_mul, one_mul, zero_add,
      zero_add, complexPart₂_def, AlgEquiv.symm_apply_apply]

/-- Uniqueness of the complex 2-component coordinates $z_1, z_2 \in \mathbb{C}$. -/
theorem complexPart_unique {ξ : Multicomplex ℝ 2} {z₁ z₂ : ℂ} :
    algebraMap ℂ (Multicomplex ℝ 2) z₁ + unit₂ * algebraMap ℂ (Multicomplex ℝ 2) z₂ = ξ ↔
      z₁ = complexPart₁ ξ ∧ z₂ = complexPart₂ ξ := by
  refine ⟨fun h ↦ ?_, fun ⟨h₁, h₂⟩ ↦ h₁ ▸ h₂ ▸ (eq_complexPart_sum ξ).symm⟩
  have h₁ := congrArg complexPart₁ h; have h₂ := congrArg complexPart₂ h
  simp only [complexPart₁_add, complexPart₁_algebraMap, complexPart₁_unit₂_mul_algebraMap,
    add_zero, complexPart₂_add, complexPart₂_algebraMap, complexPart₂_unit₂_mul_algebraMap,
    zero_add] at h₁ h₂
  exact ⟨h₁, h₂⟩

/-- Real 4-component decomposition $\xi = u_1 + i_1 u_2 + i_2 u_3 + i_1 i_2 u_4$. -/
theorem eq_realPart_sum (ξ : Multicomplex ℝ 2) :
    ξ = algebraMap ℝ (Multicomplex ℝ 2) (realPart₁ ξ) +
      unit₁ * algebraMap ℝ (Multicomplex ℝ 2) (realPart₂ ξ) +
      unit₂ * algebraMap ℝ (Multicomplex ℝ 2) (realPart₃ ξ) +
      unit₁ * unit₂ * algebraMap ℝ (Multicomplex ℝ 2) (realPart₄ ξ) := by
  conv_lhs => rw [eq_complexPart_sum ξ]
  rw [algebraMap_complex_eq_real_add_unit₁, algebraMap_complex_eq_real_add_unit₁,
    ← realPart₁_def, ← realPart₂_def, ← realPart₃_def, ← realPart₄_def]; ring

/-- Uniqueness of the real 4-component coordinates $u_1, u_2, u_3, u_4 \in \mathbb{R}$. -/
theorem realPart_unique {ξ : Multicomplex ℝ 2} {u₁ u₂ u₃ u₄ : ℝ} :
    algebraMap ℝ (Multicomplex ℝ 2) u₁ + unit₁ * algebraMap ℝ (Multicomplex ℝ 2) u₂ +
        unit₂ * algebraMap ℝ (Multicomplex ℝ 2) u₃ +
        unit₁ * unit₂ * algebraMap ℝ (Multicomplex ℝ 2) u₄ = ξ ↔
      u₁ = realPart₁ ξ ∧ u₂ = realPart₂ ξ ∧ u₃ = realPart₃ ξ ∧ u₄ = realPart₄ ξ := by
  let z₁ : ℂ := ⟨u₁, u₂⟩; let z₂ : ℂ := ⟨u₃, u₄⟩
  have hsum : algebraMap ℝ (Multicomplex ℝ 2) u₁ + unit₁ * algebraMap ℝ (Multicomplex ℝ 2) u₂ +
      unit₂ * algebraMap ℝ (Multicomplex ℝ 2) u₃ +
      unit₁ * unit₂ * algebraMap ℝ (Multicomplex ℝ 2) u₄ =
      algebraMap ℂ (Multicomplex ℝ 2) z₁ + unit₂ * algebraMap ℂ (Multicomplex ℝ 2) z₂ := by
    rw [algebraMap_complex_eq_real_add_unit₁ z₁, algebraMap_complex_eq_real_add_unit₁ z₂]
    dsimp [z₁, z₂]; ring
  rw [hsum, complexPart_unique, Complex.ext_iff, Complex.ext_iff, realPart₁_def, realPart₂_def,
    realPart₃_def, realPart₄_def]; dsimp [z₁, z₂]; tauto

/-- Explicit formula $e_1 = \frac{1}{2}(1 + i_1 i_2)$. -/
theorem idem₁_eq_half : idem₁ = (2 : ℝ)⁻¹ • (1 + unit₁ * unit₂) := by
  rw [idem₁_def, ← Multicomplex.finTwoPowEquiv_inl_zero 0, Multicomplex.canonIdem_succ_inl,
    Multicomplex.canonIdem_zero, map_one, one_mul, Multicomplex.stdGamma_def, invOf_eq_inv]; rfl

/-- Explicit formula $e_2 = \frac{1}{2}(1 - i_1 i_2)$. -/
theorem idem₂_eq_half : idem₂ = (2 : ℝ)⁻¹ • (1 - unit₁ * unit₂) := by
  have hsum : (2 : ℝ)⁻¹ • (1 + unit₁ * unit₂) + (2 : ℝ)⁻¹ • (1 - unit₁ * unit₂) =
      (1 : Multicomplex ℝ 2) := by
    rw [← smul_add, add_add_sub_cancel, ← two_smul ℝ, smul_smul,
      inv_mul_cancel₀ (by norm_num), one_smul]
  rw [← one_sub_idem₁, idem₁_eq_half]; exact sub_eq_of_eq_add' hsum.symm

/-- The idempotent $e_1$ is nonzero. -/
theorem idem₁_ne_zero : idem₁ ≠ 0 := by
  rw [idem₁_def]; exact Multicomplex.canonIdem_ne_zero 1 0

/-- The idempotent $e_2$ is nonzero. -/
theorem idem₂_ne_zero : idem₂ ≠ 0 := by
  rw [idem₂_def]; exact Multicomplex.canonIdem_ne_zero 1 1

/-- The idempotent $e_1$ is not equal to $1$. -/
theorem idem₁_ne_one : idem₁ ≠ 1 := fun h ↦ idem₂_ne_zero (by rw [← one_sub_idem₁, h, sub_self])

/-- The idempotent $e_2$ is not equal to $1$. -/
theorem idem₂_ne_one : idem₂ ≠ 1 := fun h ↦ idem₁_ne_zero (by rw [← one_sub_idem₂, h, sub_self])

/-- The nontrivial idempotents $e_1$ and $e_2$ are distinct. -/
theorem idem₁_ne_idem₂ : idem₁ ≠ idem₂ := by
  rw [idem₁_def, idem₂_def]; exact (Multicomplex.canonIdem_injective (R := ℝ) 1).ne (by decide)

/-- Every positive integer power of $e_1$ equals $e_1$. -/
theorem idem₁_pow {n : ℕ} (hn : n ≠ 0) : idem₁ ^ n = idem₁ := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn; exact isIdempotentElem_idem₁.pow_succ_eq k

/-- Every positive integer power of $e_2$ equals $e_2$. -/
theorem idem₂_pow {n : ℕ} (hn : n ≠ 0) : idem₂ ^ n = idem₂ := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn; exact isIdempotentElem_idem₂.pow_succ_eq k

/-- Idempotent representation $\xi = \xi^- e_1 + \xi^+ e_2$ of a bicomplex number. -/
theorem idem_decomp (ξ : Multicomplex ℝ 2) : ξ = idemMinus ξ • idem₁ + idemPlus ξ • idem₂ := by
  simpa [Fin.sum_univ_two, idemMinus_def, idemPlus_def, idem₁_def, idem₂_def] using
    Multicomplex.canonIdem_repr 1 ξ

/-- Uniqueness of the idempotent decomposition $\xi = z_1 e_1 + z_2 e_2$ over $\mathbb{C}$. -/
theorem idem_decomp_unique {ξ : Multicomplex ℝ 2} {z₁ z₂ : ℂ} :
    z₁ • idem₁ + z₂ • idem₂ = ξ ↔ z₁ = idemMinus ξ ∧ z₂ = idemPlus ξ := by
  refine ⟨fun h ↦ ?_, fun ⟨h₁, h₂⟩ ↦ h₁ ▸ h₂ ▸ (idem_decomp ξ).symm⟩
  have h₁ := congrArg idemMinus h; have h₂ := congrArg idemPlus h
  simp only [map_add, map_smul, idemMinus_idem₁, idemMinus_idem₂, idemPlus_idem₁, idemPlus_idem₂,
    smul_eq_mul, mul_one, mul_zero, add_zero, zero_add] at h₁ h₂
  exact ⟨h₁, h₂⟩

/-- Equality criterion via idempotent components:
$\xi = \eta \iff \xi^- = \eta^- \land \xi^+ = \eta^+$. -/
theorem bicomplex_eq_iff {ξ η : Multicomplex ℝ 2} :
    ξ = η ↔ idemMinus ξ = idemMinus η ∧ idemPlus ξ = idemPlus η := by
  refine ⟨fun h ↦ ⟨congrArg idemMinus h, congrArg idemPlus h⟩, fun ⟨h₁, h₂⟩ ↦ ?_⟩
  rw [idem_decomp ξ, idem_decomp η, h₁, h₂]

private lemma unit₂_eq_idem_combination : (-Complex.I) • idem₁ + Complex.I • idem₂ = unit₂ := by
  have hsmul (x : Multicomplex ℝ 2) : Complex.I • x = unit₁ * x := by
    rw [Algebra.smul_def, algebraMap_complex_I]
  rw [neg_smul, hsmul, hsmul, idem₁_eq_half, idem₂_eq_half, mul_smul_comm, mul_smul_comm,
    ← smul_neg, ← smul_add]
  have hcalc : -(unit₁ * (1 + unit₁ * unit₂)) + unit₁ * (1 - unit₁ * unit₂) = (2 : ℝ) • unit₂ := by
    calc
      -(unit₁ * (1 + unit₁ * unit₂)) + unit₁ * (1 - unit₁ * unit₂)
          = -(unit₁ * unit₁) * (unit₂ + unit₂) := by ring
      _ = (2 : ℝ) • unit₂ := by rw [unit₁_mul_unit₁, neg_neg, one_mul, two_smul]
  rw [hcalc, smul_smul, inv_mul_cancel₀ (by norm_num), one_smul]

/-- Formula $\xi^- = z_1 - i_1 z_2$ expressing `idemMinus` via `complexPart₁` and `complexPart₂`. -/
theorem idemMinus_eq_sub (ξ : Multicomplex ℝ 2) :
    idemMinus ξ = complexPart₁ ξ - Complex.I * complexPart₂ ξ := by
  have hu : idemMinus unit₂ = -Complex.I :=
    (idem_decomp_unique.mp unit₂_eq_idem_combination).1.symm
  conv_lhs => rw [eq_complexPart_sum ξ]
  simp only [map_add, map_mul, AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply, hu,
    neg_mul, sub_eq_add_neg]

/-- Formula $\xi^+ = z_1 + i_1 z_2$ expressing `idemPlus` via `complexPart₁` and `complexPart₂`. -/
theorem idemPlus_eq_add (ξ : Multicomplex ℝ 2) :
    idemPlus ξ = complexPart₁ ξ + Complex.I * complexPart₂ ξ := by
  have hu : idemPlus unit₂ = Complex.I :=
    (idem_decomp_unique.mp unit₂_eq_idem_combination).2.symm
  conv_lhs => rw [eq_complexPart_sum ξ]
  simp only [map_add, map_mul, AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply, hu]

/-- Idempotent representation $\xi = (z_1 - i_1 z_2) e_1 + (z_1 + i_1 z_2) e_2$ in terms of the
complex coordinates $z_1, z_2$. -/
theorem eq_idem_complexPart_sum (ξ : Multicomplex ℝ 2) :
    ξ = (complexPart₁ ξ - Complex.I * complexPart₂ ξ) • idem₁ +
      (complexPart₁ ξ + Complex.I * complexPart₂ ξ) • idem₂ := by
  rw [← idemMinus_eq_sub, ← idemPlus_eq_add, ← idem_decomp]

/-- Exhaustive classification of idempotent elements in `Multicomplex ℝ 2`. -/
theorem isIdempotentElem_bicomplex_iff {ξ : Multicomplex ℝ 2} :
    IsIdempotentElem ξ ↔ ξ = 0 ∨ ξ = 1 ∨ ξ = idem₁ ∨ ξ = idem₂ := by
  constructor
  · intro h
    rcases IsIdempotentElem.iff_eq_zero_or_one.mp (h.map idemMinus) with h₁ | h₁ <;>
      rcases IsIdempotentElem.iff_eq_zero_or_one.mp (h.map idemPlus) with h₂ | h₂
    · exact Or.inl (by rw [idem_decomp ξ, h₁, h₂, zero_smul, zero_smul, add_zero])
    · exact Or.inr (Or.inr (Or.inr (by rw [idem_decomp ξ, h₁, h₂, zero_smul, one_smul, zero_add])))
    · exact Or.inr (Or.inr (Or.inl (by rw [idem_decomp ξ, h₁, h₂, one_smul, zero_smul, add_zero])))
    · exact Or.inr (Or.inl (by rw [idem_decomp ξ, h₁, h₂, one_smul, one_smul, idem₁_add_idem₂]))
  · rintro (rfl | rfl | rfl | rfl)
    exacts [IsIdempotentElem.zero, IsIdempotentElem.one, isIdempotentElem_idem₁,
      isIdempotentElem_idem₂]

/-- Set equality `{ξ : Multicomplex ℝ 2 | IsIdempotentElem ξ} = {0, 1, idem₁, idem₂}`. -/
theorem setOf_isIdempotentElem_bicomplex :
    {ξ : Multicomplex ℝ 2 | IsIdempotentElem ξ} = {0, 1, idem₁, idem₂} := by
  ext ξ; change IsIdempotentElem ξ ↔ ξ ∈ ({0, 1, idem₁, idem₂} : Set (Multicomplex ℝ 2))
  simp only [isIdempotentElem_bicomplex_iff, Set.mem_insert_iff, Set.mem_singleton_iff]

/-- `Multicomplex ℝ 2` is not a field since $e_1 e_2 = 0$ with $e_1, e_2 \ne 0$. -/
theorem not_isField_bicomplex : ¬ IsField (Multicomplex ℝ 2) := by
  intro hf; obtain ⟨u, hu⟩ := hf.mul_inv_cancel idem₁_ne_zero
  exact idem₂_ne_zero <| calc
    idem₂ = (idem₁ * u) * idem₂ := by rw [hu, one_mul]
    _ = u * (idem₁ * idem₂) := by ring
    _ = 0 := by rw [idem₁_mul_idem₂, mul_zero]

/-! ### 2. Bicomplex matrices $\mathbb{C}_2^{m \times n}$ and idempotent matrix decomposition -/

/-- Complex dimension of $m \times n$ bicomplex matrices: `finrank = 2 * m * n`. -/
theorem finrank_bicomplexMatrix (m n : ℕ) :
    Module.finrank ℂ (Matrix (Fin m) (Fin n) (Multicomplex ℝ 2)) = 2 * m * n := by
  rw [Module.finrank_matrix, Fintype.card_fin, Fintype.card_fin,
    show Module.finrank ℂ (Multicomplex ℝ 2) = 2 from Multicomplex.finrank_complex_eq_two_pow 1]
  ring

section MatrixDecomp

variable {m n : ℕ}

theorem idemMatrix_apply (A₁ A₂ : Matrix (Fin m) (Fin n) ℂ) (i : Fin m) (j : Fin n) :
    idemMatrix A₁ A₂ i j = A₁ i j • idem₁ + A₂ i j • idem₂ := by
  simp only [idemMatrix_def, Matrix.add_apply, Matrix.smul_apply, embedComplexMatrix_apply,
    smul_eq_mul, Algebra.smul_def]; ring

@[simp] theorem matrixMinus_idemMatrix (A₁ A₂ : Matrix (Fin m) (Fin n) ℂ) :
    matrixMinus (idemMatrix A₁ A₂) = A₁ := Matrix.ext fun i j ↦ by simp [idemMatrix_apply]

@[simp] theorem matrixPlus_idemMatrix (A₁ A₂ : Matrix (Fin m) (Fin n) ℂ) :
    matrixPlus (idemMatrix A₁ A₂) = A₂ := Matrix.ext fun i j ↦ by simp [idemMatrix_apply]

/-- Reconstruction of any bicomplex matrix $A$ from its idempotent components $A^-$ and $A^+$. -/
@[simp] theorem idemMatrix_matrixMinus_matrixPlus (A : Matrix (Fin m) (Fin n) (Multicomplex ℝ 2)) :
    idemMatrix (matrixMinus A) (matrixPlus A) = A :=
  Matrix.ext fun i j ↦ by rw [idemMatrix_apply, matrixMinus_apply, matrixPlus_apply, ← idem_decomp]

/-- Uniqueness of the matrix idempotent decomposition $A = e_1 A_1 + e_2 A_2$. -/
theorem matrix_idem_decomp_unique {A : Matrix (Fin m) (Fin n) (Multicomplex ℝ 2)}
    {A₁ A₂ : Matrix (Fin m) (Fin n) ℂ} :
    idemMatrix A₁ A₂ = A ↔ A₁ = matrixMinus A ∧ A₂ = matrixPlus A :=
  ⟨fun h ↦ h ▸ ⟨(matrixMinus_idemMatrix A₁ A₂).symm, (matrixPlus_idemMatrix A₁ A₂).symm⟩,
    fun ⟨h₁, h₂⟩ ↦ h₁ ▸ h₂ ▸ idemMatrix_matrixMinus_matrixPlus A⟩

@[simp] theorem idemMatrix_zero_zero : idemMatrix (0 : Matrix (Fin m) (Fin n) ℂ) 0 = 0 :=
  Matrix.ext fun i j ↦ by simp [idemMatrix_apply]

/-- Equality criterion for bicomplex matrices: $A = B \iff A^- = B^- \land A^+ = B^+$. -/
theorem matrix_eq_iff {A B : Matrix (Fin m) (Fin n) (Multicomplex ℝ 2)} :
    A = B ↔ matrixMinus A = matrixMinus B ∧ matrixPlus A = matrixPlus B := by
  refine ⟨fun h ↦ ⟨congrArg matrixMinus h, congrArg matrixPlus h⟩, fun ⟨h₁, h₂⟩ ↦ ?_⟩
  rw [← idemMatrix_matrixMinus_matrixPlus A, ← idemMatrix_matrixMinus_matrixPlus B, h₁, h₂]

/-- Equality of `idemMatrix` expressions reduces to componentwise equality. -/
@[simp] theorem idemMatrix_eq_iff {A₁ A₂ B₁ B₂ : Matrix (Fin m) (Fin n) ℂ} :
    idemMatrix A₁ A₂ = idemMatrix B₁ B₂ ↔ A₁ = B₁ ∧ A₂ = B₂ := by
  rw [matrix_eq_iff, matrixMinus_idemMatrix, matrixMinus_idemMatrix, matrixPlus_idemMatrix,
    matrixPlus_idemMatrix]

@[simp] theorem idemMatrix_eq_zero_iff {A₁ A₂ : Matrix (Fin m) (Fin n) ℂ} :
    idemMatrix A₁ A₂ = 0 ↔ A₁ = 0 ∧ A₂ = 0 := by rw [← idemMatrix_zero_zero, idemMatrix_eq_iff]

/-- Idempotent decomposition of a sum: $A + B = e_1 (A^- + B^-) + e_2 (A^+ + B^+)$. -/
theorem matrix_add_eq_idemMatrix (A B : Matrix (Fin m) (Fin n) (Multicomplex ℝ 2)) :
    A + B = idemMatrix (matrixMinus A + matrixMinus B) (matrixPlus A + matrixPlus B) := by
  rw [← map_add, ← map_add, idemMatrix_matrixMinus_matrixPlus]

/-- Componentwise addition of `idemMatrix`. -/
theorem idemMatrix_add (A₁ A₂ B₁ B₂ : Matrix (Fin m) (Fin n) ℂ) :
    idemMatrix A₁ A₂ + idemMatrix B₁ B₂ = idemMatrix (A₁ + B₁) (A₂ + B₂) := by
  rw [matrix_eq_iff]; simp

/-- Componentwise subtraction of `idemMatrix`. -/
theorem idemMatrix_sub (A₁ A₂ B₁ B₂ : Matrix (Fin m) (Fin n) ℂ) :
    idemMatrix A₁ A₂ - idemMatrix B₁ B₂ = idemMatrix (A₁ - B₁) (A₂ - B₂) := by
  rw [matrix_eq_iff]; simp

/-- Componentwise negation of `idemMatrix`. -/
theorem idemMatrix_neg (A₁ A₂ : Matrix (Fin m) (Fin n) ℂ) :
    -idemMatrix A₁ A₂ = idemMatrix (-A₁) (-A₂) := by rw [matrix_eq_iff]; simp

/-- Componentwise complex scalar multiplication of `idemMatrix`. -/
theorem idemMatrix_smul (c : ℂ) (A₁ A₂ : Matrix (Fin m) (Fin n) ℂ) :
    c • idemMatrix A₁ A₂ = idemMatrix (c • A₁) (c • A₂) := by rw [matrix_eq_iff]; simp

@[simp] theorem matrixMinus_bicomplex_smul (ξ : Multicomplex ℝ 2)
    (A : Matrix (Fin m) (Fin n) (Multicomplex ℝ 2)) :
    matrixMinus (ξ • A) = idemMinus ξ • matrixMinus A := Matrix.ext fun i j ↦ by simp

@[simp] theorem matrixPlus_bicomplex_smul (ξ : Multicomplex ℝ 2)
    (A : Matrix (Fin m) (Fin n) (Multicomplex ℝ 2)) :
    matrixPlus (ξ • A) = idemPlus ξ • matrixPlus A := Matrix.ext fun i j ↦ by simp

/-- Idempotent decomposition of bicomplex scalar-matrix multiplication:
$\xi A = e_1 (\xi A^-) + e_2 (\xi A^+)$. -/
theorem matrix_bicomplex_smul_eq (ξ : Multicomplex ℝ 2)
    (A : Matrix (Fin m) (Fin n) (Multicomplex ℝ 2)) :
    ξ • A = idem₁ • (ξ • embedComplexMatrix (matrixMinus A)) +
      idem₂ • (ξ • embedComplexMatrix (matrixPlus A)) := by
  conv_lhs => rw [← idemMatrix_matrixMinus_matrixPlus A, idemMatrix_def]
  rw [smul_add, smul_comm ξ idem₁, smul_comm ξ idem₂]

/-- Componentwise idempotent form of bicomplex scalar-matrix multiplication:
$\xi A = e_1 (\xi^- A^-) + e_2 (\xi^+ A^+)$. -/
theorem matrix_bicomplex_smul_eq_idemMatrix (ξ : Multicomplex ℝ 2)
    (A : Matrix (Fin m) (Fin n) (Multicomplex ℝ 2)) :
    ξ • A = idemMatrix (idemMinus ξ • matrixMinus A) (idemPlus ξ • matrixPlus A) := by
  rw [← matrixMinus_bicomplex_smul, ← matrixPlus_bicomplex_smul,
    idemMatrix_matrixMinus_matrixPlus]

/-- Multiplying a bicomplex matrix by $e_1$ isolates $A^-$: $e_1 A = e_1 A^- + e_2 \cdot 0$. -/
theorem idem₁_smul_matrix (A : Matrix (Fin m) (Fin n) (Multicomplex ℝ 2)) :
    idem₁ • A = idemMatrix (matrixMinus A) 0 := by
  rw [matrix_bicomplex_smul_eq_idemMatrix, idemMinus_idem₁, idemPlus_idem₁, one_smul, zero_smul]

/-- Multiplying a bicomplex matrix by $e_2$ isolates $A^+$: $e_2 A = e_1 \cdot 0 + e_2 A^+$. -/
theorem idem₂_smul_matrix (A : Matrix (Fin m) (Fin n) (Multicomplex ℝ 2)) :
    idem₂ • A = idemMatrix 0 (matrixPlus A) := by
  rw [matrix_bicomplex_smul_eq_idemMatrix, idemMinus_idem₂, idemPlus_idem₂, zero_smul, one_smul]

/-- Combining two bicomplex matrices via $e_1 A + e_2 B$ yields $e_1 A^- + e_2 B^+$. -/
theorem idem₁_smul_add_idem₂_smul_matrix (A B : Matrix (Fin m) (Fin n) (Multicomplex ℝ 2)) :
    idem₁ • A + idem₂ • B = idemMatrix (matrixMinus A) (matrixPlus B) := by
  rw [idem₁_smul_matrix, idem₂_smul_matrix, idemMatrix_add, add_zero, zero_add]

end MatrixDecomp

/-- `ℂ`-linear equivalence $\mathbb{C}_2^{m \times n} \simeq (\mathbb{C}^{m \times n})^2$. -/
noncomputable def matrixIdemEquiv (m n : ℕ) :
    Matrix (Fin m) (Fin n) (Multicomplex ℝ 2) ≃ₗ[ℂ]
      Matrix (Fin m) (Fin n) ℂ × Matrix (Fin m) (Fin n) ℂ where
  toFun A := (matrixMinus A, matrixPlus A)
  invFun p := idemMatrix p.1 p.2
  left_inv A := idemMatrix_matrixMinus_matrixPlus A
  right_inv p := Prod.ext (matrixMinus_idemMatrix p.1 p.2) (matrixPlus_idemMatrix p.1 p.2)
  map_add' A B := Prod.ext (map_add matrixMinus A B) (map_add matrixPlus A B)
  map_smul' c A := Prod.ext (map_smul matrixMinus c A) (map_smul matrixPlus c A)

section MatrixMul

variable {m n p : ℕ}

@[simp] theorem matrixIdemEquiv_apply (A : Matrix (Fin m) (Fin n) (Multicomplex ℝ 2)) :
    matrixIdemEquiv m n A = (matrixMinus A, matrixPlus A) := by rfl

@[simp] theorem matrixIdemEquiv_symm_apply
    (q : Matrix (Fin m) (Fin n) ℂ × Matrix (Fin m) (Fin n) ℂ) :
    (matrixIdemEquiv m n).symm q = idemMatrix q.1 q.2 := by rfl

@[simp] theorem idemMatrix_one_one : idemMatrix (1 : Matrix (Fin n) (Fin n) ℂ) 1 = 1 :=
  Matrix.ext fun i j ↦ by by_cases h : i = j <;> simp [idemMatrix_apply, Matrix.one_apply, h]

@[simp] theorem matrixMinus_one :
    matrixMinus (1 : Matrix (Fin n) (Fin n) (Multicomplex ℝ 2)) = 1 := by
  rw [← idemMatrix_one_one, matrixMinus_idemMatrix]

@[simp] theorem matrixPlus_one :
    matrixPlus (1 : Matrix (Fin n) (Fin n) (Multicomplex ℝ 2)) = 1 := by
  rw [← idemMatrix_one_one, matrixPlus_idemMatrix]

@[simp] theorem matrixMinus_mul (A : Matrix (Fin m) (Fin n) (Multicomplex ℝ 2))
    (B : Matrix (Fin n) (Fin p) (Multicomplex ℝ 2)) :
    matrixMinus (A * B) = matrixMinus A * matrixMinus B :=
  Matrix.ext fun i k ↦ by simp [Matrix.mul_apply]

@[simp] theorem matrixPlus_mul (A : Matrix (Fin m) (Fin n) (Multicomplex ℝ 2))
    (B : Matrix (Fin n) (Fin p) (Multicomplex ℝ 2)) :
    matrixPlus (A * B) = matrixPlus A * matrixPlus B :=
  Matrix.ext fun i k ↦ by simp [Matrix.mul_apply]

/-- Idempotent decomposition of a product: $A B = e_1 (A^- B^-) + e_2 (A^+ B^+)$. -/
theorem matrix_mul_eq_idemMatrix (A : Matrix (Fin m) (Fin n) (Multicomplex ℝ 2))
    (B : Matrix (Fin n) (Fin p) (Multicomplex ℝ 2)) :
    A * B = idemMatrix (matrixMinus A * matrixMinus B) (matrixPlus A * matrixPlus B) := by
  rw [← matrixMinus_mul, ← matrixPlus_mul, idemMatrix_matrixMinus_matrixPlus]

/-- Componentwise multiplication `(e₁ A₁ + e₂ A₂)(e₁ B₁ + e₂ B₂) = e₁ (A₁ B₁) + e₂ (A₂ B₂)`. -/
theorem idemMatrix_mul (A₁ A₂ : Matrix (Fin m) (Fin n) ℂ) (B₁ B₂ : Matrix (Fin n) (Fin p) ℂ) :
    idemMatrix A₁ A₂ * idemMatrix B₁ B₂ = idemMatrix (A₁ * B₁) (A₂ * B₂) := by
  rw [matrix_mul_eq_idemMatrix, matrixMinus_idemMatrix, matrixMinus_idemMatrix,
    matrixPlus_idemMatrix, matrixPlus_idemMatrix]

@[simp] theorem matrixMinus_pow (A : Matrix (Fin n) (Fin n) (Multicomplex ℝ 2)) (k : ℕ) :
    matrixMinus (A ^ k) = matrixMinus A ^ k := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, matrixMinus_mul, ih, pow_succ]

@[simp] theorem matrixPlus_pow (A : Matrix (Fin n) (Fin n) (Multicomplex ℝ 2)) (k : ℕ) :
    matrixPlus (A ^ k) = matrixPlus A ^ k := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, matrixPlus_mul, ih, pow_succ]

/-- Componentwise power law `(e₁ A₁ + e₂ A₂) ^ k = e₁ A₁ ^ k + e₂ A₂ ^ k` for square matrices. -/
theorem idemMatrix_pow (A₁ A₂ : Matrix (Fin n) (Fin n) ℂ) (k : ℕ) :
    idemMatrix A₁ A₂ ^ k = idemMatrix (A₁ ^ k) (A₂ ^ k) := by rw [matrix_eq_iff]; simp

end MatrixMul

/-- `ℂ`-algebra equivalence $\mathbb{C}_2^{n \times n} \simeq (\mathbb{C}^{n \times n})^2$. -/
noncomputable def sqMatrixIdemAlgEquiv (n : ℕ) :
    Matrix (Fin n) (Fin n) (Multicomplex ℝ 2) ≃ₐ[ℂ]
      Matrix (Fin n) (Fin n) ℂ × Matrix (Fin n) (Fin n) ℂ where
  __ := matrixIdemEquiv n n
  map_mul' A B := Prod.ext (matrixMinus_mul A B) (matrixPlus_mul A B)
  commutes' c := by
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one]
    change matrixIdemEquiv n n (c • 1) = c • 1
    rw [map_smul, matrixIdemEquiv_apply, matrixMinus_one, matrixPlus_one]
    rfl

@[simp] theorem sqMatrixIdemAlgEquiv_apply {n : ℕ}
    (A : Matrix (Fin n) (Fin n) (Multicomplex ℝ 2)) :
    sqMatrixIdemAlgEquiv n A = (matrixMinus A, matrixPlus A) := by rfl

@[simp] theorem sqMatrixIdemAlgEquiv_symm_apply {n : ℕ}
    (p : Matrix (Fin n) (Fin n) ℂ × Matrix (Fin n) (Fin n) ℂ) :
    (sqMatrixIdemAlgEquiv n).symm p = idemMatrix p.1 p.2 := by rfl

end Papers.arxiv_2509_00784
