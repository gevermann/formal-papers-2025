module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Messaoud Guesba, Ismail Lakehal, Sid Ahmed
   Ould Ahmed Mahmoud, "Structural properties of 2-C-normal operators", arXiv:2510.06883,
   https://arxiv.org/abs/2510.06883. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2510_06883/README.md.
-/

public import Papers.arxiv_2510_06883.Basic
import TauCeti.Analysis.InnerProductSpace.Adjoint

/-!
# Algebraic Structure and Unitary Equivalences of $2$-$C$-Normal Operators

This module formalizes the first part of Section 2 structural results of `arXiv:2510.06883`
(*Structural properties of $2$-$C$-normal operators*) on complex Hilbert spaces:

1. **Invertibility and unitaries (`TH2`, Proposition 2.14)**: $2$-$C$-normality of $S^{-1}$ for
   invertible $2$-$C$-normal operators (`isTwoCNormalWith_ringInverse`), and $2$-$C$-normality of
   unitary operators and their powers (`isTwoCNormalWith_of_mem_unitary`,
   `isTwoCNormalWith_pow_of_mem_unitary`).
2. **Unitary conjugation transformations (`TH3`, Proposition 2.16)**: equivalence between
   $2$-$C_1$-normality of $S$ (with $C_1 = U^* C U$) and $2$-$C$-normality of $U S U^*$
   (`isTwoCNormalWith_unitary_conj_iff`, `isTwoCNormalWith_unitaryConj_iff`), and power variants
   (`isTwoCNormalWith_pow_unitary_conj_iff`, `isTwoCNormalWith_pow_unitary_conj_pow_iff`).
3. **$2$-normality and scalar-unitary criteria (`TH4`, `TH5`, `Pro1`)**: equivalence with
   $2$-normality when $CSC = S$ (`isTwoCNormalWith_iff_isTwoNormal_of_conjOp_eq`), $C$-normality
   and $2$-$C$-normality when $S^* = S^{-1}$ (`isCNormal_of_adjoint_eq_ringInverse`), and
   characterizations when $S^* = \lambda S^{-1}$ (`isTwoCNormalWith_of_adjoint_eq_smul_ringInverse`,
   `isCNormal_iff_conj_eq_of_adjoint_eq_smul_ringInverse`).

## Main declarations

- `Papers.arxiv_2510_06883.isTwoCNormalWith_ringInverse`,
  `Papers.arxiv_2510_06883.isTwoCNormal_ringInverse`.
- `Papers.arxiv_2510_06883.isTwoCNormalWith_of_mem_unitary`,
  `Papers.arxiv_2510_06883.isTwoCNormal_of_mem_unitary`,
  `Papers.arxiv_2510_06883.isTwoCNormalWith_pow_of_mem_unitary`,
  `Papers.arxiv_2510_06883.isTwoCNormal_pow_of_mem_unitary`.
- `Papers.arxiv_2510_06883.isConjugation_unitaryConj`,
  `Papers.arxiv_2510_06883.conjConjugation_unitary_symm_apply`,
  `Papers.arxiv_2510_06883.isTwoCNormalWith_unitary_conj_iff`,
  `Papers.arxiv_2510_06883.isTwoCNormalWith_unitaryConj_iff`,
  `Papers.arxiv_2510_06883.isTwoCNormal_unitary_conj_iff`,
  `Papers.arxiv_2510_06883.isTwoCNormalWith_pow_unitary_conj_iff`,
  `Papers.arxiv_2510_06883.isTwoCNormalWith_pow_unitary_conj_pow_iff`.
- `Papers.arxiv_2510_06883.isTwoCNormalWith_iff_isTwoNormal_of_conjOp_eq`,
  `Papers.arxiv_2510_06883.isTwoCNormalWith_of_adjoint_eq_ringInverse`,
  `Papers.arxiv_2510_06883.isCNormal_of_adjoint_eq_ringInverse`,
  `Papers.arxiv_2510_06883.isTwoCNormalWith_of_adjoint_eq_smul_ringInverse`,
  `Papers.arxiv_2510_06883.isCNormal_iff_conj_eq_of_adjoint_eq_smul_ringInverse`,
  `Papers.arxiv_2510_06883.isCNormal_iff_mem_range_ofReal_of_adjoint_eq_smul_ringInverse`.

## Source correspondence

- `example.tex` (`arXiv:2510.06883`), Section 2:
  - Theorem 2.13 (`\label{TH2}`, L620–640): `isTwoCNormalWith_ringInverse`,
    `isTwoCNormal_ringInverse`.
  - Proposition 2.14 (L642–677): `isTwoCNormalWith_of_mem_unitary`, `isTwoCNormal_of_mem_unitary`,
    `isTwoCNormalWith_pow_of_mem_unitary`, `isTwoCNormal_pow_of_mem_unitary`.
  - Theorem 2.15 (`\label{TH3}`, L679–705): `isConjugation_unitaryConj`,
    `isTwoCNormalWith_unitary_conj_iff`, `isTwoCNormal_unitary_conj_iff`.
  - Proposition 2.16 (L707–730): `isTwoCNormalWith_pow_unitary_conj_iff`,
    `isTwoCNormalWith_pow_unitary_conj_pow_iff`.
  - Theorem 2.18 (`\label{TH4}`, L878–909): `isTwoCNormalWith_iff_isTwoNormal_of_conjOp_eq`.
  - Theorem 2.20 (`\label{TH5}`, L954–982): `isTwoCNormalWith_of_adjoint_eq_ringInverse`,
    `isCNormal_of_adjoint_eq_ringInverse`.
  - Proposition 2.21 (`\label{Pro1}`, L984–1043):
    `isTwoCNormalWith_of_adjoint_eq_smul_ringInverse`,
    `isCNormal_iff_conj_eq_of_adjoint_eq_smul_ringInverse`,
    `isCNormal_iff_mem_range_ofReal_of_adjoint_eq_smul_ringInverse`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2510_06883

open InnerProductSpace ContinuousLinearMap PaperLib.InnerProductSpace PaperLib.ContinuousLinearMap
open PaperLib.LinearIsometryEquiv

section Structure

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-! ### Auxiliary operator-conjugation and unitary identities -/

omit [CompleteSpace H] in
private theorem conjOp_smul (C : H ≃ₗᵢ⋆[ℂ] H) (α : ℂ) (A : H →L[ℂ] H) :
    conjOp C (α • A) = (starRingEnd ℂ α) • conjOp C A := by
  ext x
  simp [map_smulₛₗ]

private theorem adjoint_conjOp {C : H ≃ₗᵢ⋆[ℂ] H} (hC : IsConjugation C) (A : H →L[ℂ] H) :
    (conjOp C A).adjoint = conjOp C A.adjoint := by
  refine ((eq_adjoint_iff _ _).mpr fun x y ↦ ?_).symm
  change ⟪C (A.adjoint (C x)), y⟫_ℂ = ⟪x, C (A (C y))⟫_ℂ
  rw [hC.inner_left, adjoint_inner_right]
  conv_lhs => rw [← inner_conjLinearIsometryEquiv C (C x) (A (C y)), hC.apply_apply]

omit [CompleteSpace H] in
private theorem isUnit_conjOp {C : H ≃ₗᵢ⋆[ℂ] H} (hC : IsConjugation C) {A : H →L[ℂ] H}
    (hA : IsUnit A) : IsUnit (conjOp C A) := by
  obtain ⟨u, rfl⟩ := hA
  refine ⟨⟨conjOp C (u : H →L[ℂ] H), conjOp C (↑u⁻¹ : H →L[ℂ] H), ?_, ?_⟩, rfl⟩
  · rw [← hC.conjOp_mul, Units.mul_inv, hC.conjOp_one]
  · rw [← hC.conjOp_mul, Units.inv_mul, hC.conjOp_one]

omit [CompleteSpace H] in
private theorem ringInverse_conjOp {C : H ≃ₗᵢ⋆[ℂ] H} (hC : IsConjugation C) {A : H →L[ℂ] H}
    (hA : IsUnit A) : Ring.inverse (conjOp C A) = conjOp C (Ring.inverse A) := by
  have hU : IsUnit (conjOp C A) := isUnit_conjOp hC hA
  calc
    Ring.inverse (conjOp C A)
      = Ring.inverse (conjOp C A) * conjOp C 1 := by rw [hC.conjOp_one, mul_one]
    _ = Ring.inverse (conjOp C A) * (conjOp C A * conjOp C (Ring.inverse A)) := by
        rw [← hC.conjOp_mul, Ring.mul_inverse_cancel A hA]
    _ = conjOp C (Ring.inverse A) := by
        rw [← mul_assoc, Ring.inverse_mul_cancel (conjOp C A) hU, one_mul]

private theorem adjoint_mul (A B : H →L[ℂ] H) :
    (A * B).adjoint = B.adjoint * A.adjoint := by
  rw [mul_def, adjoint_comp, ← mul_def]

private theorem adjoint_pow_eq (A : H →L[ℂ] H) (n : ℕ) : (A ^ n).adjoint = A.adjoint ^ n := by
  simp [← ContinuousLinearMap.star_eq_adjoint, star_pow]

private theorem unitary_adjoint_mul {U : H →L[ℂ] H} (hU : U ∈ unitary (H →L[ℂ] H)) :
    U.adjoint * U = 1 := by
  simpa only [star_eq_adjoint] using Unitary.star_mul_self_of_mem hU

private theorem unitary_mul_adjoint {U : H →L[ℂ] H} (hU : U ∈ unitary (H →L[ℂ] H)) :
    U * U.adjoint = 1 := by
  simpa only [star_eq_adjoint] using Unitary.mul_star_self_of_mem hU

/-! ### Inverses and unitary operators -/

/-- If `S` is invertible and $2$-$C$-normal with respect to a conjugation `C`, then its inverse
`Ring.inverse S` is also $2$-$C$-normal with respect to `C`. -/
theorem isTwoCNormalWith_ringInverse {C : H ≃ₗᵢ⋆[ℂ] H} (hC : IsConjugation C)
    {S : H →L[ℂ] H} (hUnit : IsUnit S) (hS : IsTwoCNormalWith C S) :
    IsTwoCNormalWith C (Ring.inverse S) := by
  rw [isTwoCNormalWith_iff_conjOp_mul_adjoint hC] at hS ⊢
  have hAdjUnit : IsUnit S.adjoint := isUnit_adjoint_iff.mpr hUnit
  have h1 : IsUnit (conjOp C (S * S.adjoint)) := isUnit_conjOp hC (hUnit.mul hAdjUnit)
  have h2 : IsUnit (conjOp C (S.adjoint * S)) := isUnit_conjOp hC (hAdjUnit.mul hUnit)
  have hinv := congrArg Ring.inverse hS
  rw [Ring.inverse_mul (Or.inl h1), Ring.inverse_mul (Or.inr h2),
    ringInverse_conjOp hC (hUnit.mul hAdjUnit), ringInverse_conjOp hC (hAdjUnit.mul hUnit),
    Ring.inverse_mul (Or.inl hUnit), Ring.inverse_mul (Or.inr hUnit),
    ringInverse_adjoint] at hinv
  exact hinv.symm

/-- If `S` is invertible and $2$-$C$-normal, then `Ring.inverse S` is also $2$-$C$-normal. -/
theorem isTwoCNormal_ringInverse {S : H →L[ℂ] H} (hUnit : IsUnit S) (hS : IsTwoCNormal S) :
    IsTwoCNormal (Ring.inverse S) := by
  obtain ⟨C, hC, hCS⟩ := hS
  exact ⟨C, hC, isTwoCNormalWith_ringInverse hC hUnit hCS⟩

/-- Every unitary operator is $2$-$C$-normal with respect to every conjugation `C`. -/
theorem isTwoCNormalWith_of_mem_unitary {C : H ≃ₗᵢ⋆[ℂ] H} (hC : IsConjugation C)
    {U : H →L[ℂ] H} (hU : U ∈ unitary (H →L[ℂ] H)) : IsTwoCNormalWith C U := by
  rw [isTwoCNormalWith_iff_conjOp_mul_adjoint hC]
  rw [unitary_mul_adjoint hU, unitary_adjoint_mul hU, hC.conjOp_one, one_mul, mul_one]

/-- Every unitary operator is $2$-$C$-normal. -/
theorem isTwoCNormal_of_mem_unitary {U : H →L[ℂ] H} (hU : U ∈ unitary (H →L[ℂ] H)) :
    IsTwoCNormal U := by
  obtain ⟨w, b, -⟩ := exists_hilbertBasis ℂ H
  let C : H ≃ₗᵢ⋆[ℂ] H := conjConjugation b.repr.symm (l2CoordConj w)
  have hC : IsConjugation C := (isConjugation_l2CoordConj w).conjConjugation
  exact ⟨C, hC, isTwoCNormalWith_of_mem_unitary hC hU⟩

/-- Every nonnegative integer power `U ^ n` of a unitary operator is $2$-$C$-normal with respect to
every conjugation `C`. -/
theorem isTwoCNormalWith_pow_of_mem_unitary {C : H ≃ₗᵢ⋆[ℂ] H} (hC : IsConjugation C)
    {U : H →L[ℂ] H} (hU : U ∈ unitary (H →L[ℂ] H)) (n : ℕ) : IsTwoCNormalWith C (U ^ n) :=
  isTwoCNormalWith_of_mem_unitary hC (Submonoid.pow_mem (unitary (H →L[ℂ] H)) hU n)

/-- Every nonnegative integer power `U ^ n` of a unitary operator is $2$-$C$-normal. -/
theorem isTwoCNormal_pow_of_mem_unitary {U : H →L[ℂ] H} (hU : U ∈ unitary (H →L[ℂ] H)) (n : ℕ) :
    IsTwoCNormal (U ^ n) :=
  isTwoCNormal_of_mem_unitary (Submonoid.pow_mem (unitary (H →L[ℂ] H)) hU n)

/-! ### Unitary conjugation transformations -/

/-- Conjugating a conjugation `C` by a unitary operator `U` produces the conjugation
`U^* C U`. -/
theorem isConjugation_unitaryConj {U : H →L[ℂ] H} (hU : U ∈ unitary (H →L[ℂ] H))
    {C : H ≃ₗᵢ⋆[ℂ] H} (hC : IsConjugation C) :
    IsConjugation (conjConjugation (Unitary.linearIsometryEquiv ⟨U, hU⟩).symm C) :=
  hC.conjConjugation

/-- Pointwise evaluation of the unitary-conjugated conjugation `U^* C U`. -/
theorem conjConjugation_unitary_symm_apply {U : H →L[ℂ] H} (hU : U ∈ unitary (H →L[ℂ] H))
    (C : H ≃ₗᵢ⋆[ℂ] H) (x : H) :
    conjConjugation (Unitary.linearIsometryEquiv ⟨U, hU⟩).symm C x = U.adjoint (C (U x)) := by
  let e := Unitary.linearIsometryEquiv ⟨U, hU⟩
  have he : (e : H →L[ℂ] H) = U := rfl
  have he_symm : (e.symm : H →L[ℂ] H) = U.adjoint := by
    rw [← LinearIsometryEquiv.adjoint_eq_symm, he]
  change (e.symm : H →L[ℂ] H) (C ((e : H →L[ℂ] H) x)) = U.adjoint (C (U x))
  rw [he, he_symm]

private theorem conjOp_unitary_conjConjugation {U : H →L[ℂ] H} (hU : U ∈ unitary (H →L[ℂ] H))
    (C : H ≃ₗᵢ⋆[ℂ] H) (A : H →L[ℂ] H) :
    U * conjOp (conjConjugation (Unitary.linearIsometryEquiv ⟨U, hU⟩).symm C) A * U.adjoint =
      conjOp C (U * A * U.adjoint) := by
  ext x
  simp only [mul_apply_eq_comp, conjOp_apply, conjConjugation_unitary_symm_apply hU]
  have h2 (y : H) : U (U.adjoint y) = y := by
    simpa only [mul_apply_eq_comp, one_apply_eq_self] using
      DFunLike.congr_fun (unitary_mul_adjoint hU) y
  rw [h2, h2]

/-- For a unitary operator `U` and conjugation `C`, `S` is $2$-$C_1$-normal (with `C_1 = U^* C U`)
if and only if `U * S * U.adjoint` is $2$-$C$-normal. -/
theorem isTwoCNormalWith_unitary_conj_iff {C : H ≃ₗᵢ⋆[ℂ] H} (hC : IsConjugation C)
    {U : H →L[ℂ] H} (hU : U ∈ unitary (H →L[ℂ] H)) (S : H →L[ℂ] H) :
    IsTwoCNormalWith (conjConjugation (Unitary.linearIsometryEquiv ⟨U, hU⟩).symm C) S ↔
      IsTwoCNormalWith C (U * S * U.adjoint) := by
  let C₁ := conjConjugation (Unitary.linearIsometryEquiv ⟨U, hU⟩).symm C
  have hC₁ : IsConjugation C₁ := hC.conjConjugation
  rw [isTwoCNormalWith_iff_conjOp_mul_adjoint hC₁, isTwoCNormalWith_iff_conjOp_mul_adjoint hC]
  have hUU : U.adjoint * U = 1 := unitary_adjoint_mul hU
  have hadj : (U * S * U.adjoint).adjoint = U * S.adjoint * U.adjoint := by
    rw [adjoint_mul, adjoint_mul, adjoint_adjoint, mul_assoc]
  have hprod1 :
      (U * S * U.adjoint) * (U * S * U.adjoint).adjoint = U * (S * S.adjoint) * U.adjoint := by
    rw [hadj]
    calc
      U * S * U.adjoint * (U * S.adjoint * U.adjoint)
        = U * S * (U.adjoint * U) * S.adjoint * U.adjoint := by simp only [mul_assoc]
      _ = U * (S * S.adjoint) * U.adjoint := by rw [hUU, mul_one]; simp only [mul_assoc]
  have hprod2 :
      (U * S * U.adjoint).adjoint * (U * S * U.adjoint) = U * (S.adjoint * S) * U.adjoint := by
    rw [hadj]
    calc
      U * S.adjoint * U.adjoint * (U * S * U.adjoint)
        = U * S.adjoint * (U.adjoint * U) * S * U.adjoint := by simp only [mul_assoc]
      _ = U * (S.adjoint * S) * U.adjoint := by rw [hUU, mul_one]; simp only [mul_assoc]
  have hLHS :
      conjOp C ((U * S * U.adjoint) * (U * S * U.adjoint).adjoint) * (U * S * U.adjoint).adjoint =
        U * (conjOp C₁ (S * S.adjoint) * S.adjoint) * U.adjoint := by
    rw [hprod1, ← conjOp_unitary_conjConjugation hU C (S * S.adjoint), hadj]
    calc
      U * conjOp C₁ (S * S.adjoint) * U.adjoint * (U * S.adjoint * U.adjoint)
        = U * conjOp C₁ (S * S.adjoint) * (U.adjoint * U) * S.adjoint * U.adjoint := by
          simp only [mul_assoc]
      _ = U * (conjOp C₁ (S * S.adjoint) * S.adjoint) * U.adjoint := by
          rw [hUU, mul_one]; simp only [mul_assoc]
  have hRHS :
      (U * S * U.adjoint).adjoint * conjOp C ((U * S * U.adjoint).adjoint * (U * S * U.adjoint)) =
        U * (S.adjoint * conjOp C₁ (S.adjoint * S)) * U.adjoint := by
    rw [hprod2, ← conjOp_unitary_conjConjugation hU C (S.adjoint * S), hadj]
    calc
      U * S.adjoint * U.adjoint * (U * conjOp C₁ (S.adjoint * S) * U.adjoint)
        = U * S.adjoint * (U.adjoint * U) * conjOp C₁ (S.adjoint * S) * U.adjoint := by
          simp only [mul_assoc]
      _ = U * (S.adjoint * conjOp C₁ (S.adjoint * S)) * U.adjoint := by
          rw [hUU, mul_one]; simp only [mul_assoc]
  rw [hLHS, hRHS]
  constructor
  · intro h
    rw [h]
  · intro h
    calc
      conjOp C₁ (S * S.adjoint) * S.adjoint
        = (U.adjoint * U) * (conjOp C₁ (S * S.adjoint) * S.adjoint) * (U.adjoint * U) := by
          rw [hUU, one_mul, mul_one]
      _ = U.adjoint * (U * (conjOp C₁ (S * S.adjoint) * S.adjoint) * U.adjoint) * U := by
          simp only [mul_assoc]
      _ = U.adjoint * (U * (S.adjoint * conjOp C₁ (S.adjoint * S)) * U.adjoint) * U := by
          rw [h]
      _ = (U.adjoint * U) * (S.adjoint * conjOp C₁ (S.adjoint * S)) * (U.adjoint * U) := by
          simp only [mul_assoc]
      _ = S.adjoint * conjOp C₁ (S.adjoint * S) := by
          rw [hUU, one_mul, mul_one]

/-- Unitary-equivalence version of `isTwoCNormalWith_unitary_conj_iff` phrased using
`LinearIsometryEquiv` and `unitaryConj`. -/
theorem isTwoCNormalWith_unitaryConj_iff {U : H ≃ₗᵢ[ℂ] H} {C : H ≃ₗᵢ⋆[ℂ] H}
    (hC : IsConjugation C) (S : H →L[ℂ] H) :
    IsTwoCNormalWith (conjConjugation U.symm C) S ↔ IsTwoCNormalWith C (unitaryConj U S) := by
  let u := Unitary.linearIsometryEquiv.symm U
  have hu : (u : H →L[ℂ] H) ∈ unitary (H →L[ℂ] H) := u.property
  have hUeq : (u : H →L[ℂ] H) = (U : H →L[ℂ] H) := rfl
  have hUadj : (u : H →L[ℂ] H).adjoint = (U.symm : H →L[ℂ] H) := by
    rw [hUeq, LinearIsometryEquiv.adjoint_eq_symm]
  have hconj : (u : H →L[ℂ] H) * S * (u : H →L[ℂ] H).adjoint = unitaryConj U S := by
    rw [hUadj, hUeq]
    ext x
    simp [mul_apply_eq_comp, unitaryConj_apply]
  have hsymm : Unitary.linearIsometryEquiv ⟨(u : H →L[ℂ] H), hu⟩ = U :=
    Unitary.linearIsometryEquiv.apply_symm_apply U
  rw [← hconj]
  simpa only [hsymm] using isTwoCNormalWith_unitary_conj_iff hC hu S

/-- `IsTwoCNormal` is invariant under unitary conjugation `U * S * U.adjoint`. -/
theorem isTwoCNormal_unitary_conj_iff {U : H →L[ℂ] H} (hU : U ∈ unitary (H →L[ℂ] H))
    (S : H →L[ℂ] H) : IsTwoCNormal (U * S * U.adjoint) ↔ IsTwoCNormal S := by
  constructor
  · rintro ⟨C, hC, hCS⟩
    refine ⟨conjConjugation (Unitary.linearIsometryEquiv ⟨U, hU⟩).symm C,
      hC.conjConjugation, ?_⟩
    exact (isTwoCNormalWith_unitary_conj_iff hC hU S).mpr hCS
  · rintro ⟨C, hC, hCS⟩
    let e := Unitary.linearIsometryEquiv ⟨U, hU⟩
    refine ⟨conjConjugation e C, hC.conjConjugation, ?_⟩
    have hinv : conjConjugation e.symm (conjConjugation e C) = C := by
      ext x
      simp [conjConjugation_apply]
    rw [← isTwoCNormalWith_unitary_conj_iff hC.conjConjugation hU S, hinv]
    exact hCS

/-- Power unitary-conjugation equivalence for $2$-$C$-normality: for unitary `U` and `n : ℕ`,
`U ^ n * S * U.adjoint ^ n` is $2$-$C$-normal if and only if `S` is
$2$-`((U^*)^n C U^n)`-normal. -/
theorem isTwoCNormalWith_pow_unitary_conj_iff {C : H ≃ₗᵢ⋆[ℂ] H} (hC : IsConjugation C)
    {U : H →L[ℂ] H} (hU : U ∈ unitary (H →L[ℂ] H)) (S : H →L[ℂ] H) (n : ℕ) :
    IsTwoCNormalWith C (U ^ n * S * U.adjoint ^ n) ↔
      IsTwoCNormalWith
        (conjConjugation
          (Unitary.linearIsometryEquiv ⟨U ^ n, Submonoid.pow_mem _ hU n⟩).symm C) S := by
  rw [← adjoint_pow_eq U n]
  exact (isTwoCNormalWith_unitary_conj_iff hC (Submonoid.pow_mem _ hU n) S).symm

/-- Power unitary-conjugation equivalence applied to operator powers `S ^ m`. -/
theorem isTwoCNormalWith_pow_unitary_conj_pow_iff {C : H ≃ₗᵢ⋆[ℂ] H} (hC : IsConjugation C)
    {U : H →L[ℂ] H} (hU : U ∈ unitary (H →L[ℂ] H)) (S : H →L[ℂ] H) (n m : ℕ) :
    IsTwoCNormalWith C (U ^ n * S ^ m * U.adjoint ^ n) ↔
      IsTwoCNormalWith
        (conjConjugation
          (Unitary.linearIsometryEquiv ⟨U ^ n, Submonoid.pow_mem _ hU n⟩).symm C)
        (S ^ m) :=
  isTwoCNormalWith_pow_unitary_conj_iff hC hU (S ^ m) n

/-! ### Relations with $2$-normality and scalar-unitary operators -/

/-- If `C` is a conjugation and `conjOp C S = S`, then `S` is $2$-$C$-normal if and only if `S` is
$2$-normal. -/
theorem isTwoCNormalWith_iff_isTwoNormal_of_conjOp_eq {C : H ≃ₗᵢ⋆[ℂ] H} (hC : IsConjugation C)
    {S : H →L[ℂ] H} (hCSC : conjOp C S = S) :
    IsTwoCNormalWith C S ↔ IsTwoNormal S := by
  have hadj : conjOp C S.adjoint = S.adjoint := by
    rw [← adjoint_conjOp hC S, hCSC]
  rw [isTwoCNormalWith_iff_conjOp_mul_adjoint hC, hC.conjOp_mul, hC.conjOp_mul, hCSC, hadj]
  constructor <;> intro h
  · have h' := congrArg ContinuousLinearMap.adjoint h
    rw [adjoint_mul, adjoint_mul, adjoint_mul, adjoint_mul, adjoint_adjoint] at h'
    rw [isTwoNormal_iff]
    intro x
    have hx := DFunLike.congr_fun h' x
    simpa only [mul_apply_eq_comp] using hx
  · rw [isTwoNormal_iff] at h
    have hmul : S * (S * S.adjoint) = (S.adjoint * S) * S := by
      ext x
      simp only [mul_apply_eq_comp]
      exact h x
    have h' := congrArg ContinuousLinearMap.adjoint hmul
    rw [adjoint_mul, adjoint_mul, adjoint_mul, adjoint_mul, adjoint_adjoint] at h'
    exact h'

/-- If `S` is invertible with `S.adjoint = Ring.inverse S`, then `S` is $2$-$C$-normal with
respect to every conjugation `C`. -/
theorem isTwoCNormalWith_of_adjoint_eq_ringInverse {C : H ≃ₗᵢ⋆[ℂ] H} (hC : IsConjugation C)
    {S : H →L[ℂ] H} (hUnit : IsUnit S) (hadj : S.adjoint = Ring.inverse S) :
    IsTwoCNormalWith C S := by
  rw [isTwoCNormalWith_iff_conjOp_mul_adjoint hC, hadj,
    Ring.mul_inverse_cancel S hUnit, Ring.inverse_mul_cancel S hUnit, hC.conjOp_one,
    one_mul, mul_one]

/-- If `S` is invertible with `S.adjoint = Ring.inverse S`, then `S` is $C$-normal with respect to
every conjugation `C`. -/
theorem isCNormal_of_adjoint_eq_ringInverse {C : H ≃ₗᵢ⋆[ℂ] H} (hC : IsConjugation C)
    {S : H →L[ℂ] H} (hUnit : IsUnit S) (hadj : S.adjoint = Ring.inverse S) :
    IsCNormal C S := by
  rw [isCNormal_def, ← mul_def, ← mul_def, hadj, Ring.inverse_mul_cancel S hUnit,
    Ring.mul_inverse_cancel S hUnit, hC.conjOp_one]

/-- If `S` is invertible with `S.adjoint = lam • Ring.inverse S` for some `lam : ℂ`, then `S` is
$2$-$C$-normal with respect to every conjugation `C`. -/
theorem isTwoCNormalWith_of_adjoint_eq_smul_ringInverse {C : H ≃ₗᵢ⋆[ℂ] H}
    (hC : IsConjugation C) {S : H →L[ℂ] H} (hUnit : IsUnit S) {lam : ℂ}
    (hadj : S.adjoint = lam • Ring.inverse S) : IsTwoCNormalWith C S := by
  rw [isTwoCNormalWith_iff_conjOp_mul_adjoint hC]
  simp only [hadj, mul_smul_comm, smul_mul_assoc, Ring.mul_inverse_cancel S hUnit,
    Ring.inverse_mul_cancel S hUnit, conjOp_smul, hC.conjOp_one]
  rw [one_mul, mul_one, smul_comm]

/-- On a nontrivial Hilbert space `H`, if `S` is invertible with `S.adjoint = lam • Ring.inverse S`,
then `S` is $C$-normal with respect to a conjugation `C` if and only if
`starRingEnd ℂ lam = lam`. -/
theorem isCNormal_iff_conj_eq_of_adjoint_eq_smul_ringInverse [Nontrivial H]
    {C : H ≃ₗᵢ⋆[ℂ] H} (hC : IsConjugation C) {S : H →L[ℂ] H} (hUnit : IsUnit S) {lam : ℂ}
    (hadj : S.adjoint = lam • Ring.inverse S) :
    IsCNormal C S ↔ starRingEnd ℂ lam = lam := by
  rw [isCNormal_def, ← mul_def, ← mul_def, hadj, smul_mul_assoc, mul_smul_comm,
    Ring.inverse_mul_cancel S hUnit, Ring.mul_inverse_cancel S hUnit, conjOp_smul, hC.conjOp_one]
  constructor
  · intro h
    obtain ⟨x, hx⟩ := exists_ne (0 : H)
    have hx' := DFunLike.congr_fun h x
    simp only [smul_apply] at hx'
    exact smul_left_injective ℂ hx hx'
  · intro h
    rw [h]

/-- On a nontrivial Hilbert space `H`, if `S` is invertible with `S.adjoint = lam • Ring.inverse S`,
then `S` is $C$-normal with respect to a conjugation `C` if and only if `lam` is real. -/
theorem isCNormal_iff_mem_range_ofReal_of_adjoint_eq_smul_ringInverse [Nontrivial H]
    {C : H ≃ₗᵢ⋆[ℂ] H} (hC : IsConjugation C) {S : H →L[ℂ] H} (hUnit : IsUnit S) {lam : ℂ}
    (hadj : S.adjoint = lam • Ring.inverse S) :
    IsCNormal C S ↔ lam ∈ Set.range (Complex.ofReal : ℝ → ℂ) := by
  rw [isCNormal_iff_conj_eq_of_adjoint_eq_smul_ringInverse hC hUnit hadj]
  constructor
  · intro h
    refine ⟨lam.re, Complex.ext rfl ?_⟩
    have him := congrArg Complex.im h
    rw [Complex.conj_im] at him
    simp only [Complex.ofReal_im]
    linarith
  · rintro ⟨r, rfl⟩
    exact Complex.conj_ofReal r

end Structure

end Papers.arxiv_2510_06883
