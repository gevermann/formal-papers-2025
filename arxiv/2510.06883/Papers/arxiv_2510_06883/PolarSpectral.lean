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
public import TauCeti.Analysis.InnerProductSpace.Polar.Bounded
public import TauCeti.Analysis.Normed.Operator.ApproximatePointSpectrum
import TauCeti.Analysis.InnerProductSpace.Adjoint

/-!
# Polar, Topological, Kernel, and Spectral Properties of $2$-$C$-Normal Operators

This module formalizes the polar decomposition, normality, topological, kernel, and
boundedness-below results in Section 2 of `arXiv:2510.06883` (*Structural properties of
$2$-$C$-normal operators*):

1. **Polar decomposition criteria (Proposition 2.22, Remark 2.23)**: characterizations via $U = CJ$
   (`isCNormal_iff_conjOp_modulus_sq_eq`, `isTwoCNormalWith_iff_commute_conjOp_modulus_sq`), and
   commutation conditions on $|S|$ (`isCNormal_and_isTwoCNormalWith_of_conjOp_modulus_eq`,
   `isTwoCNormalWith_of_commute_conjOp_modulus`).
2. **Normality, isometries, and $C$-conjugation (`TH6`, `TH7`, `TH8`, Corollary 2.29)**:
   normality criterion via $S^* (C |S^*| C) = (C |S^*| C) S^*$
   (`isStarNormal_iff_isTwoCNormalWith_of_commute_conjOp_modulus_adjoint`), equivalence of
   isometricity and unitarity (`tfae_isometry_adjoint_isometry_unitary`), and $C$-conjugation
   stability (`isCNormal_conjOp_iff`, `isTwoCNormalWith_conjOp_iff`).
3. **Topological, kernel, and boundedness-below properties (Proposition 2.30, `TH9`,
   Propositions 2.32, 2.33)**: norm closedness (`isClosed_isTwoCNormalWith`), kernel identities
   under injectivity (`ker_conjOp_adjoint_mul_adjoint_eq`,
   `ker_conjOp_eq_ker_conjOp_mul_adjoint_mul_adjoint`), and boundedness-below criteria
   (`IsBoundedBelow`, `isBoundedBelow_of_isBoundedBelow_or`,
   `isBoundedBelow_iff_isBoundedBelow_adjoint`).

## Main declarations

- `Papers.arxiv_2510_06883.polarFactor_mem_unitary_of_isUnit`,
  `Papers.arxiv_2510_06883.isCNormal_iff_conjOp_modulus_sq_eq`,
  `Papers.arxiv_2510_06883.isTwoCNormalWith_iff_commute_conjOp_modulus_sq`,
  `Papers.arxiv_2510_06883.isCNormal_and_isTwoCNormalWith_of_conjOp_modulus_eq`,
  `Papers.arxiv_2510_06883.isTwoCNormalWith_of_commute_conjOp_modulus`.
- `Papers.arxiv_2510_06883.isStarNormal_iff_isTwoCNormalWith_of_commute_conjOp_modulus_adjoint`,
  `Papers.arxiv_2510_06883.tfae_isometry_adjoint_isometry_unitary`,
  `Papers.arxiv_2510_06883.isCNormal_conjOp_iff`,
  `Papers.arxiv_2510_06883.isTwoCNormalWith_conjOp_iff`,
  `Papers.arxiv_2510_06883.isCNormal_conjOp`,
  `Papers.arxiv_2510_06883.isTwoCNormalWith_conjOp`.
- `Papers.arxiv_2510_06883.isClosed_isTwoCNormalWith`,
  `Papers.arxiv_2510_06883.ker_conjOp_adjoint_mul_adjoint_eq`,
  `Papers.arxiv_2510_06883.ker_conjOp_eq_ker_conjOp_mul_adjoint_mul_adjoint`,
  `Papers.arxiv_2510_06883.IsBoundedBelow`,
  `Papers.arxiv_2510_06883.isBoundedBelow_of_isBoundedBelow_or`,
  `Papers.arxiv_2510_06883.isBoundedBelow_iff_isBoundedBelow_adjoint`.

## Source correspondence

- `example.tex` (`arXiv:2510.06883`), Section 2:
  - Proposition 2.22 (L1045–1104) & Remark 2.23 (L1106–1111):
    `isCNormal_iff_conjOp_modulus_sq_eq`,
    `isTwoCNormalWith_iff_commute_conjOp_modulus_sq`,
    `isCNormal_and_isTwoCNormalWith_of_conjOp_modulus_eq`.
  - Theorem 2.26 (`\label{TH6}`, L1176–1219):
    `isStarNormal_iff_isTwoCNormalWith_of_commute_conjOp_modulus_adjoint`.
  - Theorem 2.27 (`\label{TH7}`, L1221–1266): `tfae_isometry_adjoint_isometry_unitary`.
  - Theorem 2.28 (`\label{TH8}`, L1268–1300) & Corollary 2.29 (L1302–1309):
    `isCNormal_conjOp_iff`, `isTwoCNormalWith_conjOp_iff`, `isCNormal_conjOp`,
    `isTwoCNormalWith_conjOp`.
  - Proposition 2.30 (L1314–1358): `isClosed_isTwoCNormalWith`.
  - Theorem 2.31 (`\label{TH9}`, L1360–1424): `ker_conjOp_adjoint_mul_adjoint_eq`,
    `ker_comp_adjoint_sq_eq`, `ker_conjOp_eq_ker_conjOp_mul_adjoint_mul_adjoint`.
  - Proposition 2.32 (L1426–1457): `isBoundedBelow_of_isBoundedBelow_mul_conjOp_adjoint`,
    `isBoundedBelow_of_isBoundedBelow_conjOp_adjoint_mul`, `isBoundedBelow_of_isBoundedBelow_or`.
  - Proposition 2.33 (L1459–1493): `isBoundedBelow_iff_isBoundedBelow_adjoint`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2510_06883

open InnerProductSpace ContinuousLinearMap PaperLib.InnerProductSpace PaperLib.ContinuousLinearMap

section PolarSpectral

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-! ### Private operator-conjugation helpers -/

omit [CompleteSpace H] in
private theorem conjOp_conjOp {C : H ≃ₗᵢ⋆[ℂ] H} (hC : IsConjugation C) (A : H →L[ℂ] H) :
    conjOp C (conjOp C A) = A := by
  ext x
  simp [hC.apply_apply]

private theorem adjoint_conjOp {C : H ≃ₗᵢ⋆[ℂ] H} (hC : IsConjugation C) (A : H →L[ℂ] H) :
    (conjOp C A).adjoint = conjOp C A.adjoint := by
  refine ((eq_adjoint_iff _ _).mpr fun x y ↦ ?_).symm
  change ⟪C (A.adjoint (C x)), y⟫_ℂ = ⟪x, C (A (C y))⟫_ℂ
  rw [hC.inner_left, adjoint_inner_right]
  conv_lhs => rw [← inner_conjLinearIsometryEquiv C (C x) (A (C y)), hC.apply_apply]

private theorem adjoint_mul (A B : H →L[ℂ] H) :
    (A * B).adjoint = B.adjoint * A.adjoint := by
  rw [mul_def, adjoint_comp, ← mul_def]

private theorem unitary_adjoint_mul {U : H →L[ℂ] H} (hU : U ∈ unitary (H →L[ℂ] H)) :
    U.adjoint * U = 1 := by
  simpa only [star_eq_adjoint] using Unitary.star_mul_self_of_mem hU

omit [CompleteSpace H] in
private theorem continuous_conjOp (C : H ≃ₗᵢ⋆[ℂ] H) :
    Continuous (conjOp C : (H →L[ℂ] H) → H →L[ℂ] H) := by
  refine LipschitzWith.continuous (K := 1) (LipschitzWith.of_dist_le_mul fun A B ↦ ?_)
  simp only [dist_eq_norm, NNReal.coe_one, one_mul]
  refine opNorm_le_bound _ (norm_nonneg (A - B)) fun x ↦ ?_
  calc
    ‖(conjOp C A - conjOp C B) x‖ = ‖C ((A - B) (C x))‖ := by
      simp only [sub_apply, conjOp_apply, map_sub]
    _ = ‖(A - B) (C x)‖ := C.norm_map _
    _ ≤ ‖A - B‖ * ‖C x‖ := (A - B).le_opNorm (C x)
    _ = ‖A - B‖ * ‖x‖ := by rw [C.norm_map]

/-! ### Polar decomposition and conjugate factorizations -/

/-- The polar factor of an invertible bounded operator on a Hilbert space is unitary. -/
theorem polarFactor_mem_unitary_of_isUnit {S : H →L[ℂ] H} (hUnit : IsUnit S) :
    S.polarFactor ∈ unitary (H →L[ℂ] H) := by
  have hbij : Function.Bijective S := isUnit_iff_bijective.mp hUnit
  have hker : S.ker = ⊥ := LinearMap.ker_eq_bot.mpr hbij.1
  have hrange : S.range = ⊤ := LinearMap.range_eq_top.mpr hbij.2
  have hker' : S.kerᗮ = ⊤ := by rw [hker, Submodule.bot_orthogonal_eq_top]
  have hrange' : S.range.topologicalClosure = ⊤ :=
    eq_top_iff.mpr (hrange ▸ Submodule.le_topologicalClosure (⊤ : Submodule ℂ H))
  have h1 : S.polarFactor.adjoint ∘L S.polarFactor = 1 := by
    rw [S.adjoint_polarFactor_comp_polarFactor]
    ext x
    exact Submodule.starProjection_eq_self_iff.mpr (hker' ▸ Submodule.mem_top)
  have h2 : S.polarFactor ∘L S.polarFactor.adjoint = 1 := by
    rw [S.polarFactor_comp_adjoint_polarFactor]
    ext x
    exact Submodule.starProjection_eq_self_iff.mpr (hrange' ▸ Submodule.mem_top)
  rw [Unitary.mem_iff, star_eq_adjoint, mul_def, mul_def]
  exact ⟨h1, h2⟩

private theorem unitary_adjoint_of_eq_comp_conj {C J : H ≃ₗᵢ⋆[ℂ] H} (hC : IsConjugation C)
    (hJ : IsConjugation J) {U : H →L[ℂ] H} (hU : U ∈ unitary (H →L[ℂ] H))
    (hUCJ : U = (C : H →L⋆[ℂ] H).comp (J : H →L⋆[ℂ] H)) :
    U.adjoint = (J : H →L⋆[ℂ] H).comp (C : H →L⋆[ℂ] H) := by
  have hJC_mul : (U : H →L[ℂ] H) * ((J : H →L⋆[ℂ] H).comp (C : H →L⋆[ℂ] H)) = 1 := by
    rw [hUCJ]
    ext x
    simp [mul_apply_eq_comp, hJ.apply_apply, hC.apply_apply]
  calc
    U.adjoint = U.adjoint * 1 := (mul_one _).symm
    _ = U.adjoint * (U * ((J : H →L⋆[ℂ] H).comp (C : H →L⋆[ℂ] H))) := by rw [hJC_mul]
    _ = (U.adjoint * U) * ((J : H →L⋆[ℂ] H).comp (C : H →L⋆[ℂ] H)) := by rw [mul_assoc]
    _ = (J : H →L⋆[ℂ] H).comp (C : H →L⋆[ℂ] H) := by rw [unitary_adjoint_mul hU, one_mul]

private theorem conjOp_self_mul_adjoint_eq_conjOp_modulus_sq {C J : H ≃ₗᵢ⋆[ℂ] H}
    (hC : IsConjugation C) (hJ : IsConjugation J) {S U : H →L[ℂ] H}
    (hU : U ∈ unitary (H →L[ℂ] H)) (hpol : S = U * S.modulus)
    (hUCJ : U = (C : H →L⋆[ℂ] H).comp (J : H →L⋆[ℂ] H)) :
    conjOp C (S * S.adjoint) = conjOp J (S.modulus ^ 2) := by
  have hUadj := unitary_adjoint_of_eq_comp_conj hC hJ hU hUCJ
  have hSadj : S.adjoint = S.modulus * U.adjoint := by
    conv_lhs => rw [hpol]
    rw [adjoint_mul, adjoint_modulus]
  have hSSadj : S * S.adjoint = U * (S.modulus ^ 2) * U.adjoint := by
    calc
      S * S.adjoint = (U * S.modulus) * (S.modulus * U.adjoint) := by
        conv_lhs => arg 1; rw [hpol]
        conv_lhs => arg 2; rw [hSadj]
      _ = U * (S.modulus ^ 2) * U.adjoint := by rw [sq]; simp only [mul_assoc]
  rw [hSSadj, hUadj, hUCJ]
  ext x
  simp only [conjOp_apply, mul_apply_eq_comp, comp_apply]
  change C (C (J ((S.modulus ^ 2) (J (C (C x)))))) = J ((S.modulus ^ 2) (J x))
  rw [hC.apply_apply, hC.apply_apply]

/-- For a polar decomposition `S = U * S.modulus` with `U` unitary and `U = C ∘ J` for
conjugations `C, J`, `S` is $C$-normal if and only if `conjOp J (S.modulus ^ 2) = S.modulus ^ 2`. -/
theorem isCNormal_iff_conjOp_modulus_sq_eq {C J : H ≃ₗᵢ⋆[ℂ] H} (hC : IsConjugation C)
    (hJ : IsConjugation J) {S U : H →L[ℂ] H} (hU : U ∈ unitary (H →L[ℂ] H))
    (hpol : S = U * S.modulus) (hUCJ : U = (C : H →L⋆[ℂ] H).comp (J : H →L⋆[ℂ] H)) :
    IsCNormal C S ↔ conjOp J (S.modulus ^ 2) = S.modulus ^ 2 := by
  have hgram : S.adjoint * S = S.modulus ^ 2 := by
    rw [sq, mul_def, mul_def, S.modulus_comp_modulus]
  have hconj : conjOp C (S * S.adjoint) = conjOp J (S.modulus ^ 2) :=
    conjOp_self_mul_adjoint_eq_conjOp_modulus_sq hC hJ hU hpol hUCJ
  rw [isCNormal_def, ← mul_def, ← mul_def, hgram]
  constructor
  · intro h
    have h' := congrArg (conjOp C) h
    rw [conjOp_conjOp hC, hconj] at h'
    exact h'.symm
  · intro h
    have h' := congrArg (conjOp C) h.symm
    rw [← hconj, conjOp_conjOp hC] at h'
    exact h'

/-- Specialization of `isCNormal_iff_conjOp_modulus_sq_eq` to `U = S.polarFactor` for an
invertible operator `S`. -/
theorem isCNormal_iff_conjOp_modulus_sq_eq_of_isUnit {C J : H ≃ₗᵢ⋆[ℂ] H} (hC : IsConjugation C)
    (hJ : IsConjugation J) {S : H →L[ℂ] H} (hUnit : IsUnit S)
    (hUCJ : S.polarFactor = (C : H →L⋆[ℂ] H).comp (J : H →L⋆[ℂ] H)) :
    IsCNormal C S ↔ conjOp J (S.modulus ^ 2) = S.modulus ^ 2 :=
  isCNormal_iff_conjOp_modulus_sq_eq hC hJ (polarFactor_mem_unitary_of_isUnit hUnit)
    (by rw [mul_def, S.polarFactor_comp_modulus]) hUCJ

/-- For a polar decomposition `S = U * S.modulus` with `U` unitary and `U = C ∘ J` for
conjugations `C, J`, `S` is $2$-$C$-normal if and only if `(conjOp J S.modulus) ^ 2` commutes
with `S.modulus`. -/
theorem isTwoCNormalWith_iff_commute_conjOp_modulus_sq {C J : H ≃ₗᵢ⋆[ℂ] H} (hC : IsConjugation C)
    (hJ : IsConjugation J) {S U : H →L[ℂ] H} (hU : U ∈ unitary (H →L[ℂ] H))
    (hpol : S = U * S.modulus) (hUCJ : U = (C : H →L⋆[ℂ] H).comp (J : H →L⋆[ℂ] H)) :
    IsTwoCNormalWith C S ↔ Commute (conjOp J S.modulus ^ 2) S.modulus := by
  have hUadj := unitary_adjoint_of_eq_comp_conj hC hJ hU hUCJ
  have hSadj : S.adjoint = S.modulus * U.adjoint := by
    conv_lhs => rw [hpol]
    rw [adjoint_mul, adjoint_modulus]
  have hgram : S.adjoint * S = S.modulus ^ 2 := by
    rw [sq, mul_def, mul_def, S.modulus_comp_modulus]
  have hconj := conjOp_self_mul_adjoint_eq_conjOp_modulus_sq hC hJ hU hpol hUCJ
  have hLHS :
      conjOp C (S * S.adjoint) * S.adjoint = (conjOp J S.modulus ^ 2 * S.modulus) * U.adjoint := by
    rw [hconj, hJ.conjOp_pow S.modulus 2, hSadj, mul_assoc]
  have hRHS :
      S.adjoint * conjOp C (S.adjoint * S) = (S.modulus * conjOp J S.modulus ^ 2) * U.adjoint := by
    rw [hgram, hSadj]
    have hmid : U.adjoint * conjOp C (S.modulus ^ 2) = conjOp J (S.modulus ^ 2) * U.adjoint := by
      rw [hUadj]
      ext x
      simp only [mul_apply_eq_comp, comp_apply, conjOp_apply]
      change J (C (C ((S.modulus ^ 2) (C x)))) = J ((S.modulus ^ 2) (J (J (C x))))
      rw [hC.apply_apply, hJ.apply_apply]
    calc
      S.modulus * U.adjoint * conjOp C (S.modulus ^ 2)
        = S.modulus * (U.adjoint * conjOp C (S.modulus ^ 2)) := by rw [mul_assoc]
      _ = S.modulus * (conjOp J (S.modulus ^ 2) * U.adjoint) := by rw [hmid]
      _ = (S.modulus * conjOp J S.modulus ^ 2) * U.adjoint := by
          rw [hJ.conjOp_pow S.modulus 2, mul_assoc]
  rw [isTwoCNormalWith_iff_conjOp_mul_adjoint hC, hLHS, hRHS, commute_iff_eq]
  constructor
  · intro h
    calc
      conjOp J S.modulus ^ 2 * S.modulus
        = (conjOp J S.modulus ^ 2 * S.modulus) * (U.adjoint * U) := by
          rw [unitary_adjoint_mul hU, mul_one]
      _ = ((conjOp J S.modulus ^ 2 * S.modulus) * U.adjoint) * U := by simp only [mul_assoc]
      _ = ((S.modulus * conjOp J S.modulus ^ 2) * U.adjoint) * U := by rw [h]
      _ = (S.modulus * conjOp J S.modulus ^ 2) * (U.adjoint * U) := by simp only [mul_assoc]
      _ = S.modulus * conjOp J S.modulus ^ 2 := by rw [unitary_adjoint_mul hU, mul_one]
  · intro h
    rw [h]

/-- Specialization of `isTwoCNormalWith_iff_commute_conjOp_modulus_sq` to `U = S.polarFactor`
for an invertible operator `S`. -/
theorem isTwoCNormalWith_iff_commute_conjOp_modulus_sq_of_isUnit {C J : H ≃ₗᵢ⋆[ℂ] H}
    (hC : IsConjugation C) (hJ : IsConjugation J) {S : H →L[ℂ] H} (hUnit : IsUnit S)
    (hUCJ : S.polarFactor = (C : H →L⋆[ℂ] H).comp (J : H →L⋆[ℂ] H)) :
    IsTwoCNormalWith C S ↔ Commute (conjOp J S.modulus ^ 2) S.modulus :=
  isTwoCNormalWith_iff_commute_conjOp_modulus_sq hC hJ (polarFactor_mem_unitary_of_isUnit hUnit)
    (by rw [mul_def, S.polarFactor_comp_modulus]) hUCJ

omit [CompleteSpace H] in
/-- Equivalence between `conjOp J A = A` and `∀ x, A (J x) = J (A x)` for a conjugation `J`. -/
theorem conjOp_eq_self_iff_intertwine {J : H ≃ₗᵢ⋆[ℂ] H} (hJ : IsConjugation J)
    (A : H →L[ℂ] H) : conjOp J A = A ↔ ∀ x : H, A (J x) = J (A x) := by
  rw [ContinuousLinearMap.ext_iff]
  constructor
  · intro h x
    have hx := congrArg J (h x)
    simpa only [conjOp_apply, hJ.apply_apply] using hx
  · intro h x
    rw [conjOp_apply, h x, hJ.apply_apply]

/-- If `S = U * S.modulus` with `U = C ∘ J` unitary and `J` commutes with `S.modulus`
(`conjOp J S.modulus = S.modulus`), then `S` is both $C$-normal and $2$-$C$-normal. -/
theorem isCNormal_and_isTwoCNormalWith_of_conjOp_modulus_eq {C J : H ≃ₗᵢ⋆[ℂ] H}
    (hC : IsConjugation C) (hJ : IsConjugation J) {S U : H →L[ℂ] H}
    (hU : U ∈ unitary (H →L[ℂ] H)) (hpol : S = U * S.modulus)
    (hUCJ : U = (C : H →L⋆[ℂ] H).comp (J : H →L⋆[ℂ] H))
    (hJmod : conjOp J S.modulus = S.modulus) :
    IsCNormal C S ∧ IsTwoCNormalWith C S := by
  have hCN : IsCNormal C S := by
    rw [isCNormal_iff_conjOp_modulus_sq_eq hC hJ hU hpol hUCJ, hJ.conjOp_pow S.modulus 2, hJmod]
  exact ⟨hCN, isTwoCNormalWith_of_isCNormal hC hCN⟩

/-- If `S.modulus` commutes with `conjOp J S.modulus` in the polar decomposition `S = U * S.modulus`
with `U = C ∘ J` unitary, then `S` is $2$-$C$-normal. -/
theorem isTwoCNormalWith_of_commute_conjOp_modulus {C J : H ≃ₗᵢ⋆[ℂ] H} (hC : IsConjugation C)
    (hJ : IsConjugation J) {S U : H →L[ℂ] H} (hU : U ∈ unitary (H →L[ℂ] H))
    (hpol : S = U * S.modulus) (hUCJ : U = (C : H →L⋆[ℂ] H).comp (J : H →L⋆[ℂ] H))
    (hcomm : Commute S.modulus (conjOp J S.modulus)) : IsTwoCNormalWith C S := by
  rw [isTwoCNormalWith_iff_commute_conjOp_modulus_sq hC hJ hU hpol hUCJ]
  exact hcomm.symm.pow_left 2

/-! ### Normality, isometricity, and $C$-conjugation invariance -/

/-- If `S` is invertible and `S.adjoint` commutes with `conjOp C S.adjoint.modulus` for a
conjugation `C`, then `S` is normal (`IsStarNormal`) if and only if `S` is $2$-$C$-normal. -/
theorem isStarNormal_iff_isTwoCNormalWith_of_commute_conjOp_modulus_adjoint {C : H ≃ₗᵢ⋆[ℂ] H}
    (hC : IsConjugation C) {S : H →L[ℂ] H} (hUnit : IsUnit S)
    (hcomm : Commute S.adjoint (conjOp C S.adjoint.modulus)) :
    IsStarNormal S ↔ IsTwoCNormalWith C S := by
  have hmodsq : S.adjoint.modulus ^ 2 = S * S.adjoint := by
    rw [sq, mul_def, ContinuousLinearMap.modulus_comp_modulus S.adjoint, adjoint_adjoint, mul_def]
  have hcomm_sq : Commute S.adjoint (conjOp C (S * S.adjoint)) := by
    rw [← hmodsq, hC.conjOp_pow S.adjoint.modulus 2]
    exact hcomm.pow_right 2
  rw [isTwoCNormalWith_iff_conjOp_mul_adjoint hC, ← hcomm_sq.eq]
  constructor
  · intro hN
    have hmul : S.adjoint * S = S * S.adjoint := by
      simpa only [star_eq_adjoint] using (star_comm_self' S)
    rw [hmul]
  · intro hEq
    have hAdjUnit : IsUnit S.adjoint := isUnit_adjoint_iff.mpr hUnit
    have hcancel : conjOp C (S * S.adjoint) = conjOp C (S.adjoint * S) := by
      calc
        conjOp C (S * S.adjoint)
          = (Ring.inverse S.adjoint * S.adjoint) * conjOp C (S * S.adjoint) := by
            rw [Ring.inverse_mul_cancel S.adjoint hAdjUnit, one_mul]
        _ = Ring.inverse S.adjoint * (S.adjoint * conjOp C (S * S.adjoint)) := by rw [mul_assoc]
        _ = Ring.inverse S.adjoint * (S.adjoint * conjOp C (S.adjoint * S)) := by rw [hEq]
        _ = (Ring.inverse S.adjoint * S.adjoint) * conjOp C (S.adjoint * S) := by rw [← mul_assoc]
        _ = conjOp C (S.adjoint * S) := by
            rw [Ring.inverse_mul_cancel S.adjoint hAdjUnit, one_mul]
    have hmul : S * S.adjoint = S.adjoint * S := by
      have h' := congrArg (conjOp C) hcancel
      rwa [conjOp_conjOp hC, conjOp_conjOp hC] at h'
    refine ⟨?_⟩
    rw [star_eq_adjoint]
    exact hmul.symm

/-- For an invertible $2$-$C$-normal operator `S`, the following are equivalent:
`S.adjoint` is an isometry, `S` is an isometry, and `S` is unitary. -/
theorem tfae_isometry_adjoint_isometry_unitary {C : H ≃ₗᵢ⋆[ℂ] H} (hC : IsConjugation C)
    {S : H →L[ℂ] H} (hUnit : IsUnit S) (hS : IsTwoCNormalWith C S) :
    [Isometry S.adjoint, Isometry S, S ∈ unitary (H →L[ℂ] H)].TFAE := by
  have h2 := (isTwoCNormalWith_iff_conjOp_mul_adjoint hC S).mp hS
  have hAdjUnit : IsUnit S.adjoint := isUnit_adjoint_iff.mpr hUnit
  tfae_have 1 → 2 := by
    intro hisom
    have hSSadj : S * S.adjoint = 1 := by
      have h := (isometry_iff_adjoint_comp_self S.adjoint).mp hisom
      rwa [adjoint_adjoint, ← mul_def] at h
    rw [hSSadj, hC.conjOp_one, one_mul] at h2
    have hconj : conjOp C (S.adjoint * S) = 1 := by
      calc
        conjOp C (S.adjoint * S)
          = (Ring.inverse S.adjoint * S.adjoint) * conjOp C (S.adjoint * S) := by
            rw [Ring.inverse_mul_cancel S.adjoint hAdjUnit, one_mul]
        _ = Ring.inverse S.adjoint * (S.adjoint * conjOp C (S.adjoint * S)) := by rw [mul_assoc]
        _ = Ring.inverse S.adjoint * S.adjoint := by rw [← h2]
        _ = 1 := Ring.inverse_mul_cancel S.adjoint hAdjUnit
    have hSadjS : S.adjoint * S = 1 := by
      have h' := congrArg (conjOp C) hconj
      rwa [conjOp_conjOp hC, hC.conjOp_one] at h'
    exact (isometry_iff_adjoint_comp_self S).mpr (by rwa [← mul_def])
  tfae_have 2 → 3 := by
    intro hisom
    have hSadjS : S.adjoint * S = 1 := by
      have h := (isometry_iff_adjoint_comp_self S).mp hisom
      rwa [← mul_def] at h
    rw [hSadjS, hC.conjOp_one, mul_one] at h2
    have hconj : conjOp C (S * S.adjoint) = 1 := by
      calc
        conjOp C (S * S.adjoint)
          = conjOp C (S * S.adjoint) * (S.adjoint * Ring.inverse S.adjoint) := by
            rw [Ring.mul_inverse_cancel S.adjoint hAdjUnit, mul_one]
        _ = (conjOp C (S * S.adjoint) * S.adjoint) * Ring.inverse S.adjoint := by rw [← mul_assoc]
        _ = S.adjoint * Ring.inverse S.adjoint := by rw [h2]
        _ = 1 := Ring.mul_inverse_cancel S.adjoint hAdjUnit
    have hSSadj : S * S.adjoint = 1 := by
      have h' := congrArg (conjOp C) hconj
      rwa [conjOp_conjOp hC, hC.conjOp_one] at h'
    exact Unitary.mem_iff.mpr ⟨by simpa only [star_eq_adjoint] using hSadjS,
      by simpa only [star_eq_adjoint] using hSSadj⟩
  tfae_have 3 → 1 := by
    intro hunit
    exact (isometry_iff_adjoint_comp_self S.adjoint).mpr <| by
      rw [adjoint_adjoint, ← mul_def]
      simpa only [star_eq_adjoint] using Unitary.mul_star_self_of_mem hunit
  tfae_finish

/-- For an invertible $2$-$C$-normal operator `S`, `S.adjoint` is an isometry if and only if
`S` is an isometry. -/
theorem isometry_adjoint_iff_isometry {C : H ≃ₗᵢ⋆[ℂ] H} (hC : IsConjugation C)
    {S : H →L[ℂ] H} (hUnit : IsUnit S) (hS : IsTwoCNormalWith C S) :
    Isometry S.adjoint ↔ Isometry S :=
  (tfae_isometry_adjoint_isometry_unitary hC hUnit hS).out 1 2

/-- For an invertible $2$-$C$-normal operator `S`, `S` is an isometry if and only if `S` is
unitary. -/
theorem isometry_iff_mem_unitary {C : H ≃ₗᵢ⋆[ℂ] H} (hC : IsConjugation C)
    {S : H →L[ℂ] H} (hUnit : IsUnit S) (hS : IsTwoCNormalWith C S) :
    Isometry S ↔ S ∈ unitary (H →L[ℂ] H) :=
  (tfae_isometry_adjoint_isometry_unitary hC hUnit hS).out 2 3

/-- For an invertible $2$-$C$-normal operator `S`, `S.adjoint` is an isometry if and only if `S`
is unitary. -/
theorem isometry_adjoint_iff_mem_unitary {C : H ≃ₗᵢ⋆[ℂ] H} (hC : IsConjugation C)
    {S : H →L[ℂ] H} (hUnit : IsUnit S) (hS : IsTwoCNormalWith C S) :
    Isometry S.adjoint ↔ S ∈ unitary (H →L[ℂ] H) :=
  (tfae_isometry_adjoint_isometry_unitary hC hUnit hS).out 1 3

/-- For a conjugation `C`, `conjOp C S` is $C$-normal if and only if `S` is $C$-normal. -/
theorem isCNormal_conjOp_iff {C : H ≃ₗᵢ⋆[ℂ] H} (hC : IsConjugation C) (S : H →L[ℂ] H) :
    IsCNormal C (conjOp C S) ↔ IsCNormal C S := by
  rw [isCNormal_def, isCNormal_def, ← mul_def, ← mul_def, ← mul_def, ← mul_def, adjoint_conjOp hC]
  simp only [← hC.conjOp_mul, conjOp_conjOp hC]
  constructor
  · intro h
    have h' := congrArg (conjOp C) h
    rw [conjOp_conjOp hC] at h'
    exact h'
  · intro h
    have h' := congrArg (conjOp C) h
    rw [conjOp_conjOp hC] at h'
    exact h'

/-- For a conjugation `C` and `T = conjOp C S`, `T` is $C$-normal if and only if `S` is
$C$-normal. -/
theorem isCNormal_iff_of_eq_conjOp {C : H ≃ₗᵢ⋆[ℂ] H} (hC : IsConjugation C) {T S : H →L[ℂ] H}
    (hT : T = conjOp C S) : IsCNormal C T ↔ IsCNormal C S := by
  rw [hT]
  exact isCNormal_conjOp_iff hC S

/-- For a conjugation `C`, `conjOp C S` is $2$-$C$-normal if and only if `S` is
$2$-$C$-normal. -/
theorem isTwoCNormalWith_conjOp_iff {C : H ≃ₗᵢ⋆[ℂ] H} (hC : IsConjugation C) (S : H →L[ℂ] H) :
    IsTwoCNormalWith C (conjOp C S) ↔ IsTwoCNormalWith C S := by
  rw [isTwoCNormalWith_iff_conjOp_mul_adjoint hC, isTwoCNormalWith_iff_conjOp_mul_adjoint hC,
    adjoint_conjOp hC]
  simp only [hC.conjOp_mul, conjOp_conjOp hC]
  constructor
  · intro h
    have h' := congrArg (conjOp C) h
    simpa only [hC.conjOp_mul, conjOp_conjOp hC] using h'
  · intro h
    have h' := congrArg (conjOp C) h
    simpa only [hC.conjOp_mul, conjOp_conjOp hC] using h'

/-- For a conjugation `C` and `T = conjOp C S`, `T` is $2$-$C$-normal if and only if `S` is
$2$-$C$-normal. -/
theorem isTwoCNormalWith_iff_of_eq_conjOp {C : H ≃ₗᵢ⋆[ℂ] H} (hC : IsConjugation C)
    {T S : H →L[ℂ] H} (hT : T = conjOp C S) :
    IsTwoCNormalWith C T ↔ IsTwoCNormalWith C S := by
  rw [hT]
  exact isTwoCNormalWith_conjOp_iff hC S

/-- If `S` is $C$-normal for a conjugation `C`, then `conjOp C S` is also $C$-normal. -/
theorem isCNormal_conjOp {C : H ≃ₗᵢ⋆[ℂ] H} (hC : IsConjugation C) {S : H →L[ℂ] H}
    (hS : IsCNormal C S) : IsCNormal C (conjOp C S) :=
  (isCNormal_conjOp_iff hC S).mpr hS

/-- If `S` is $2$-$C$-normal for a conjugation `C`, then `conjOp C S` is also $2$-$C$-normal. -/
theorem isTwoCNormalWith_conjOp {C : H ≃ₗᵢ⋆[ℂ] H} (hC : IsConjugation C) {S : H →L[ℂ] H}
    (hS : IsTwoCNormalWith C S) : IsTwoCNormalWith C (conjOp C S) :=
  (isTwoCNormalWith_conjOp_iff hC S).mpr hS

/-- If `S` is $2$-$C$-normal, then `conjOp C S` is $2$-$C$-normal for any conjugation `C`
witnessing `S`'s $2$-$C$-normality. -/
theorem isTwoCNormal_conjOp {C : H ≃ₗᵢ⋆[ℂ] H} (hC : IsConjugation C) {S : H →L[ℂ] H}
    (hS : IsTwoCNormalWith C S) : IsTwoCNormal (conjOp C S) :=
  ⟨C, hC, isTwoCNormalWith_conjOp hC hS⟩

/-! ### Norm closedness, kernels, and boundedness below -/

/-- For a conjugation `C`, the set of $2$-$C$-normal operators with respect to `C` is closed in the
operator norm topology on `H →L[ℂ] H`. -/
theorem isClosed_isTwoCNormalWith {C : H ≃ₗᵢ⋆[ℂ] H} (hC : IsConjugation C) :
    IsClosed {S : H →L[ℂ] H | IsTwoCNormalWith C S} := by
  have heq : {S : H →L[ℂ] H | IsTwoCNormalWith C S} =
      {S : H →L[ℂ] H |
        conjOp C (S * S.adjoint) * S.adjoint = S.adjoint * conjOp C (S.adjoint * S)} := by
    ext S
    exact isTwoCNormalWith_iff_conjOp_mul_adjoint hC S
  rw [heq]
  have hadj : Continuous (ContinuousLinearMap.adjoint : (H →L[ℂ] H) → H →L[ℂ] H) :=
    ContinuousLinearMap.adjoint.continuous
  have hconj : Continuous (conjOp C : (H →L[ℂ] H) → H →L[ℂ] H) := continuous_conjOp C
  have hL : Continuous fun S : H →L[ℂ] H ↦ conjOp C (S * S.adjoint) * S.adjoint :=
    (hconj.comp (continuous_id.mul hadj)).mul hadj
  have hR : Continuous fun S : H →L[ℂ] H ↦ S.adjoint * conjOp C (S.adjoint * S) :=
    hadj.mul (hconj.comp (hadj.mul continuous_id))
  exact isClosed_eq hL hR

/-- Equivalence between `conjOp C S.adjoint * S.adjoint` and the squared antilinear composition
`((C : H →L⋆[ℂ] H).comp S.adjoint).comp ((C : H →L⋆[ℂ] H).comp S.adjoint)`. -/
theorem comp_adjoint_sq_eq (C : H ≃ₗᵢ⋆[ℂ] H) (S : H →L[ℂ] H) :
    (((C : H →L⋆[ℂ] H).comp S.adjoint).comp ((C : H →L⋆[ℂ] H).comp S.adjoint) : H →L[ℂ] H) =
      conjOp C S.adjoint * S.adjoint := by
  ext x
  rfl

/-- If `S` is $2$-$C$-normal (for a conjugation `C`) and injective, then
$\ker(C S^* C S^*) = \ker(S^* C S^* S C)$. -/
theorem ker_conjOp_adjoint_mul_adjoint_eq {C : H ≃ₗᵢ⋆[ℂ] H} (hC : IsConjugation C)
    {S : H →L[ℂ] H} (hS : IsTwoCNormalWith C S) (hinj : Function.Injective S) :
    LinearMap.ker (conjOp C S.adjoint * S.adjoint).toLinearMap =
      LinearMap.ker (S.adjoint * conjOp C (S.adjoint * S)).toLinearMap := by
  have h2 := (isTwoCNormalWith_iff_conjOp_mul_adjoint hC S).mp hS
  ext x
  simp only [LinearMap.mem_ker, coe_coe, mul_apply_eq_comp, conjOp_apply]
  constructor
  · intro hx
    have hx1 : S.adjoint (C (S.adjoint x)) = 0 := C.injective (hx.trans (map_zero C).symm)
    have hx2 : C (S (S.adjoint (C (S.adjoint x)))) = 0 := by rw [hx1, map_zero, map_zero]
    have h2x := DFunLike.congr_fun h2 x
    simp only [mul_apply_eq_comp, conjOp_apply] at h2x
    exact h2x.symm.trans hx2
  · intro hx
    have h2x := DFunLike.congr_fun h2 x
    simp only [mul_apply_eq_comp, conjOp_apply] at h2x
    have hx1 : C (S (S.adjoint (C (S.adjoint x)))) = 0 := h2x.trans hx
    have hx2 : S (S.adjoint (C (S.adjoint x))) = 0 := C.injective (hx1.trans (map_zero C).symm)
    have hx3 : S.adjoint (C (S.adjoint x)) = 0 := hinj (hx2.trans (map_zero S).symm)
    rw [hx3, map_zero]

/-- Squared-antilinear-composition form of `ker_conjOp_adjoint_mul_adjoint_eq`. -/
theorem ker_comp_adjoint_sq_eq {C : H ≃ₗᵢ⋆[ℂ] H} (hC : IsConjugation C)
    {S : H →L[ℂ] H} (hS : IsTwoCNormalWith C S) (hinj : Function.Injective S) :
    LinearMap.ker (((C : H →L⋆[ℂ] H).comp S.adjoint).comp
        ((C : H →L⋆[ℂ] H).comp S.adjoint) : H →L[ℂ] H).toLinearMap =
      LinearMap.ker (S.adjoint * conjOp C (S.adjoint * S)).toLinearMap := by
  rw [comp_adjoint_sq_eq]
  exact ker_conjOp_adjoint_mul_adjoint_eq hC hS hinj

/-- If `S` is $2$-$C$-normal (for a conjugation `C`) and `S.adjoint` is injective, then
$\ker(C S C) = \ker(C S S^* C S^*)$. -/
theorem ker_conjOp_eq_ker_conjOp_mul_adjoint_mul_adjoint {C : H ≃ₗᵢ⋆[ℂ] H} (hC : IsConjugation C)
    {S : H →L[ℂ] H} (hS : IsTwoCNormalWith C S) (hinj : Function.Injective S.adjoint) :
    LinearMap.ker (conjOp C S).toLinearMap =
      LinearMap.ker (conjOp C (S * S.adjoint) * S.adjoint).toLinearMap := by
  have h2 := (isTwoCNormalWith_iff_conjOp_mul_adjoint hC S).mp hS
  ext x
  simp only [LinearMap.mem_ker, coe_coe, mul_apply_eq_comp, conjOp_apply]
  constructor
  · intro hx
    have hx1 : S (C x) = 0 := C.injective (hx.trans (map_zero C).symm)
    have hx2 : S.adjoint (C (S.adjoint (S (C x)))) = 0 := by rw [hx1, map_zero, map_zero, map_zero]
    have h2x := DFunLike.congr_fun h2 x
    simp only [mul_apply_eq_comp, conjOp_apply] at h2x
    exact h2x.trans hx2
  · intro hx
    have h2x := DFunLike.congr_fun h2 x
    simp only [mul_apply_eq_comp, conjOp_apply] at h2x
    have hx1 : S.adjoint (C (S.adjoint (S (C x)))) = 0 := h2x.symm.trans hx
    have hx2 : C (S.adjoint (S (C x))) = 0 := hinj (hx1.trans (map_zero S.adjoint).symm)
    have hx3 : S.adjoint (S (C x)) = 0 := C.injective (hx2.trans (map_zero C).symm)
    have hx4 : S (C x) = 0 := hinj (hx3.trans (map_zero S.adjoint).symm)
    rw [hx4, map_zero]

/-- A bounded linear operator `T : H →L[ℂ] H` is *bounded below* if `0` is not in its
approximate-point spectrum, equivalently if there exists `c > 0` such that
`c * ‖x‖ ≤ ‖T x‖` for all `x : H`. -/
def IsBoundedBelow (T : H →L[ℂ] H) : Prop :=
  (0 : ℂ) ∉ T.approximatePointSpectrum

omit [CompleteSpace H] in
/-- Definitional expansion of `IsBoundedBelow`. -/
theorem isBoundedBelow_def (T : H →L[ℂ] H) :
    IsBoundedBelow T = ((0 : ℂ) ∉ T.approximatePointSpectrum) := by rfl

omit [CompleteSpace H] in
/-- Approximate-point-spectrum characterization of `IsBoundedBelow`. -/
theorem isBoundedBelow_iff_notMem_approximatePointSpectrum (T : H →L[ℂ] H) :
    IsBoundedBelow T ↔ (0 : ℂ) ∉ T.approximatePointSpectrum := by exact Iff.rfl

omit [CompleteSpace H] in
/-- Lower-bound characterization of `IsBoundedBelow`. -/
@[grind =]
theorem isBoundedBelow_iff {T : H →L[ℂ] H} :
    IsBoundedBelow T ↔ ∃ c : ℝ, 0 < c ∧ ∀ x : H, c * ‖x‖ ≤ ‖T x‖ := by
  simpa only [IsBoundedBelow, zero_smul, sub_zero] using T.notMem_approximatePointSpectrum_iff 0

omit [CompleteSpace H] in
private theorem isBoundedBelow_of_comp_le {A B : H →L[ℂ] H} (hAB : IsBoundedBelow (A * B)) :
    IsBoundedBelow B := by
  rw [isBoundedBelow_iff] at hAB ⊢
  obtain ⟨c, hc, hbound⟩ := hAB
  refine ⟨c / (‖A‖ + 1), div_pos hc (by positivity), fun x ↦ ?_⟩
  have h1 : c * ‖x‖ ≤ (‖A‖ + 1) * ‖B x‖ := by
    calc
      c * ‖x‖ ≤ ‖(A * B) x‖ := hbound x
      _ = ‖A (B x)‖ := rfl
      _ ≤ ‖A‖ * ‖B x‖ := A.le_opNorm (B x)
      _ ≤ (‖A‖ + 1) * ‖B x‖ := by gcongr; linarith
  exact (div_mul_eq_mul_div c (‖A‖ + 1) ‖x‖).le.trans
    ((div_le_iff₀ (by positivity : 0 < ‖A‖ + 1)).mpr (by linarith))

/-- For a conjugation `C` and $2$-$C$-normal operator `S`, if `S * S.adjoint * conjOp C S.adjoint`
is bounded below, then `S` is bounded below. -/
theorem isBoundedBelow_of_isBoundedBelow_mul_conjOp_adjoint {C : H ≃ₗᵢ⋆[ℂ] H}
    (hC : IsConjugation C) {S : H →L[ℂ] H} (hS : IsTwoCNormalWith C S)
    (hbb : IsBoundedBelow (S * S.adjoint * conjOp C S.adjoint)) : IsBoundedBelow S := by
  have h2 := congrArg (conjOp C) ((isTwoCNormalWith_iff_conjOp_mul_adjoint hC S).mp hS)
  simp only [hC.conjOp_mul, conjOp_conjOp hC] at h2
  rw [h2, ← mul_assoc] at hbb
  exact isBoundedBelow_of_comp_le (A := conjOp C S.adjoint * S.adjoint) (B := S) hbb

/-- If `conjOp C S.adjoint * S.adjoint * S` is bounded below, then `S` is bounded below. -/
theorem isBoundedBelow_of_isBoundedBelow_conjOp_adjoint_mul (C : H ≃ₗᵢ⋆[ℂ] H)
    {S : H →L[ℂ] H} (hbb : IsBoundedBelow (conjOp C S.adjoint * S.adjoint * S)) :
    IsBoundedBelow S :=
  isBoundedBelow_of_comp_le (A := conjOp C S.adjoint * S.adjoint) (B := S) hbb

/-- If `S` is $2$-$C$-normal (for a conjugation `C`) and either `S * S.adjoint * conjOp C S.adjoint`
or `conjOp C S.adjoint * S.adjoint * S` is bounded below, then `S` is bounded below. -/
theorem isBoundedBelow_of_isBoundedBelow_or {C : H ≃ₗᵢ⋆[ℂ] H} (hC : IsConjugation C)
    {S : H →L[ℂ] H} (hS : IsTwoCNormalWith C S)
    (hbb : IsBoundedBelow (S * S.adjoint * conjOp C S.adjoint) ∨
      IsBoundedBelow (conjOp C S.adjoint * S.adjoint * S)) : IsBoundedBelow S := by
  rcases hbb with hbb | hbb
  · exact isBoundedBelow_of_isBoundedBelow_mul_conjOp_adjoint hC hS hbb
  · exact isBoundedBelow_of_isBoundedBelow_conjOp_adjoint_mul C hbb

/-- If `S` is invertible and $2$-$C$-normal (for a conjugation `C`), then `S` is bounded below
if and only if `S.adjoint` is bounded below. -/
theorem isBoundedBelow_iff_isBoundedBelow_adjoint {C : H ≃ₗᵢ⋆[ℂ] H} (hC : IsConjugation C)
    {S : H →L[ℂ] H} (hUnit : IsUnit S) (hS : IsTwoCNormalWith C S) :
    IsBoundedBelow S ↔ IsBoundedBelow S.adjoint := by
  have hAdjUnit : IsUnit S.adjoint := isUnit_adjoint_iff.mpr hUnit
  have h2 := (isTwoCNormalWith_iff_conjOp_mul_adjoint hC S).mp hS
  have h2conj := congrArg (conjOp C) h2
  simp only [hC.conjOp_mul, conjOp_conjOp hC] at h2conj
  have hSSadjUnit : IsUnit (S * S.adjoint) := hUnit.mul hAdjUnit
  have hid1 :
      conjOp C S.adjoint = Ring.inverse (S * S.adjoint) * (conjOp C S.adjoint * S.adjoint) * S := by
    calc
      conjOp C S.adjoint
        = (Ring.inverse (S * S.adjoint) * (S * S.adjoint)) * conjOp C S.adjoint := by
          rw [Ring.inverse_mul_cancel _ hSSadjUnit, one_mul]
      _ = Ring.inverse (S * S.adjoint) * (S * S.adjoint * conjOp C S.adjoint) := by rw [mul_assoc]
      _ = Ring.inverse (S * S.adjoint) * (conjOp C S.adjoint * S.adjoint) * S := by
          rw [h2conj]; simp only [mul_assoc]
  have hid2 :
      conjOp C S =
        conjOp C (Ring.inverse S.adjoint) * Ring.inverse S.adjoint *
          conjOp C (S * S.adjoint) * S.adjoint := by
    have hL :
        conjOp C (Ring.inverse S.adjoint) * Ring.inverse S.adjoint *
            (S.adjoint * conjOp C (S.adjoint * S)) = conjOp C S := by
      calc
        conjOp C (Ring.inverse S.adjoint) * Ring.inverse S.adjoint *
            (S.adjoint * conjOp C (S.adjoint * S))
          = conjOp C (Ring.inverse S.adjoint) * (Ring.inverse S.adjoint * S.adjoint) *
              conjOp C (S.adjoint * S) := by simp only [mul_assoc]
        _ = conjOp C (Ring.inverse S.adjoint) * (conjOp C S.adjoint * conjOp C S) := by
            rw [Ring.inverse_mul_cancel S.adjoint hAdjUnit, mul_one, hC.conjOp_mul]
        _ = (conjOp C (Ring.inverse S.adjoint) * conjOp C S.adjoint) * conjOp C S := by
            rw [mul_assoc]
        _ = conjOp C S := by
            rw [← hC.conjOp_mul, Ring.inverse_mul_cancel S.adjoint hAdjUnit, hC.conjOp_one,
              one_mul]
    rw [← h2] at hL
    simpa only [mul_assoc] using hL.symm
  constructor
  · intro hbb
    rw [isBoundedBelow_iff] at hbb ⊢
    obtain ⟨c, hc, hbound⟩ := hbb
    let A := conjOp C (Ring.inverse S.adjoint) * Ring.inverse S.adjoint * conjOp C (S * S.adjoint)
    let M : ℝ := ‖A‖ + 1
    refine ⟨c / M, div_pos hc (by positivity), fun x ↦ ?_⟩
    have hMpos : 0 < M := by positivity
    have hnorm : ‖conjOp C S x‖ = ‖S (C x)‖ := by rw [conjOp_apply, C.norm_map]
    have hstep : c * ‖x‖ ≤ M * ‖S.adjoint x‖ := by
      calc
        c * ‖x‖ = c * ‖C x‖ := by rw [C.norm_map]
        _ ≤ ‖S (C x)‖ := hbound (C x)
        _ = ‖conjOp C S x‖ := hnorm.symm
        _ = ‖(A * S.adjoint) x‖ := by rw [← hid2]
        _ = ‖A (S.adjoint x)‖ := rfl
        _ ≤ ‖A‖ * ‖S.adjoint x‖ := A.le_opNorm (S.adjoint x)
        _ ≤ M * ‖S.adjoint x‖ := by gcongr; linarith
    exact (div_mul_eq_mul_div c M ‖x‖).le.trans ((div_le_iff₀ hMpos).mpr (by linarith))
  · intro hbb
    rw [isBoundedBelow_iff] at hbb ⊢
    obtain ⟨c, hc, hbound⟩ := hbb
    let B := Ring.inverse (S * S.adjoint) * (conjOp C S.adjoint * S.adjoint)
    let M : ℝ := ‖B‖ + 1
    refine ⟨c / M, div_pos hc (by positivity), fun x ↦ ?_⟩
    have hMpos : 0 < M := by positivity
    have hnorm : ‖conjOp C S.adjoint x‖ = ‖S.adjoint (C x)‖ := by rw [conjOp_apply, C.norm_map]
    have hstep : c * ‖x‖ ≤ M * ‖S x‖ := by
      calc
        c * ‖x‖ = c * ‖C x‖ := by rw [C.norm_map]
        _ ≤ ‖S.adjoint (C x)‖ := hbound (C x)
        _ = ‖conjOp C S.adjoint x‖ := hnorm.symm
        _ = ‖(B * S) x‖ := by rw [← hid1]
        _ = ‖B (S x)‖ := rfl
        _ ≤ ‖B‖ * ‖S x‖ := B.le_opNorm (S x)
        _ ≤ M * ‖S x‖ := by gcongr; linarith
    exact (div_mul_eq_mul_div c M ‖x‖).le.trans ((div_le_iff₀ hMpos).mpr (by linarith))

end PolarSpectral

end Papers.arxiv_2510_06883
