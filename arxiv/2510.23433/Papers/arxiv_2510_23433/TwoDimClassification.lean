module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anti Maria Aader, Viktor Abramov, Olga
   Liivapuu, "Associative ternary algebras and ternary Lie algebras at cube roots of unity",
   arXiv:2510.23433, https://arxiv.org/abs/2510.23433v1. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Papers.arxiv_2510_23433.TwoDimInvariants
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.FiniteDimensional.Defs

/-!
# Complete Classification of 2-Dimensional Ternary `ω`-Lie Algebras

Formalization of the sharp repair of Theorem 2 (`arXiv:2510.23433v1`, Section 5A, lines 523–546)
and the complete exclusive classification of 2-dimensional `ℂ`-linear ternary `ω`-Lie algebras under
standard Lean axioms on canonical `Mathlib` and `PaperLib` carriers:

- **Sharp Repair of Theorem 2** (`twoDim_equiv_typesI_to_IV_iff`): a 2-dimensional
  `ComplexTernaryOmegaLieAlgebra ω L` is isomorphic to one of `TwoDimTypeI..IV ω` if and only if
  its characteristic `(1, 1)`-matrix `twoDimCharMatrix b` lies in `sl₂(ℂ) ∪ ℂ · I₂`, i.e.,
  `(twoDimCharMatrix b).trace = 0 ∨ ∃ μ : ℂ, twoDimCharMatrix b = μ • 1`.
- **Complete Classification** (`twoDim_complete_classification`, `twoDimTypeV_equiv_iff`): every
  2-dimensional `ComplexTernaryOmegaLieAlgebra ω L` is isomorphic to **exclusively one** of
  `TwoDimTypeI ω`, `TwoDimTypeII ω`, `TwoDimTypeIII ω`, `TwoDimTypeIV ω`, or `TwoDimTypeV ω κ` for
  a unique `κ : ℂ` (namely `det(twoDimCharMatrix b) / (trace(twoDimCharMatrix b)) ^ 2`).

## Main declarations

- `Papers.arxiv_2510_23433.twoDim_equiv_typesI_to_IV_iff`
- `Papers.arxiv_2510_23433.twoDimTypeV_equiv_iff`
- `Papers.arxiv_2510_23433.twoDim_complete_classification`

## Source correspondence & errata

`preprint.tex` (`arXiv:2510.23433v1`), Section 5A, lines 523–546.
See `README.md#formalization-notes` for Theorem 2 (`TwoDimModel ω 1 0 0 0` counterexample and
sharp `sl₂(ℂ) ∪ ℂ · I₂` / `TwoDimTypeV` repair).
-/

public section

namespace Papers.arxiv_2510_23433

open Complex BigOperators

/-! ### Part 1: Sharp Repair of Theorem 2 (`sl₂(ℂ) ∪ ℂ · I₂` Characterization) -/

private lemma exists_non_eigenvector_of_not_smul_one (M : Matrix (Fin 2) (Fin 2) ℂ)
    (hns : ¬ ∃ μ : ℂ, M = μ • (1 : Matrix (Fin 2) (Fin 2) ℂ)) :
    ∃ u0 u1 : ℂ, u0 * (M 1 0 * u0 + M 1 1 * u1) - u1 * (M 0 0 * u0 + M 0 1 * u1) ≠ 0 := by
  have hnot : M 1 0 ≠ 0 ∨ M 0 1 ≠ 0 ∨ M 0 0 ≠ M 1 1 := by
    by_contra h
    push Not at h
    apply hns
    refine ⟨M 0 0, ?_⟩
    ext i j; fin_cases i <;> fin_cases j <;> simp [h.1, h.2.1, h.2.2]
  by_cases h10 : M 1 0 ≠ 0
  · exact ⟨1, 0, by simp [h10]⟩
  · push Not at h10
    by_cases h01 : M 0 1 ≠ 0
    · exact ⟨0, 1, by simp [h01]⟩
    · push Not at h01
      have hdiag : M 0 0 ≠ M 1 1 := by
        rcases hnot with h | h | h
        · exact absurd h10 h
        · exact absurd h01 h
        · exact h
      refine ⟨1, 1, ?_⟩
      simp only [h10, h01, add_zero, one_mul, mul_one]
      have hsub : (0 : ℂ) + M 1 1 - M 0 0 = M 1 1 - M 0 0 := by ring
      rw [hsub]
      exact sub_ne_zero.mpr hdiag.symm

private lemma mat2_conj_of_mul_eq {M P N : Matrix (Fin 2) (Fin 2) ℂ}
    (hP : P.det ≠ 0) (hMP : M * P = P * N) : P⁻¹ * M * P = N := by
  rw [Matrix.mul_assoc, hMP, ← Matrix.mul_assoc,
    Matrix.nonsing_inv_mul P (isUnit_iff_ne_zero.mpr hP), Matrix.one_mul]

private lemma twoDimCharMatrix_scaleBasis {ω : ℂ} {L : Type*} [AddCommGroup L] [Module ℂ L]
    [ComplexTernaryOmegaLieAlgebra ω L] (b : Module.Basis (Fin 2) ℂ L) (t : ℂ) (ht : t ≠ 0) :
    twoDimCharMatrix (basisChangeComplex b
      (Matrix.GeneralLinearGroup.mkOfDetNeZero (t • (1 : Matrix (Fin 2) (Fin 2) ℂ))
        (by
          rw [Matrix.det_smul, Fintype.card_fin, Matrix.det_one, mul_one]
          exact pow_ne_zero 2 ht))) =
      t ^ 2 • twoDimCharMatrix b := by
  let A := Matrix.GeneralLinearGroup.mkOfDetNeZero (t • (1 : Matrix (Fin 2) (Fin 2) ℂ))
    (by rw [Matrix.det_smul, Fintype.card_fin, Matrix.det_one, mul_one]; exact pow_ne_zero 2 ht)
  have hA : (A : Matrix (Fin 2) (Fin 2) ℂ) = t • 1 := rfl
  have hdet : (A : Matrix (Fin 2) (Fin 2) ℂ).det = t ^ 2 := by
    rw [hA, Matrix.det_smul, Fintype.card_fin, Matrix.det_one, mul_one]
  have hinv : (A : Matrix (Fin 2) (Fin 2) ℂ)⁻¹ = t⁻¹ • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    apply Matrix.inv_eq_right_inv
    rw [hA, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul, mul_inv_cancel₀ ht,
      one_smul]
  rw [twoDimCharMatrix_basisChangeComplex, hdet, hinv, hA]
  simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, smul_smul]
  rw [mul_inv_cancel₀ ht, mul_one]

private lemma twoDim_equiv_model_of_charMatrix {ω : ℂ} {L : Type*} [AddCommGroup L]
    [Module ℂ L] [ComplexTernaryOmegaLieAlgebra ω L] (b : Module.Basis (Fin 2) ℂ L)
    (a b₁ c d : ℂ)
    (h : twoDimCharMatrix b = Matrix.of fun i j ↦ match i, j with
      | 0, 0 => a | 0, 1 => -c | 1, 0 => b₁ | 1, 1 => -d) :
    Nonempty (ComplexTernaryOmegaLieEquiv L (TwoDimModel ω a b₁ c d)) := by
  have h00 : structureConstants b 0 1 0 0 = a := by
    rw [← twoDimCharMatrix_apply_zero_zero, h]; rfl
  have h01 : structureConstants b 0 1 0 1 = b₁ := by
    rw [← twoDimCharMatrix_apply_one_zero, h]; rfl
  have h10 : structureConstants b 1 0 1 0 = c := by
    have := congrArg (fun x ↦ -x) (by rw [← twoDimCharMatrix_apply_zero_one, h]; rfl :
      -structureConstants b 1 0 1 0 = -c)
    simpa using this
  have h11 : structureConstants b 1 0 1 1 = d := by
    have := congrArg (fun x ↦ -x) (by rw [← twoDimCharMatrix_apply_one_one, h]; rfl :
      -structureConstants b 1 0 1 1 = -d)
    simpa using this
  refine ⟨equivTwoDimModelOfBr b ?_ ?_⟩
  · rw [br_basis_eq_sum_structureConstants b 0 1 0, Fin.sum_univ_two, h00, h01]
  · rw [br_basis_eq_sum_structureConstants b 1 0 1, Fin.sum_univ_two, h10, h11]

private lemma twoDim_charMatrix_normal_form_of_trace_zero {ω : ℂ} {L : Type*} [AddCommGroup L]
    [Module ℂ L] [ComplexTernaryOmegaLieAlgebra ω L] (b : Module.Basis (Fin 2) ℂ L)
    (htr : (twoDimCharMatrix b).trace = 0) :
    Nonempty (ComplexTernaryOmegaLieEquiv L (TwoDimTypeI ω)) ∨
      Nonempty (ComplexTernaryOmegaLieEquiv L (TwoDimTypeII ω)) ∨
      Nonempty (ComplexTernaryOmegaLieEquiv L (TwoDimTypeIII ω)) := by
  let M := twoDimCharMatrix b
  have hMd : M 1 1 = -M 0 0 := by
    have := htr
    rw [Matrix.trace_fin_two] at this
    linear_combination this
  by_cases hM0 : M = 0
  · left
    refine twoDim_equiv_model_of_charMatrix b 0 0 0 0 ?_
    rw [show twoDimCharMatrix b = 0 from hM0]
    ext i j; fin_cases i <;> fin_cases j <;> simp
  · have hns : ¬ ∃ μ : ℂ, M = μ • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
      rintro ⟨μ, hμ⟩
      have htrμ : 2 * μ = 0 := by
        have := htr
        rw [show twoDimCharMatrix b = M from rfl, hμ, Matrix.trace_fin_two] at this
        simpa [two_mul] using this
      have hμ0 : μ = 0 := (mul_eq_zero.mp htrμ).resolve_left (by norm_num)
      exact hM0 (by rw [hμ, hμ0, zero_smul])
    obtain ⟨u0, u1, hu⟩ := exists_non_eigenvector_of_not_smul_one M hns
    let v0 : ℂ := M 0 0 * u0 + M 0 1 * u1
    let v1 : ℂ := M 1 0 * u0 + M 1 1 * u1
    let P : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun i j ↦ match i, j with
      | 0, 0 => u0 | 0, 1 => v0 | 1, 0 => u1 | 1, 1 => v1
    have hPne : P.det ≠ 0 := by
      have hPd : P.det = u0 * (M 1 0 * u0 + M 1 1 * u1) - u1 * (M 0 0 * u0 + M 0 1 * u1) := by
        simp [P, v0, v1, Matrix.det_fin_two]; ring
      rw [hPd]; exact hu
    by_cases hdet : M.det = 0
    · right; right
      have hdet' : M 0 0 * M 1 1 - M 0 1 * M 1 0 = 0 := by
        rw [← Matrix.det_fin_two M]; exact hdet
      let N : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun i j ↦ match i, j with
        | 0, 0 => 0 | 0, 1 => 0 | 1, 0 => 1 | 1, 1 => 0
      have hMP : M * P = P * N := by
        ext i j; fin_cases i <;> fin_cases j <;>
          simp [P, N, v0, v1, Matrix.mul_apply, Fin.sum_univ_two]
        · linear_combination -u0 * hdet' + (M 0 0 * u0 + M 0 1 * u1) * hMd
        · linear_combination (M 1 0 * u0 + M 1 1 * u1) * hMd - u1 * hdet'
      have hPMP := mat2_conj_of_mul_eq hPne hMP
      obtain ⟨t, ht⟩ := IsAlgClosed.isSquare (k := ℂ) P.det⁻¹
      have ht0 : t ≠ 0 := by
        intro h0; rw [h0, mul_zero] at ht; exact inv_ne_zero hPne ht
      let A1 := Matrix.GeneralLinearGroup.mkOfDetNeZero P hPne
      let A2 := Matrix.GeneralLinearGroup.mkOfDetNeZero (t • (1 : Matrix (Fin 2) (Fin 2) ℂ))
        (by
          rw [Matrix.det_smul, Fintype.card_fin, Matrix.det_one, mul_one]
          exact pow_ne_zero 2 ht0)
      refine twoDim_equiv_model_of_charMatrix (basisChangeComplex (basisChangeComplex b A1) A2)
        0 1 0 0 ?_
      rw [twoDimCharMatrix_scaleBasis (basisChangeComplex b A1) t ht0,
        twoDimCharMatrix_basisChangeComplex]
      change t ^ 2 • (P.det • (P⁻¹ * M * P)) = _
      rw [hPMP, smul_smul]
      have ht2 : t ^ 2 * P.det = 1 := by
        rw [pow_two, ← ht, inv_mul_cancel₀ hPne]
      ext i j; fin_cases i <;> fin_cases j <;> simp [N, ht2]
    · right; left
      obtain ⟨r, hr⟩ := IsAlgClosed.isSquare (k := ℂ) M.det
      have hr0 : r ≠ 0 := by
        intro h0; rw [h0, mul_zero] at hr; exact hdet hr
      have hr2 : r ^ 2 = M.det := by rw [pow_two]; exact hr.symm
      have hdet' : M 0 0 * M 1 1 - M 0 1 * M 1 0 = r ^ 2 := by
        rw [← Matrix.det_fin_two M, hr2]
      let N : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun i j ↦ match i, j with
        | 0, 0 => 0 | 0, 1 => -(r ^ 2) | 1, 0 => 1 | 1, 1 => 0
      have hMP : M * P = P * N := by
        ext i j; fin_cases i <;> fin_cases j <;>
          simp [P, N, v0, v1, Matrix.mul_apply, Fin.sum_univ_two]
        · linear_combination -u0 * hdet' + (M 0 0 * u0 + M 0 1 * u1) * hMd
        · linear_combination (M 1 0 * u0 + M 1 1 * u1) * hMd - u1 * hdet'
      have hPMP := mat2_conj_of_mul_eq hPne hMP
      let D : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun i j ↦ match i, j with
        | 0, 0 => r | 0, 1 => 0 | 1, 0 => 0 | 1, 1 => 1
      have hDdet : D.det = r := by simp [D, Matrix.det_fin_two]
      have hDne : D.det ≠ 0 := by rw [hDdet]; exact hr0
      let Dinv : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun i j ↦ match i, j with
        | 0, 0 => r⁻¹ | 0, 1 => 0 | 1, 0 => 0 | 1, 1 => 1
      have hDD : D * Dinv = 1 := by
        ext i j; fin_cases i <;> fin_cases j <;>
          simp [D, Dinv, Matrix.mul_apply, Fin.sum_univ_two, hr0]
      obtain ⟨t, ht⟩ := IsAlgClosed.isSquare (k := ℂ) ((P.det * r ^ 2)⁻¹)
      have ht0 : t ≠ 0 := by
        intro h0; rw [h0, mul_zero] at ht
        exact inv_ne_zero (mul_ne_zero hPne (pow_ne_zero 2 hr0)) ht
      let A1 := Matrix.GeneralLinearGroup.mkOfDetNeZero P hPne
      let A2 := Matrix.GeneralLinearGroup.mkOfDetNeZero D hDne
      let A3 := Matrix.GeneralLinearGroup.mkOfDetNeZero (t • (1 : Matrix (Fin 2) (Fin 2) ℂ))
        (by
          rw [Matrix.det_smul, Fintype.card_fin, Matrix.det_one, mul_one]
          exact pow_ne_zero 2 ht0)
      let b' := basisChangeComplex (basisChangeComplex (basisChangeComplex b A1) A2) A3
      refine twoDim_equiv_model_of_charMatrix b' 0 1 1 0 ?_
      rw [twoDimCharMatrix_scaleBasis (basisChangeComplex (basisChangeComplex b A1) A2) t ht0,
        twoDimCharMatrix_basisChangeComplex, twoDimCharMatrix_basisChangeComplex]
      change t ^ 2 • (D.det • (D⁻¹ * (P.det • (P⁻¹ * M * P)) * D)) = _
      rw [hPMP, Matrix.mul_smul, Matrix.smul_mul, smul_smul, smul_smul, hDdet,
        Matrix.inv_eq_right_inv hDD]
      have htr : t ^ 2 * r ^ 2 * P.det = 1 := by
        have ht2 : t ^ 2 = (P.det * r ^ 2)⁻¹ := by rw [pow_two]; exact ht.symm
        rw [ht2]; field_simp [hPne, hr0]
      ext i j; fin_cases i <;> fin_cases j
      · simp [N, D, Dinv, Matrix.mul_apply, Fin.sum_univ_two]
      · simp only [N, D, Dinv, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
          Matrix.smul_apply, smul_eq_mul, mul_zero, zero_mul, add_zero, zero_add, mul_one, mul_neg]
        calc -(t ^ 2 * r * P.det * (r⁻¹ * r ^ 2))
          _ = -(t ^ 2 * r ^ 2 * P.det * (r * r⁻¹)) := by ring
          _ = -1 := by rw [htr, mul_inv_cancel₀ hr0, mul_one]
      · simp only [N, D, Dinv, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
          Matrix.smul_apply, smul_eq_mul, mul_zero, zero_mul, add_zero, zero_add, one_mul]
        linear_combination htr
      · simp [N, D, Dinv, Matrix.mul_apply, Fin.sum_univ_two]

private lemma twoDim_equiv_typeIV_of_smul_one {ω : ℂ} {L : Type*} [AddCommGroup L]
    [Module ℂ L] [ComplexTernaryOmegaLieAlgebra ω L] (b : Module.Basis (Fin 2) ℂ L)
    {μ : ℂ} (hμ : twoDimCharMatrix b = μ • (1 : Matrix (Fin 2) (Fin 2) ℂ)) :
    Nonempty (ComplexTernaryOmegaLieEquiv L (TwoDimTypeI ω)) ∨
      Nonempty (ComplexTernaryOmegaLieEquiv L (TwoDimTypeIV ω)) := by
  by_cases h0 : μ = 0
  · left
    refine twoDim_equiv_model_of_charMatrix b 0 0 0 0 ?_
    rw [hμ, h0, zero_smul]
    ext i j; fin_cases i <;> fin_cases j <;> simp
  · right
    obtain ⟨t, ht⟩ := IsAlgClosed.isSquare (k := ℂ) μ⁻¹
    have ht0 : t ≠ 0 := by
      intro h0t; rw [h0t, mul_zero] at ht; exact inv_ne_zero h0 ht
    let A := Matrix.GeneralLinearGroup.mkOfDetNeZero (t • (1 : Matrix (Fin 2) (Fin 2) ℂ))
      (by
        rw [Matrix.det_smul, Fintype.card_fin, Matrix.det_one, mul_one]
        exact pow_ne_zero 2 ht0)
    refine twoDim_equiv_model_of_charMatrix (basisChangeComplex b A) 1 0 0 (-1) ?_
    rw [twoDimCharMatrix_scaleBasis b t ht0, hμ, smul_smul]
    have ht2 : t ^ 2 * μ = 1 := by
      rw [pow_two, ← ht, inv_mul_cancel₀ h0]
    ext i j; fin_cases i <;> fin_cases j <;> simp [ht2]

/-- **Sharp Repair of Theorem 2**: A 2-dimensional `ComplexTernaryOmegaLieAlgebra` `L` is
isomorphic to one of the four algebras `TwoDimTypeI..IV ω` from Table I–IV of `arXiv:2510.23433v1`
if and only if its characteristic `(1, 1)`-matrix lies in `sl₂(ℂ) ∪ ℂ · I₂`, i.e.,
`(twoDimCharMatrix b).trace = 0 ∨ ∃ μ : ℂ, twoDimCharMatrix b = μ • 1`. -/
theorem twoDim_equiv_typesI_to_IV_iff {ω : ℂ} {L : Type*} [AddCommGroup L] [Module ℂ L]
    [ComplexTernaryOmegaLieAlgebra ω L] (b : Module.Basis (Fin 2) ℂ L) :
    (Nonempty (ComplexTernaryOmegaLieEquiv L (TwoDimTypeI ω)) ∨
      Nonempty (ComplexTernaryOmegaLieEquiv L (TwoDimTypeII ω)) ∨
      Nonempty (ComplexTernaryOmegaLieEquiv L (TwoDimTypeIII ω)) ∨
      Nonempty (ComplexTernaryOmegaLieEquiv L (TwoDimTypeIV ω))) ↔
      ((twoDimCharMatrix b).trace = 0 ∨
        ∃ μ : ℂ, twoDimCharMatrix b = μ • (1 : Matrix (Fin 2) (Fin 2) ℂ)) := by
  have hω := TernaryOmegaLieAlgebra.isPrimitiveRoot_omega (ω := ω) (L := L)
  constructor
  · rintro (h | h | h | h)
    · obtain ⟨e⟩ := h
      right
      have h0 : twoDimCharMatrix (twoDimBasis ω 0 0 0 0) = (0 : ℂ) • 1 := by
        ext i j; fin_cases i <;> fin_cases j <;> simp
      have h' := (@twoDimCharMatrix_exists_smul_one_iff_of_equiv ω L (TwoDimTypeI ω)
        _ _ inferInstance _ _ (twoDimModelOmegaLie hω 0 0 0 0)
        (equivCastTernar rfl (twoDimModelOmegaLie_toTernar hω 0 0 0 0).symm e)
        b (twoDimBasis ω 0 0 0 0)).mpr
      rw [twoDimCharMatrix_model_eq] at h'
      exact h' ⟨0, h0⟩
    · obtain ⟨e⟩ := h
      left
      have h' := (@twoDimCharMatrix_trace_eq_zero_iff_of_equiv ω L (TwoDimTypeII ω)
        _ _ inferInstance _ _ (twoDimModelOmegaLie hω 0 1 1 0)
        (equivCastTernar rfl (twoDimModelOmegaLie_toTernar hω 0 1 1 0).symm e)
        b (twoDimBasis ω 0 1 1 0)).mpr
      rw [twoDimCharMatrix_model_eq] at h'
      exact h' (by simp [Matrix.trace_fin_two])
    · obtain ⟨e⟩ := h
      left
      have h' := (@twoDimCharMatrix_trace_eq_zero_iff_of_equiv ω L (TwoDimTypeIII ω)
        _ _ inferInstance _ _ (twoDimModelOmegaLie hω 0 1 0 0)
        (equivCastTernar rfl (twoDimModelOmegaLie_toTernar hω 0 1 0 0).symm e)
        b (twoDimBasis ω 0 1 0 0)).mpr
      rw [twoDimCharMatrix_model_eq] at h'
      exact h' (by simp [Matrix.trace_fin_two])
    · obtain ⟨e⟩ := h
      right
      have h1 : twoDimCharMatrix (twoDimBasis ω 1 0 0 (-1)) = (1 : ℂ) • 1 := by
        ext i j; fin_cases i <;> fin_cases j <;> simp
      have h' := (@twoDimCharMatrix_exists_smul_one_iff_of_equiv ω L (TwoDimTypeIV ω)
        _ _ inferInstance _ _ (twoDimModelOmegaLie hω 1 0 0 (-1))
        (equivCastTernar rfl (twoDimModelOmegaLie_toTernar hω 1 0 0 (-1)).symm e)
        b (twoDimBasis ω 1 0 0 (-1))).mpr
      rw [twoDimCharMatrix_model_eq] at h'
      exact h' ⟨1, h1⟩
  · rintro (htr | ⟨μ, hμ⟩)
    · rcases twoDim_charMatrix_normal_form_of_trace_zero b htr with h1 | h2 | h3
      · exact Or.inl h1
      · exact Or.inr (Or.inl h2)
      · exact Or.inr (Or.inr (Or.inl h3))
    · rcases twoDim_equiv_typeIV_of_smul_one b hμ with h1 | h4
      · exact Or.inl h1
      · exact Or.inr (Or.inr (Or.inr h4))

/-! ### Part 2: Complete Exclusive Classification of 2D Ternary `ω`-Lie Algebras -/

private lemma typeV_charMatrix_trace_ne_zero (ω κ : ℂ) :
    (twoDimCharMatrix (twoDimBasis ω 1 1 κ 0)).trace ≠ 0 := by
  simp [Matrix.trace_fin_two]

private lemma typeV_charMatrix_not_smul_one (ω κ : ℂ) :
    ¬ ∃ μ : ℂ, twoDimCharMatrix (twoDimBasis ω 1 1 κ 0) =
      μ • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  rintro ⟨μ, hμ⟩
  have h10 := congrFun (congrFun hμ 1) 0
  simp at h10

private lemma twoDimTypeV_not_equiv_I_to_IV {ω : ℂ} (hω : IsPrimitiveRoot ω 3) (κ : ℂ) :
    ¬ Nonempty (ComplexTernaryOmegaLieEquiv (TwoDimTypeV ω κ) (TwoDimTypeI ω)) ∧
    ¬ Nonempty (ComplexTernaryOmegaLieEquiv (TwoDimTypeV ω κ) (TwoDimTypeII ω)) ∧
    ¬ Nonempty (ComplexTernaryOmegaLieEquiv (TwoDimTypeV ω κ) (TwoDimTypeIII ω)) ∧
    ¬ Nonempty (ComplexTernaryOmegaLieEquiv (TwoDimTypeV ω κ) (TwoDimTypeIV ω)) := by
  have hnot : ¬ ((twoDimCharMatrix (twoDimBasis ω 1 1 κ 0)).trace = 0 ∨
      ∃ μ : ℂ, twoDimCharMatrix (twoDimBasis ω 1 1 κ 0) =
        μ • (1 : Matrix (Fin 2) (Fin 2) ℂ)) := by
    rintro (htr | hsm)
    · exact typeV_charMatrix_trace_ne_zero ω κ htr
    · exact typeV_charMatrix_not_smul_one ω κ hsm
  have hiff := @twoDim_equiv_typesI_to_IV_iff ω (TwoDimTypeV ω κ) _ _
    (twoDimModelOmegaLie hω 1 1 κ 0) (twoDimBasis ω 1 1 κ 0)
  rw [twoDimCharMatrix_model_eq] at hiff
  have hnone : ¬ (Nonempty (@ComplexTernaryOmegaLieEquiv (TwoDimTypeV ω κ) (TwoDimTypeI ω)
      _ _ (twoDimModelOmegaLie hω 1 1 κ 0).toTernar _ _ inferInstance) ∨
    Nonempty (@ComplexTernaryOmegaLieEquiv (TwoDimTypeV ω κ) (TwoDimTypeII ω)
      _ _ (twoDimModelOmegaLie hω 1 1 κ 0).toTernar _ _ inferInstance) ∨
    Nonempty (@ComplexTernaryOmegaLieEquiv (TwoDimTypeV ω κ) (TwoDimTypeIII ω)
      _ _ (twoDimModelOmegaLie hω 1 1 κ 0).toTernar _ _ inferInstance) ∨
    Nonempty (@ComplexTernaryOmegaLieEquiv (TwoDimTypeV ω κ) (TwoDimTypeIV ω)
      _ _ (twoDimModelOmegaLie hω 1 1 κ 0).toTernar _ _ inferInstance)) :=
    mt hiff.mp hnot
  refine ⟨fun ⟨e⟩ ↦ hnone (Or.inl ⟨equivCastTernar (twoDimModelOmegaLie_toTernar hω 1 1 κ 0).symm
      rfl e⟩),
    fun ⟨e⟩ ↦ hnone (Or.inr (Or.inl ⟨equivCastTernar
      (twoDimModelOmegaLie_toTernar hω 1 1 κ 0).symm rfl e⟩)),
    fun ⟨e⟩ ↦ hnone (Or.inr (Or.inr (Or.inl ⟨equivCastTernar
      (twoDimModelOmegaLie_toTernar hω 1 1 κ 0).symm rfl e⟩))),
    fun ⟨e⟩ ↦ hnone (Or.inr (Or.inr (Or.inr ⟨equivCastTernar
      (twoDimModelOmegaLie_toTernar hω 1 1 κ 0).symm rfl e⟩)))⟩

/-- Two `TwoDimTypeV` algebras `TwoDimTypeV ω κ₁` and `TwoDimTypeV ω κ₂` are isomorphic as
`ComplexTernaryOmegaLieAlgebra`s if and only if `κ₁ = κ₂`. -/
theorem twoDimTypeV_equiv_iff {ω : ℂ} (hω : IsPrimitiveRoot ω 3) (κ₁ κ₂ : ℂ) :
    Nonempty (ComplexTernaryOmegaLieEquiv (TwoDimTypeV ω κ₁) (TwoDimTypeV ω κ₂)) ↔ κ₁ = κ₂ := by
  constructor
  · rintro ⟨e⟩
    have htr : (twoDimCharMatrix (twoDimBasis ω 1 1 κ₁ 0)).trace ≠ 0 :=
      typeV_charMatrix_trace_ne_zero ω κ₁
    have hdiv := (@twoDimCharMatrix_det_div_trace_sq_of_equiv ω
      (TwoDimTypeV ω κ₁) (TwoDimTypeV ω κ₂)
      _ _ (twoDimModelOmegaLie hω 1 1 κ₁ 0) _ _ (twoDimModelOmegaLie hω 1 1 κ₂ 0)
      (modelOmegaEquiv hω e) (twoDimBasis ω 1 1 κ₁ 0) (twoDimBasis ω 1 1 κ₂ 0)
      (by rw [twoDimCharMatrix_model_eq]; exact htr)).2
    rw [twoDimCharMatrix_model_eq hω, twoDimCharMatrix_model_eq hω] at hdiv
    simpa [Matrix.det_fin_two, Matrix.trace_fin_two] using hdiv.symm
  · rintro rfl
    exact ⟨ComplexTernaryOmegaLieEquiv.refl _⟩

private lemma twoDim_equiv_typeV_of_non_sl2_non_scalar {ω : ℂ} {L : Type*} [AddCommGroup L]
    [Module ℂ L] [ComplexTernaryOmegaLieAlgebra ω L] (b : Module.Basis (Fin 2) ℂ L)
    (htr : (twoDimCharMatrix b).trace ≠ 0)
    (hns : ¬ ∃ μ : ℂ, twoDimCharMatrix b = μ • (1 : Matrix (Fin 2) (Fin 2) ℂ)) :
    Nonempty (ComplexTernaryOmegaLieEquiv L
      (TwoDimTypeV ω ((twoDimCharMatrix b).det / (twoDimCharMatrix b).trace ^ 2))) := by
  let M := twoDimCharMatrix b
  let tr := M.trace
  let d := M.det
  have htr_eq : tr = M 0 0 + M 1 1 := Matrix.trace_fin_two M
  have hdet_eq : d = M 0 0 * M 1 1 - M 0 1 * M 1 0 := Matrix.det_fin_two M
  obtain ⟨u0, u1, hu⟩ := exists_non_eigenvector_of_not_smul_one M hns
  let w0 : ℂ := M 0 0 * u0 + M 0 1 * u1 - tr * u0
  let w1 : ℂ := M 1 0 * u0 + M 1 1 * u1 - tr * u1
  let P : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun i j ↦ match i, j with
    | 0, 0 => u0 | 0, 1 => w0 | 1, 0 => u1 | 1, 1 => w1
  have hPdet : P.det ≠ 0 := by
    have hPd : P.det = u0 * (M 1 0 * u0 + M 1 1 * u1) - u1 * (M 0 0 * u0 + M 0 1 * u1) := by
      simp [P, w0, w1, Matrix.det_fin_two]; ring
    rw [hPd]; exact hu
  let N : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun i j ↦ match i, j with
    | 0, 0 => tr | 0, 1 => -d | 1, 0 => 1 | 1, 1 => 0
  have hMP : M * P = P * N := by
    ext i j; fin_cases i <;> fin_cases j
    · simp only [P, N, w0, w1, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Fin.isValue,
        Fin.mk_zero]
      ring
    · simp only [P, N, w0, w1, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Fin.isValue,
        mul_neg, mul_zero, add_zero]
      have hch0 : M 0 0 * (M 0 0 * u0 + M 0 1 * u1 - tr * u0) +
          M 0 1 * (M 1 0 * u0 + M 1 1 * u1 - tr * u1) = -(u0 * d) := by
        rw [htr_eq, hdet_eq]; ring
      exact hch0
    · simp only [P, N, w0, w1, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Fin.isValue,
        Fin.mk_one]
      ring
    · simp only [P, N, w0, w1, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Fin.isValue,
        mul_neg, mul_zero, add_zero]
      have hch1 : M 1 0 * (M 0 0 * u0 + M 0 1 * u1 - tr * u0) +
          M 1 1 * (M 1 0 * u0 + M 1 1 * u1 - tr * u1) = -(u1 * d) := by
        rw [htr_eq, hdet_eq]; ring
      exact hch1
  have hPMP := mat2_conj_of_mul_eq hPdet hMP
  let D : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun i j ↦ match i, j with
    | 0, 0 => tr | 0, 1 => 0 | 1, 0 => 0 | 1, 1 => 1
  have hDdet : D.det = tr := by simp [D, Matrix.det_fin_two]
  have hDne : D.det ≠ 0 := by rw [hDdet]; exact htr
  let Dinv : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun i j ↦ match i, j with
    | 0, 0 => tr⁻¹ | 0, 1 => 0 | 1, 0 => 0 | 1, 1 => 1
  have hDD : D * Dinv = 1 := by
    ext i j; fin_cases i <;> fin_cases j
    · simp only [D, Dinv, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
        mul_zero, add_zero, Matrix.one_apply_eq]
      exact mul_inv_cancel₀ htr
    · simp [D, Dinv, Matrix.mul_apply, Fin.sum_univ_two]
    · simp [D, Dinv, Matrix.mul_apply, Fin.sum_univ_two]
    · simp [D, Dinv, Matrix.mul_apply, Fin.sum_univ_two]
  obtain ⟨t, ht⟩ := IsAlgClosed.isSquare (k := ℂ) ((P.det * tr ^ 2)⁻¹)
  have ht0 : t ≠ 0 := by
    intro h0; rw [h0, mul_zero] at ht
    exact inv_ne_zero (mul_ne_zero hPdet (pow_ne_zero 2 htr)) ht
  let A1 := Matrix.GeneralLinearGroup.mkOfDetNeZero P hPdet
  let A2 := Matrix.GeneralLinearGroup.mkOfDetNeZero D hDne
  let A3 := Matrix.GeneralLinearGroup.mkOfDetNeZero (t • (1 : Matrix (Fin 2) (Fin 2) ℂ))
    (by
      rw [Matrix.det_smul, Fintype.card_fin, Matrix.det_one, mul_one]
      exact pow_ne_zero 2 ht0)
  let b' := basisChangeComplex (basisChangeComplex (basisChangeComplex b A1) A2) A3
  refine twoDim_equiv_model_of_charMatrix b' 1 1 (d / tr ^ 2) 0 ?_
  rw [twoDimCharMatrix_scaleBasis (basisChangeComplex (basisChangeComplex b A1) A2) t ht0,
    twoDimCharMatrix_basisChangeComplex, twoDimCharMatrix_basisChangeComplex]
  change t ^ 2 • (D.det • (D⁻¹ * (P.det • (P⁻¹ * M * P)) * D)) = _
  rw [hPMP, Matrix.mul_smul, Matrix.smul_mul, smul_smul, smul_smul, hDdet,
    Matrix.inv_eq_right_inv hDD]
  have ht2 : t ^ 2 * tr ^ 2 * P.det = 1 := by
    have ht' : t ^ 2 = (P.det * tr ^ 2)⁻¹ := by rw [pow_two]; exact ht.symm
    rw [ht']; field_simp [hPdet, htr]; exact div_self htr
  ext i j; fin_cases i <;> fin_cases j
  · simp only [N, D, Dinv, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.smul_apply,
      smul_eq_mul, mul_zero, zero_mul, add_zero]
    calc t ^ 2 * tr * P.det * (tr⁻¹ * tr * tr)
      _ = (t ^ 2 * tr ^ 2 * P.det) * (tr * tr⁻¹) := by ring
      _ = 1 := by rw [ht2, mul_inv_cancel₀ htr, mul_one]
  · simp only [N, D, Dinv, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.smul_apply,
      smul_eq_mul, mul_zero, zero_mul, add_zero, zero_add, mul_one, mul_neg]
    calc -(t ^ 2 * tr * P.det * (tr⁻¹ * d))
      _ = -((t ^ 2 * tr ^ 2 * P.det) * (d / tr ^ 2)) := by field_simp [htr]
      _ = -(d / tr ^ 2) := by rw [ht2, one_mul]
  · simp only [N, D, Dinv, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.smul_apply,
      smul_eq_mul, mul_zero, zero_mul, add_zero, zero_add, one_mul]
    linear_combination ht2
  · simp [N, D, Dinv, Matrix.mul_apply, Fin.sum_univ_two]

/-- **Complete Classification of 2-Dimensional `ℂ`-Linear Ternary `ω`-Lie Algebras**: Every
2-dimensional `ComplexTernaryOmegaLieAlgebra` `L` is isomorphic to **exclusively one** of
`TwoDimTypeI ω`, `TwoDimTypeII ω`, `TwoDimTypeIII ω`, `TwoDimTypeIV ω`, or `TwoDimTypeV ω κ` for
a unique `κ : ℂ` (namely `det(twoDimCharMatrix b) / (trace(twoDimCharMatrix b))^2`). -/
theorem twoDim_complete_classification {ω : ℂ} {L : Type*} [AddCommGroup L] [Module ℂ L]
    [ComplexTernaryOmegaLieAlgebra ω L] (hdim : Module.finrank ℂ L = 2) :
    (Nonempty (ComplexTernaryOmegaLieEquiv L (TwoDimTypeI ω)) ∧
      ¬ Nonempty (ComplexTernaryOmegaLieEquiv L (TwoDimTypeII ω)) ∧
      ¬ Nonempty (ComplexTernaryOmegaLieEquiv L (TwoDimTypeIII ω)) ∧
      ¬ Nonempty (ComplexTernaryOmegaLieEquiv L (TwoDimTypeIV ω)) ∧
      ¬ ∃ κ : ℂ, Nonempty (ComplexTernaryOmegaLieEquiv L (TwoDimTypeV ω κ))) ∨
    (Nonempty (ComplexTernaryOmegaLieEquiv L (TwoDimTypeII ω)) ∧
      ¬ Nonempty (ComplexTernaryOmegaLieEquiv L (TwoDimTypeI ω)) ∧
      ¬ Nonempty (ComplexTernaryOmegaLieEquiv L (TwoDimTypeIII ω)) ∧
      ¬ Nonempty (ComplexTernaryOmegaLieEquiv L (TwoDimTypeIV ω)) ∧
      ¬ ∃ κ : ℂ, Nonempty (ComplexTernaryOmegaLieEquiv L (TwoDimTypeV ω κ))) ∨
    (Nonempty (ComplexTernaryOmegaLieEquiv L (TwoDimTypeIII ω)) ∧
      ¬ Nonempty (ComplexTernaryOmegaLieEquiv L (TwoDimTypeI ω)) ∧
      ¬ Nonempty (ComplexTernaryOmegaLieEquiv L (TwoDimTypeII ω)) ∧
      ¬ Nonempty (ComplexTernaryOmegaLieEquiv L (TwoDimTypeIV ω)) ∧
      ¬ ∃ κ : ℂ, Nonempty (ComplexTernaryOmegaLieEquiv L (TwoDimTypeV ω κ))) ∨
    (Nonempty (ComplexTernaryOmegaLieEquiv L (TwoDimTypeIV ω)) ∧
      ¬ Nonempty (ComplexTernaryOmegaLieEquiv L (TwoDimTypeI ω)) ∧
      ¬ Nonempty (ComplexTernaryOmegaLieEquiv L (TwoDimTypeII ω)) ∧
      ¬ Nonempty (ComplexTernaryOmegaLieEquiv L (TwoDimTypeIII ω)) ∧
      ¬ ∃ κ : ℂ, Nonempty (ComplexTernaryOmegaLieEquiv L (TwoDimTypeV ω κ))) ∨
    ((∃! κ : ℂ, Nonempty (ComplexTernaryOmegaLieEquiv L (TwoDimTypeV ω κ))) ∧
      ¬ Nonempty (ComplexTernaryOmegaLieEquiv L (TwoDimTypeI ω)) ∧
      ¬ Nonempty (ComplexTernaryOmegaLieEquiv L (TwoDimTypeII ω)) ∧
      ¬ Nonempty (ComplexTernaryOmegaLieEquiv L (TwoDimTypeIII ω)) ∧
      ¬ Nonempty (ComplexTernaryOmegaLieEquiv L (TwoDimTypeIV ω))) := by
  have hω := TernaryOmegaLieAlgebra.isPrimitiveRoot_omega (ω := ω) (L := L)
  have hp := twoDimTypesI_to_IV_pairwise_non_equiv hω
  have : FiniteDimensional ℂ L := Module.finite_of_finrank_pos (by rw [hdim]; norm_num)
  let b : Module.Basis (Fin 2) ℂ L := Module.finBasisOfFinrankEq ℂ L hdim
  by_cases h14 : (twoDimCharMatrix b).trace = 0 ∨
      ∃ μ : ℂ, twoDimCharMatrix b = μ • (1 : Matrix (Fin 2) (Fin 2) ℂ)
  · rcases (twoDim_equiv_typesI_to_IV_iff b).mpr h14 with h1 | h2 | h3 | h4
    · obtain ⟨e1⟩ := h1
      refine Or.inl ⟨⟨e1⟩, ?_, ?_, ?_, ?_⟩
      · rintro ⟨e2⟩; exact hp.1 ⟨e1.symm.trans e2⟩
      · rintro ⟨e3⟩; exact hp.2.1 ⟨e1.symm.trans e3⟩
      · rintro ⟨e4⟩; exact hp.2.2.1 ⟨e1.symm.trans e4⟩
      · rintro ⟨κ, ⟨e5⟩⟩; exact (twoDimTypeV_not_equiv_I_to_IV hω κ).1 ⟨e5.symm.trans e1⟩
    · obtain ⟨e2⟩ := h2
      refine Or.inr (Or.inl ⟨⟨e2⟩, ?_, ?_, ?_, ?_⟩)
      · rintro ⟨e1⟩; exact hp.1 ⟨e1.symm.trans e2⟩
      · rintro ⟨e3⟩; exact hp.2.2.2.1 ⟨e2.symm.trans e3⟩
      · rintro ⟨e4⟩; exact hp.2.2.2.2.1 ⟨e2.symm.trans e4⟩
      · rintro ⟨κ, ⟨e5⟩⟩; exact (twoDimTypeV_not_equiv_I_to_IV hω κ).2.1 ⟨e5.symm.trans e2⟩
    · obtain ⟨e3⟩ := h3
      refine Or.inr (Or.inr (Or.inl ⟨⟨e3⟩, ?_, ?_, ?_, ?_⟩))
      · rintro ⟨e1⟩; exact hp.2.1 ⟨e1.symm.trans e3⟩
      · rintro ⟨e2⟩; exact hp.2.2.2.1 ⟨e2.symm.trans e3⟩
      · rintro ⟨e4⟩; exact hp.2.2.2.2.2 ⟨e3.symm.trans e4⟩
      · rintro ⟨κ, ⟨e5⟩⟩; exact (twoDimTypeV_not_equiv_I_to_IV hω κ).2.2.1 ⟨e5.symm.trans e3⟩
    · obtain ⟨e4⟩ := h4
      refine Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨e4⟩, ?_, ?_, ?_, ?_⟩)))
      · rintro ⟨e1⟩; exact hp.2.2.1 ⟨e1.symm.trans e4⟩
      · rintro ⟨e2⟩; exact hp.2.2.2.2.1 ⟨e2.symm.trans e4⟩
      · rintro ⟨e3⟩; exact hp.2.2.2.2.2 ⟨e3.symm.trans e4⟩
      · rintro ⟨κ, ⟨e5⟩⟩; exact (twoDimTypeV_not_equiv_I_to_IV hω κ).2.2.2 ⟨e5.symm.trans e4⟩
  · push Not at h14
    have hns : ¬ ∃ μ : ℂ, twoDimCharMatrix b = μ • (1 : Matrix (Fin 2) (Fin 2) ℂ) :=
      fun ⟨μ, hμ⟩ ↦ h14.2 μ hμ
    obtain ⟨e0⟩ := twoDim_equiv_typeV_of_non_sl2_non_scalar b h14.1 hns
    have hnone : ¬ (Nonempty (ComplexTernaryOmegaLieEquiv L (TwoDimTypeI ω)) ∨
        Nonempty (ComplexTernaryOmegaLieEquiv L (TwoDimTypeII ω)) ∨
        Nonempty (ComplexTernaryOmegaLieEquiv L (TwoDimTypeIII ω)) ∨
        Nonempty (ComplexTernaryOmegaLieEquiv L (TwoDimTypeIV ω))) := by
      rw [twoDim_equiv_typesI_to_IV_iff b]
      rintro (htr | hsm)
      · exact h14.1 htr
      · exact hns hsm
    refine Or.inr (Or.inr (Or.inr (Or.inr ⟨⟨_, ⟨e0⟩, fun κ ⟨e⟩ ↦ ?_⟩, ?_, ?_, ?_, ?_⟩)))
    · exact ((twoDimTypeV_equiv_iff hω _ κ).mp ⟨e0.symm.trans e⟩).symm
    · exact fun h ↦ hnone (Or.inl h)
    · exact fun h ↦ hnone (Or.inr (Or.inl h))
    · exact fun h ↦ hnone (Or.inr (Or.inr (Or.inl h)))
    · exact fun h ↦ hnone (Or.inr (Or.inr (Or.inr h)))

end Papers.arxiv_2510_23433
