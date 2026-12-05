module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Shih-Yu Chang, "Generalized Double Operator Integrals: Finite Dimensions", arXiv:2503.16239v1,
https://arxiv.org/abs/2503.16239. Original paper copyright (c) 2025 Shih-Yu Chang, licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
author is implied. See README.md. -/

public import Papers.arxiv_2503_16239.MultivarCalculus

import Mathlib.Analysis.Matrix.Spectrum

/-!
# Conventional DOIs, GDOIs, and the Two-Variable Spectral Mapping Formula

This module formalizes Section 2, Section 3.1, and Proposition 1 of Shih-Yu Chang,
*Generalized Double Operator Integrals: Finite Dimensions* (`arXiv:2503.16239v1`):

1. **Conventional DOIs and varieties** (`convDOI`, `convDOIReal`, `convDOILeft`, `convDOIRight`),
   their spectral expansion in `Y`, and their identification as `r = 3` specializations of
   `multivarMatrixFun` and `orderedAnalyticEval`.
2. **Generalized Double Operator Integrals (`gdoi`)** and their four-part expansion into `PP`,
   `PN`, `NP`, and `NN` components (`gdoiPartPP`, `gdoiPartPN`, `gdoiPartNP`, `gdoiPartNN`),
   the two-variable four-part spectral mapping theorem (`bivarMatrixFun_eq_four_parts`), reduction
   to `convDOI` for Hermitian parameter matrices, linearity in `Y` (`gdoiLinearMap`), and the
   exact `r = 3` spectral representation `multivarMatrixFun_gdoi`.
3. **Parameter-part decomposition (Proposition 1)**: `gdoiPartPP` equals `gdoi` at
   `(semisimplePart X₁, semisimplePart X₂)`, together with a counterexample showing that naive
   parameter substitution using `nilpotentPart` fails in general.

## Main declarations

* `Papers.arxiv_2503_16239.convDOI`, `Papers.arxiv_2503_16239.convDOIReal`,
  `Papers.arxiv_2503_16239.convDOILeft`,
  `Papers.arxiv_2503_16239.convDOIRight`,
  `Papers.arxiv_2503_16239.convDOI_eq_spectral_expansion_Y`:
  conventional DOIs and their varieties.
* `Papers.arxiv_2503_16239.multivarMatrixFun_convDOI`,
  `Papers.arxiv_2503_16239.multivarMatrixFun_convDOILeft`,
  `Papers.arxiv_2503_16239.multivarMatrixFun_convDOIRight`,
  `Papers.arxiv_2503_16239.orderedAnalyticEval_convDOI`:
  conventional DOIs as `r = 3` spectral maps.
* `Papers.arxiv_2503_16239.gdoi`, `Papers.arxiv_2503_16239.gdoiPartPP`,
  `Papers.arxiv_2503_16239.gdoiPartPN`,
  `Papers.arxiv_2503_16239.gdoiPartNP`, `Papers.arxiv_2503_16239.gdoiPartNN`,
  `Papers.arxiv_2503_16239.gdoi_eq_add_parts`,
  `Papers.arxiv_2503_16239.bivarMatrixFun_eq_four_parts`,
  `Papers.arxiv_2503_16239.gdoi_eq_convDOI_of_isHermitian`,
  `Papers.arxiv_2503_16239.gdoiLinearMap`, `Papers.arxiv_2503_16239.multivarMatrixFun_gdoi`,
  `Papers.arxiv_2503_16239.gdoiPartPP_eq_gdoi_semisimplePart`,
  `Papers.arxiv_2503_16239.counterexample_prop_decomp_param_parts`:
  GDOI definition, Theorem 2, and Proposition 1.

## Source correspondence

* `SpecialCase_and_DOI_v6.tex`:
  - `eq1:  conv DOI def`–`eq4:  conv DOI def`, `eq2-1:  conv DOI def`–`eq4-1:  conv DOI def`:
    `Papers.arxiv_2503_16239.convDOI`, `Papers.arxiv_2503_16239.convDOIReal`,
    `Papers.arxiv_2503_16239.convDOI_eq_spectral_expansion_Y`,
    `Papers.arxiv_2503_16239.convDOILeft`, `Papers.arxiv_2503_16239.convDOIRight`,
    `Papers.arxiv_2503_16239.multivarMatrixFun_convDOI`,
    `Papers.arxiv_2503_16239.multivarMatrixFun_convDOILeft`,
    `Papers.arxiv_2503_16239.multivarMatrixFun_convDOIRight`.
  - Theorem 2, Eq. (`eq1:  GDOI def`):
    `Papers.arxiv_2503_16239.bivarMatrixFun_eq_four_parts`, `Papers.arxiv_2503_16239.gdoi`,
    `Papers.arxiv_2503_16239.gdoi_eq_add_parts`,
    `Papers.arxiv_2503_16239.gdoi_eq_convDOI_of_isHermitian`.
  - Proposition 1 (lines 367–375): `Papers.arxiv_2503_16239.gdoi_eq_add_parts`,
    `Papers.arxiv_2503_16239.gdoiPartPP_eq_gdoi_semisimplePart`,
    `Papers.arxiv_2503_16239.counterexample_prop_decomp_param_parts`.

## Formalization Notes

* Proposition 1 (lines 367–375): the literal parameter-matrix decomposition
  `T_β^{X₁, X₂}(Y) = T_β^{X₁,P, X₂,P}(Y) + T_β^{X₁,P, X₂,N}(Y) + T_β^{X₁,N, X₂,P}(Y) +`
  `T_β^{X₁,N, X₂,N}(Y)` fails because a nilpotent matrix `X_{j,N}` has spectrum `{0}` (with
  projector `1`) rather than the eigenvalues of `X_j`; see
  `counterexample_prop_decomp_param_parts`. The sharp decomposition is `gdoi_eq_add_parts`.
-/

@[expose] public section

namespace Papers.arxiv_2503_16239

open Complex Filter Finset Matrix Topology
open scoped ENNReal NNReal

/-! ### 1. Conventional DOIs and Their Varieties -/

section ConventionalDOI

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Every eigenvalue of a Hermitian matrix `X : Matrix ι ι ℂ` is real (`lam.im = 0`). -/
theorem im_eq_zero_of_mem_eigFinset_of_isHermitian {X : Matrix ι ι ℂ} (hX : X.IsHermitian)
    {lam : ℂ} (hlam : lam ∈ eigFinset X) : lam.im = 0 := by
  have hspec : lam ∈ spectrum ℂ X := mem_eigFinset_iff.mp hlam
  rw [hX.spectrum_eq_image_range] at hspec
  obtain ⟨r, _, rfl⟩ := hspec
  exact Complex.ofReal_im r

/-- Conventional Double Operator Integral `T_β^{X₁, X₂}(Y)` via spectral projectors of `X₁, X₂`. -/
noncomputable def convDOI (β : ℂ × ℂ → ℂ) (X₁ X₂ Y : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  ∑ lam₁ ∈ eigFinset X₁, ∑ lam₂ ∈ eigFinset X₂,
    β (lam₁, lam₂) • (spectralProj X₁ lam₁ * Y * spectralProj X₂ lam₂)

/-- Definitional unfolding of `Papers.arxiv_2503_16239.convDOI`. -/
theorem convDOI_def (β : ℂ × ℂ → ℂ) (X₁ X₂ Y : Matrix ι ι ℂ) :
    convDOI β X₁ X₂ Y = ∑ lam₁ ∈ eigFinset X₁, ∑ lam₂ ∈ eigFinset X₂,
      β (lam₁, lam₂) • (spectralProj X₁ lam₁ * Y * spectralProj X₂ lam₂) := rfl

/-- Conventional Double Operator Integral for a real-variable symbol `β : ℝ × ℝ → ℂ`. -/
noncomputable def convDOIReal (β : ℝ × ℝ → ℂ) (X₁ X₂ Y : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  convDOI (fun p ↦ β (p.1.re, p.2.re)) X₁ X₂ Y

/-- Definitional unfolding of `Papers.arxiv_2503_16239.convDOIReal`. -/
theorem convDOIReal_def (β : ℝ × ℝ → ℂ) (X₁ X₂ Y : Matrix ι ι ℂ) :
    convDOIReal β X₁ X₂ Y = convDOI (fun p ↦ β (p.1.re, p.2.re)) X₁ X₂ Y := rfl

/-- For Hermitian `X₁, X₂`, `convDOIReal` agrees with `convDOI` when `β₀` and `β` match on `ℝ²`. -/
theorem convDOIReal_eq_convDOI {β₀ : ℝ × ℝ → ℂ} {β : ℂ × ℂ → ℂ} {X₁ X₂ : Matrix ι ι ℂ}
    (hX₁ : X₁.IsHermitian) (hX₂ : X₂.IsHermitian)
    (hβ : ∀ x y : ℝ, β₀ (x, y) = β (x, y)) (Y : Matrix ι ι ℂ) :
    convDOIReal β₀ X₁ X₂ Y = convDOI β X₁ X₂ Y := by
  rw [convDOIReal_def, convDOI_def, convDOI_def]
  refine Finset.sum_congr rfl fun lam₁ hlam₁ ↦ Finset.sum_congr rfl fun lam₂ hlam₂ ↦ ?_
  have h1 : (lam₁.re : ℂ) = lam₁ :=
    Complex.ext rfl (im_eq_zero_of_mem_eigFinset_of_isHermitian hX₁ hlam₁).symm
  have h2 : (lam₂.re : ℂ) = lam₂ :=
    Complex.ext rfl (im_eq_zero_of_mem_eigFinset_of_isHermitian hX₂ hlam₂).symm
  rw [hβ lam₁.re lam₂.re, h1, h2]

@[simp, grind =]
theorem convDOI_zero_right (β : ℂ × ℂ → ℂ) (X₁ X₂ : Matrix ι ι ℂ) : convDOI β X₁ X₂ 0 = 0 := by
  simp [convDOI_def]

@[simp, grind =]
theorem convDOI_add_right (β : ℂ × ℂ → ℂ) (X₁ X₂ Y₁ Y₂ : Matrix ι ι ℂ) :
    convDOI β X₁ X₂ (Y₁ + Y₂) = convDOI β X₁ X₂ Y₁ + convDOI β X₁ X₂ Y₂ := by
  simp only [convDOI_def, mul_add, add_mul, smul_add, Finset.sum_add_distrib]

@[simp, grind =]
theorem convDOI_smul_right (β : ℂ × ℂ → ℂ) (X₁ X₂ : Matrix ι ι ℂ) (c : ℂ) (Y : Matrix ι ι ℂ) :
    convDOI β X₁ X₂ (c • Y) = c • convDOI β X₁ X₂ Y := by
  simp only [convDOI_def, mul_smul_comm, smul_mul_assoc, Finset.smul_sum, smul_comm c]

/-- Spectral expansion of `convDOI β X₁ X₂ Y` obtained by expanding `Y` into semisimple and
nilpotent parts (`eq2: conv DOI def`). -/
theorem convDOI_eq_spectral_expansion_Y (β : ℂ × ℂ → ℂ) (X₁ X₂ Y : Matrix ι ι ℂ) :
    convDOI β X₁ X₂ Y =
      (∑ lam₁ ∈ eigFinset X₁, ∑ lam₂ ∈ eigFinset X₂, ∑ lam₃ ∈ eigFinset Y,
        (β (lam₁, lam₂) * lam₃) •
          (spectralProj X₁ lam₁ * spectralProj Y lam₃ * spectralProj X₂ lam₂)) +
      ∑ lam₁ ∈ eigFinset X₁, ∑ lam₂ ∈ eigFinset X₂, ∑ lam₃ ∈ eigFinset Y,
        β (lam₁, lam₂) • (spectralProj X₁ lam₁ * spectralNilp Y lam₃ * spectralProj X₂ lam₂) := by
  conv_lhs => rw [eq_sum_spectralProj_add_sum_spectralNilp Y]
  rw [convDOI_add_right]; congr 1 <;> rw [convDOI_def] <;>
    refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by
      simp only [Finset.sum_mul, Finset.mul_sum, Finset.smul_sum, smul_mul_assoc, mul_smul_comm,
        smul_smul]

/-- Left-ordered conventional DOI variety `T'^{X₁, X₂}_β(Y) = ∑ β(λ₁, λ₂) Y P₁ P₂`. -/
noncomputable def convDOILeft (β : ℂ × ℂ → ℂ) (X₁ X₂ Y : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  ∑ lam₁ ∈ eigFinset X₁, ∑ lam₂ ∈ eigFinset X₂,
    β (lam₁, lam₂) • (Y * spectralProj X₁ lam₁ * spectralProj X₂ lam₂)

/-- Definitional unfolding of `Papers.arxiv_2503_16239.convDOILeft`. -/
theorem convDOILeft_def (β : ℂ × ℂ → ℂ) (X₁ X₂ Y : Matrix ι ι ℂ) :
    convDOILeft β X₁ X₂ Y = ∑ lam₁ ∈ eigFinset X₁, ∑ lam₂ ∈ eigFinset X₂,
      β (lam₁, lam₂) • (Y * spectralProj X₁ lam₁ * spectralProj X₂ lam₂) := rfl

/-- Right-ordered conventional DOI variety `T''^{X₁, X₂}_β(Y) = ∑ β(λ₁, λ₂) P₁ P₂ Y`. -/
noncomputable def convDOIRight (β : ℂ × ℂ → ℂ) (X₁ X₂ Y : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  ∑ lam₁ ∈ eigFinset X₁, ∑ lam₂ ∈ eigFinset X₂,
    β (lam₁, lam₂) • (spectralProj X₁ lam₁ * spectralProj X₂ lam₂ * Y)

/-- Definitional unfolding of `Papers.arxiv_2503_16239.convDOIRight`. -/
theorem convDOIRight_def (β : ℂ × ℂ → ℂ) (X₁ X₂ Y : Matrix ι ι ℂ) :
    convDOIRight β X₁ X₂ Y = ∑ lam₁ ∈ eigFinset X₁, ∑ lam₂ ∈ eigFinset X₂,
      β (lam₁, lam₂) • (spectralProj X₁ lam₁ * spectralProj X₂ lam₂ * Y) := rfl

end ConventionalDOI

/-! ### 2. Generalized Double Operator Integrals and Theorem 2 -/

section GDOIDefinition

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Generalized Double Operator Integral `T_β^{X₁, X₂}(Y)` for arbitrary parameter matrices
`X₁, X₂ : Matrix ι ι ℂ`. -/
noncomputable def gdoi (β : ℂ × ℂ → ℂ) (X₁ X₂ Y : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  ∑ lam₁ ∈ eigFinset X₁, ∑ lam₂ ∈ eigFinset X₂,
    ∑ q₁ ∈ Finset.range (nilpotencyClass (spectralNilp X₁ lam₁)),
    ∑ q₂ ∈ Finset.range (nilpotencyClass (spectralNilp X₂ lam₂)),
      (bivarPartialDeriv q₁ q₂ β lam₁ lam₂ / ((q₁.factorial : ℂ) * (q₂.factorial : ℂ))) •
        (spectralFactor X₁ lam₁ q₁ * Y * spectralFactor X₂ lam₂ q₂)

/-- Definitional unfolding of `Papers.arxiv_2503_16239.gdoi`. -/
theorem gdoi_def (β : ℂ × ℂ → ℂ) (X₁ X₂ Y : Matrix ι ι ℂ) :
    gdoi β X₁ X₂ Y = ∑ lam₁ ∈ eigFinset X₁, ∑ lam₂ ∈ eigFinset X₂,
      ∑ q₁ ∈ Finset.range (nilpotencyClass (spectralNilp X₁ lam₁)),
      ∑ q₂ ∈ Finset.range (nilpotencyClass (spectralNilp X₂ lam₂)),
        (bivarPartialDeriv q₁ q₂ β lam₁ lam₂ / ((q₁.factorial : ℂ) * (q₂.factorial : ℂ))) •
          (spectralFactor X₁ lam₁ q₁ * Y * spectralFactor X₂ lam₂ q₂) := rfl

/-- Projector-projector (`PP`) component of `gdoi β X₁ X₂ Y`. -/
noncomputable def gdoiPartPP (β : ℂ × ℂ → ℂ) (X₁ X₂ Y : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  ∑ lam₁ ∈ eigFinset X₁, ∑ lam₂ ∈ eigFinset X₂,
    β (lam₁, lam₂) • (spectralProj X₁ lam₁ * Y * spectralProj X₂ lam₂)

/-- Definitional unfolding of `Papers.arxiv_2503_16239.gdoiPartPP`. -/
theorem gdoiPartPP_def (β : ℂ × ℂ → ℂ) (X₁ X₂ Y : Matrix ι ι ℂ) :
    gdoiPartPP β X₁ X₂ Y = ∑ lam₁ ∈ eigFinset X₁, ∑ lam₂ ∈ eigFinset X₂,
      β (lam₁, lam₂) • (spectralProj X₁ lam₁ * Y * spectralProj X₂ lam₂) := rfl

/-- Projector-nilpotent (`PN`) component of `gdoi β X₁ X₂ Y`. -/
noncomputable def gdoiPartPN (β : ℂ × ℂ → ℂ) (X₁ X₂ Y : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  ∑ lam₁ ∈ eigFinset X₁, ∑ lam₂ ∈ eigFinset X₂,
    ∑ q₂ ∈ Finset.Ico 1 (nilpotencyClass (spectralNilp X₂ lam₂)),
      (bivarPartialDeriv 0 q₂ β lam₁ lam₂ / (q₂.factorial : ℂ)) •
        (spectralProj X₁ lam₁ * Y * (spectralNilp X₂ lam₂) ^ q₂)

/-- Definitional unfolding of `Papers.arxiv_2503_16239.gdoiPartPN`. -/
theorem gdoiPartPN_def (β : ℂ × ℂ → ℂ) (X₁ X₂ Y : Matrix ι ι ℂ) :
    gdoiPartPN β X₁ X₂ Y = ∑ lam₁ ∈ eigFinset X₁, ∑ lam₂ ∈ eigFinset X₂,
      ∑ q₂ ∈ Finset.Ico 1 (nilpotencyClass (spectralNilp X₂ lam₂)),
        (bivarPartialDeriv 0 q₂ β lam₁ lam₂ / (q₂.factorial : ℂ)) •
          (spectralProj X₁ lam₁ * Y * (spectralNilp X₂ lam₂) ^ q₂) := rfl

/-- Nilpotent-projector (`NP`) component of `gdoi β X₁ X₂ Y`. -/
noncomputable def gdoiPartNP (β : ℂ × ℂ → ℂ) (X₁ X₂ Y : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  ∑ lam₁ ∈ eigFinset X₁, ∑ lam₂ ∈ eigFinset X₂,
    ∑ q₁ ∈ Finset.Ico 1 (nilpotencyClass (spectralNilp X₁ lam₁)),
      (bivarPartialDeriv q₁ 0 β lam₁ lam₂ / (q₁.factorial : ℂ)) •
        ((spectralNilp X₁ lam₁) ^ q₁ * Y * spectralProj X₂ lam₂)

/-- Definitional unfolding of `Papers.arxiv_2503_16239.gdoiPartNP`. -/
theorem gdoiPartNP_def (β : ℂ × ℂ → ℂ) (X₁ X₂ Y : Matrix ι ι ℂ) :
    gdoiPartNP β X₁ X₂ Y = ∑ lam₁ ∈ eigFinset X₁, ∑ lam₂ ∈ eigFinset X₂,
      ∑ q₁ ∈ Finset.Ico 1 (nilpotencyClass (spectralNilp X₁ lam₁)),
        (bivarPartialDeriv q₁ 0 β lam₁ lam₂ / (q₁.factorial : ℂ)) •
          ((spectralNilp X₁ lam₁) ^ q₁ * Y * spectralProj X₂ lam₂) := rfl

/-- Nilpotent-nilpotent (`NN`) component of `gdoi β X₁ X₂ Y`. -/
noncomputable def gdoiPartNN (β : ℂ × ℂ → ℂ) (X₁ X₂ Y : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  ∑ lam₁ ∈ eigFinset X₁, ∑ lam₂ ∈ eigFinset X₂,
    ∑ q₁ ∈ Finset.Ico 1 (nilpotencyClass (spectralNilp X₁ lam₁)),
    ∑ q₂ ∈ Finset.Ico 1 (nilpotencyClass (spectralNilp X₂ lam₂)),
      (bivarPartialDeriv q₁ q₂ β lam₁ lam₂ / ((q₁.factorial : ℂ) * (q₂.factorial : ℂ))) •
        ((spectralNilp X₁ lam₁) ^ q₁ * Y * (spectralNilp X₂ lam₂) ^ q₂)

/-- Definitional unfolding of `Papers.arxiv_2503_16239.gdoiPartNN`. -/
theorem gdoiPartNN_def (β : ℂ × ℂ → ℂ) (X₁ X₂ Y : Matrix ι ι ℂ) :
    gdoiPartNN β X₁ X₂ Y = ∑ lam₁ ∈ eigFinset X₁, ∑ lam₂ ∈ eigFinset X₂,
      ∑ q₁ ∈ Finset.Ico 1 (nilpotencyClass (spectralNilp X₁ lam₁)),
      ∑ q₂ ∈ Finset.Ico 1 (nilpotencyClass (spectralNilp X₂ lam₂)),
        (bivarPartialDeriv q₁ q₂ β lam₁ lam₂ / ((q₁.factorial : ℂ) * (q₂.factorial : ℂ))) •
          ((spectralNilp X₁ lam₁) ^ q₁ * Y * (spectralNilp X₂ lam₂) ^ q₂) := rfl

/-- Four-part decomposition of `gdoi` (`eq1: GDOI def` and repaired Proposition 1). -/
theorem gdoi_eq_add_parts (β : ℂ × ℂ → ℂ) (X₁ X₂ Y : Matrix ι ι ℂ) :
    gdoi β X₁ X₂ Y = gdoiPartPP β X₁ X₂ Y + gdoiPartPN β X₁ X₂ Y +
      gdoiPartNP β X₁ X₂ Y + gdoiPartNN β X₁ X₂ Y := by
  by_cases hι : IsEmpty ι
  · simp [gdoi_def, gdoiPartPP_def, gdoiPartPN_def, gdoiPartNP_def, gdoiPartNN_def,
      eigFinset_eq_empty_of_isEmpty]
  have hnon : Nonempty ι := not_isEmpty_iff.mp hι
  rw [gdoi_def, gdoiPartPP_def, gdoiPartPN_def, gdoiPartNP_def, gdoiPartNN_def]
  have hinner : ∀ lam₁ ∈ eigFinset X₁, ∀ lam₂ ∈ eigFinset X₂,
      (∑ q₁ ∈ Finset.range (nilpotencyClass (spectralNilp X₁ lam₁)),
        ∑ q₂ ∈ Finset.range (nilpotencyClass (spectralNilp X₂ lam₂)),
          (bivarPartialDeriv q₁ q₂ β lam₁ lam₂ / ((q₁.factorial : ℂ) * (q₂.factorial : ℂ))) •
            (spectralFactor X₁ lam₁ q₁ * Y * spectralFactor X₂ lam₂ q₂)) =
      β (lam₁, lam₂) • (spectralProj X₁ lam₁ * Y * spectralProj X₂ lam₂) +
      (∑ q₂ ∈ Finset.Ico 1 (nilpotencyClass (spectralNilp X₂ lam₂)),
        (bivarPartialDeriv 0 q₂ β lam₁ lam₂ / (q₂.factorial : ℂ)) •
          (spectralProj X₁ lam₁ * Y * (spectralNilp X₂ lam₂) ^ q₂)) +
      (∑ q₁ ∈ Finset.Ico 1 (nilpotencyClass (spectralNilp X₁ lam₁)),
        (bivarPartialDeriv q₁ 0 β lam₁ lam₂ / (q₁.factorial : ℂ)) •
          ((spectralNilp X₁ lam₁) ^ q₁ * Y * spectralProj X₂ lam₂)) +
      ∑ q₁ ∈ Finset.Ico 1 (nilpotencyClass (spectralNilp X₁ lam₁)),
      ∑ q₂ ∈ Finset.Ico 1 (nilpotencyClass (spectralNilp X₂ lam₂)),
        (bivarPartialDeriv q₁ q₂ β lam₁ lam₂ / ((q₁.factorial : ℂ) * (q₂.factorial : ℂ))) •
          ((spectralNilp X₁ lam₁) ^ q₁ * Y * (spectralNilp X₂ lam₂) ^ q₂) := by
    intro lam₁ _ lam₂ _
    rw [Finset.range_eq_Ico,
      Finset.sum_eq_sum_Ico_succ_bot (one_le_nilpotencyClass_spectralNilp X₁ lam₁),
      Finset.range_eq_Ico,
      Finset.sum_eq_sum_Ico_succ_bot (one_le_nilpotencyClass_spectralNilp X₂ lam₂)]
    simp only [bivarPartialDeriv_zero_zero, Nat.factorial_zero, Nat.cast_one, one_mul, div_one,
      spectralFactor_zero]
    have hPN : (∑ q₂ ∈ Finset.Ico 1 (nilpotencyClass (spectralNilp X₂ lam₂)),
        (bivarPartialDeriv 0 q₂ β lam₁ lam₂ / (q₂.factorial : ℂ)) •
          (spectralProj X₁ lam₁ * Y * spectralFactor X₂ lam₂ q₂)) =
        ∑ q₂ ∈ Finset.Ico 1 (nilpotencyClass (spectralNilp X₂ lam₂)),
          (bivarPartialDeriv 0 q₂ β lam₁ lam₂ / (q₂.factorial : ℂ)) •
            (spectralProj X₁ lam₁ * Y * (spectralNilp X₂ lam₂) ^ q₂) :=
      Finset.sum_congr rfl fun q₂ hq₂ ↦ by
        rw [spectralFactor_of_ne_zero _ _ (Nat.ne_of_gt (Finset.mem_Ico.mp hq₂).1)]
    have hNPNN : (∑ q₁ ∈ Finset.Ico 1 (nilpotencyClass (spectralNilp X₁ lam₁)),
        ∑ q₂ ∈ Finset.Ico 0 (nilpotencyClass (spectralNilp X₂ lam₂)),
          (bivarPartialDeriv q₁ q₂ β lam₁ lam₂ / ((q₁.factorial : ℂ) * (q₂.factorial : ℂ))) •
            (spectralFactor X₁ lam₁ q₁ * Y * spectralFactor X₂ lam₂ q₂)) =
        (∑ q₁ ∈ Finset.Ico 1 (nilpotencyClass (spectralNilp X₁ lam₁)),
          (bivarPartialDeriv q₁ 0 β lam₁ lam₂ / (q₁.factorial : ℂ)) •
            ((spectralNilp X₁ lam₁) ^ q₁ * Y * spectralProj X₂ lam₂)) +
        ∑ q₁ ∈ Finset.Ico 1 (nilpotencyClass (spectralNilp X₁ lam₁)),
        ∑ q₂ ∈ Finset.Ico 1 (nilpotencyClass (spectralNilp X₂ lam₂)),
          (bivarPartialDeriv q₁ q₂ β lam₁ lam₂ / ((q₁.factorial : ℂ) * (q₂.factorial : ℂ))) •
            ((spectralNilp X₁ lam₁) ^ q₁ * Y * (spectralNilp X₂ lam₂) ^ q₂) := by
      simp_rw [Finset.sum_eq_sum_Ico_succ_bot (one_le_nilpotencyClass_spectralNilp X₂ lam₂),
        Finset.sum_add_distrib]
      congr 1
      · refine Finset.sum_congr rfl fun q₁ hq₁ ↦ ?_
        rw [Nat.factorial_zero, Nat.cast_one, mul_one, spectralFactor_zero,
          spectralFactor_of_ne_zero _ _ (Nat.ne_of_gt (Finset.mem_Ico.mp hq₁).1)]
      · refine Finset.sum_congr rfl fun q₁ hq₁ ↦ Finset.sum_congr rfl fun q₂ hq₂ ↦ ?_
        rw [spectralFactor_of_ne_zero _ _ (Nat.ne_of_gt (Finset.mem_Ico.mp hq₁).1),
          spectralFactor_of_ne_zero _ _ (Nat.ne_of_gt (Finset.mem_Ico.mp hq₂).1)]
    rw [hPN, hNPNN]; abel
  have houter := Finset.sum_congr rfl fun lam₁ h₁ ↦
    Finset.sum_congr rfl fun lam₂ h₂ ↦ hinner lam₁ h₁ lam₂ h₂
  simp_rw [houter, Finset.sum_add_distrib]

/-- Evaluating `gdoi` at `1` equals the two-variable spectral map `multivarMatrixFun`. -/
theorem gdoi_one_right_eq_bivarMatrixFun (β : ℂ × ℂ → ℂ) (X₁ X₂ : Matrix ι ι ℂ) :
    gdoi β X₁ X₂ 1 = multivarMatrixFun (fun z ↦ β (z 0, z 1)) ![X₁, X₂] := by
  rw [gdoi_def, multivarMatrixFun_def, sum_piFinset_two]
  refine Finset.sum_congr rfl fun lam₁ _ ↦ Finset.sum_congr rfl fun lam₂ _ ↦ ?_
  rw [sum_piFinset_two]
  refine Finset.sum_congr rfl fun q₁ _ ↦ Finset.sum_congr rfl fun q₂ _ ↦ ?_
  rw [multivarPartialDeriv_two_eq_bivarPartialDeriv, Fin.prod_univ_two]
  simp [List.ofFn_succ]

/-- Theorem 2 (four-part spectral mapping formula for two variables). -/
theorem bivarMatrixFun_eq_four_parts (f : (Fin 2 → ℂ) → ℂ) (X₁ X₂ : Matrix ι ι ℂ) :
    multivarMatrixFun f ![X₁, X₂] =
      (∑ lam₁ ∈ eigFinset X₁, ∑ lam₂ ∈ eigFinset X₂,
        f ![lam₁, lam₂] • (spectralProj X₁ lam₁ * spectralProj X₂ lam₂)) +
      (∑ lam₁ ∈ eigFinset X₁, ∑ lam₂ ∈ eigFinset X₂,
        ∑ q₂ ∈ Finset.Ico 1 (nilpotencyClass (spectralNilp X₂ lam₂)),
          (bivarPartialDeriv 0 q₂ (fun p ↦ f ![p.1, p.2]) lam₁ lam₂ / (q₂.factorial : ℂ)) •
            (spectralProj X₁ lam₁ * (spectralNilp X₂ lam₂) ^ q₂)) +
      (∑ lam₁ ∈ eigFinset X₁, ∑ lam₂ ∈ eigFinset X₂,
        ∑ q₁ ∈ Finset.Ico 1 (nilpotencyClass (spectralNilp X₁ lam₁)),
          (bivarPartialDeriv q₁ 0 (fun p ↦ f ![p.1, p.2]) lam₁ lam₂ / (q₁.factorial : ℂ)) •
            ((spectralNilp X₁ lam₁) ^ q₁ * spectralProj X₂ lam₂)) +
      ∑ lam₁ ∈ eigFinset X₁, ∑ lam₂ ∈ eigFinset X₂,
        ∑ q₁ ∈ Finset.Ico 1 (nilpotencyClass (spectralNilp X₁ lam₁)),
        ∑ q₂ ∈ Finset.Ico 1 (nilpotencyClass (spectralNilp X₂ lam₂)),
          (bivarPartialDeriv q₁ q₂ (fun p ↦ f ![p.1, p.2]) lam₁ lam₂ /
            ((q₁.factorial : ℂ) * (q₂.factorial : ℂ))) •
            ((spectralNilp X₁ lam₁) ^ q₁ * (spectralNilp X₂ lam₂) ^ q₂) := by
  have heq : f = fun z : Fin 2 → ℂ ↦ (fun p : ℂ × ℂ ↦ f ![p.1, p.2]) (z 0, z 1) := by
    ext z; congr 1; ext i; fin_cases i <;> rfl
  conv_lhs =>
    rw [heq]
    rw [← gdoi_one_right_eq_bivarMatrixFun (fun p : ℂ × ℂ ↦ f ![p.1, p.2]) X₁ X₂, gdoi_eq_add_parts]
  simp [gdoiPartPP_def, gdoiPartPN_def, gdoiPartNP_def, gdoiPartNN_def]

/-- Extending the derivative summation bounds in `gdoi` above `nilpotencyClass` leaves `gdoi`
unchanged. -/
theorem gdoi_eq_sum_of_le (β : ℂ × ℂ → ℂ) (X₁ X₂ Y : Matrix ι ι ℂ) {M₁ M₂ : ℂ → ℕ}
    (hM₁ : ∀ lam₁ ∈ eigFinset X₁, nilpotencyClass (spectralNilp X₁ lam₁) ≤ M₁ lam₁)
    (hM₂ : ∀ lam₂ ∈ eigFinset X₂, nilpotencyClass (spectralNilp X₂ lam₂) ≤ M₂ lam₂) :
    gdoi β X₁ X₂ Y = ∑ lam₁ ∈ eigFinset X₁, ∑ lam₂ ∈ eigFinset X₂,
      ∑ q₁ ∈ Finset.range (M₁ lam₁), ∑ q₂ ∈ Finset.range (M₂ lam₂),
        (bivarPartialDeriv q₁ q₂ β lam₁ lam₂ / ((q₁.factorial : ℂ) * (q₂.factorial : ℂ))) •
          (spectralFactor X₁ lam₁ q₁ * Y * spectralFactor X₂ lam₂ q₂) := by
  rw [gdoi_def]
  refine Finset.sum_congr rfl fun lam₁ hlam₁ ↦ Finset.sum_congr rfl fun lam₂ hlam₂ ↦ ?_
  refine (Finset.sum_subset (Finset.range_mono (hM₁ lam₁ hlam₁)) fun q₁ _ hq₁ ↦ ?_).trans ?_
  · have hq1le : nilpotencyClass (spectralNilp X₁ lam₁) ≤ q₁ :=
      not_lt.mp (Finset.mem_range.not.mp hq₁)
    exact Finset.sum_eq_zero fun q₂ _ ↦ by
      rw [spectralFactor_eq_zero_of_nilpotencyClass_le X₁ lam₁ hq1le, zero_mul, zero_mul,
        smul_zero]
  · refine Finset.sum_congr rfl fun q₁ _ ↦ ?_
    exact Finset.sum_subset (Finset.range_mono (hM₂ lam₂ hlam₂)) fun q₂ _ hq₂ ↦ by
      have hq2le : nilpotencyClass (spectralNilp X₂ lam₂) ≤ q₂ :=
        not_lt.mp (Finset.mem_range.not.mp hq₂)
      rw [spectralFactor_eq_zero_of_nilpotencyClass_le X₂ lam₂ hq2le, mul_zero, smul_zero]

/-- For Hermitian `X₁` and `X₂`, `gdoi β X₁ X₂ Y` reduces to `convDOI β X₁ X₂ Y`. -/
theorem gdoi_eq_convDOI_of_isHermitian (β : ℂ × ℂ → ℂ) {X₁ X₂ : Matrix ι ι ℂ}
    (hX₁ : X₁.IsHermitian) (hX₂ : X₂.IsHermitian) (Y : Matrix ι ι ℂ) :
    gdoi β X₁ X₂ Y = convDOI β X₁ X₂ Y := by
  by_cases hι : IsEmpty ι
  · simp [gdoi_def, convDOI_def, eigFinset_eq_empty_of_isEmpty]
  have hnon : Nonempty ι := not_isEmpty_iff.mp hι
  rw [gdoi_def, convDOI_def]
  refine Finset.sum_congr rfl fun lam₁ _ ↦ Finset.sum_congr rfl fun lam₂ _ ↦ ?_
  simp [nilpotencyClass_spectralNilp_eq_one_of_isHermitian hX₁,
    nilpotencyClass_spectralNilp_eq_one_of_isHermitian hX₂]

@[simp, grind =]
theorem gdoi_zero_right (β : ℂ × ℂ → ℂ) (X₁ X₂ : Matrix ι ι ℂ) : gdoi β X₁ X₂ 0 = 0 := by
  simp [gdoi_def]

@[simp, grind =]
theorem gdoi_add_right (β : ℂ × ℂ → ℂ) (X₁ X₂ Y₁ Y₂ : Matrix ι ι ℂ) :
    gdoi β X₁ X₂ (Y₁ + Y₂) = gdoi β X₁ X₂ Y₁ + gdoi β X₁ X₂ Y₂ := by
  simp only [gdoi_def, mul_add, add_mul, smul_add, Finset.sum_add_distrib]

@[simp, grind =]
theorem gdoi_sub_right (β : ℂ × ℂ → ℂ) (X₁ X₂ Y₁ Y₂ : Matrix ι ι ℂ) :
    gdoi β X₁ X₂ (Y₁ - Y₂) = gdoi β X₁ X₂ Y₁ - gdoi β X₁ X₂ Y₂ := by
  simp only [gdoi_def, mul_sub, sub_mul, smul_sub, Finset.sum_sub_distrib]

@[simp, grind =]
theorem gdoi_smul_right (β : ℂ × ℂ → ℂ) (X₁ X₂ : Matrix ι ι ℂ) (c : ℂ) (Y : Matrix ι ι ℂ) :
    gdoi β X₁ X₂ (c • Y) = c • gdoi β X₁ X₂ Y := by
  simp only [gdoi_def, mul_smul_comm, smul_mul_assoc, Finset.smul_sum, smul_comm c]

/-- `gdoi β X₁ X₂` as a `ℂ`-linear endomorphism of `Matrix ι ι ℂ`. -/
noncomputable def gdoiLinearMap (β : ℂ × ℂ → ℂ) (X₁ X₂ : Matrix ι ι ℂ) :
    Module.End ℂ (Matrix ι ι ℂ) where
  toFun := gdoi β X₁ X₂
  map_add' := gdoi_add_right β X₁ X₂
  map_smul' := gdoi_smul_right β X₁ X₂

@[simp, grind =]
theorem gdoiLinearMap_apply (β : ℂ × ℂ → ℂ) (X₁ X₂ Y : Matrix ι ι ℂ) :
    gdoiLinearMap β X₁ X₂ Y = gdoi β X₁ X₂ Y := rfl

@[simp, grind =]
theorem gdoi_one_symbol (X₁ X₂ Y : Matrix ι ι ℂ) : gdoi (fun _ ↦ 1) X₁ X₂ Y = Y := by
  rw [gdoi_eq_add_parts]
  have hPN : gdoiPartPN (fun _ ↦ 1) X₁ X₂ Y = 0 :=
    Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun q₂ hq₂ ↦ by
      simp [bivarPartialDeriv_def, iteratedDeriv_const, Nat.ne_of_gt (Finset.mem_Ico.mp hq₂).1]
  have hNP : gdoiPartNP (fun _ ↦ 1) X₁ X₂ Y = 0 :=
    Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun q₁ hq₁ ↦ by
      simp [bivarPartialDeriv_def, iteratedDeriv_const, Nat.ne_of_gt (Finset.mem_Ico.mp hq₁).1]
  have hNN : gdoiPartNN (fun _ ↦ 1) X₁ X₂ Y = 0 :=
    Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦
      Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun q₂ hq₂ ↦ by
        simp [bivarPartialDeriv_def, iteratedDeriv_const, Nat.ne_of_gt (Finset.mem_Ico.mp hq₂).1]
  rw [hPN, hNP, hNN, add_zero, add_zero, add_zero, gdoiPartPP_def]
  simp only [one_smul, ← Finset.sum_mul, ← Finset.mul_sum, sum_spectralProj, one_mul, mul_one]

end GDOIDefinition

/-! ### 3. `r = 3` Spectral Specializations for GDOIs and Conventional DOIs -/

section ThreeVarSpecializations

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma sum_spectralFactor_id (Y : Matrix ι ι ℂ) :
    (∑ lam ∈ eigFinset Y, ∑ q ∈ Finset.range (nilpotencyClass (spectralNilp Y lam)),
      (iteratedDeriv q id lam / (q.factorial : ℂ)) • spectralFactor Y lam q) = Y := by
  simpa [matrixFun_def, spectralProj_mul_spectralNilp_pow_eq_spectralFactor] using matrixFun_id Y

private lemma fin3_val_0 {α : Type*} (a b c : α) : ![a, b, c] 0 = a := rfl
private lemma fin3_val_1 {α : Type*} (a b c : α) : ![a, b, c] 1 = b := rfl
private lemma fin3_val_2 {α : Type*} (a b c : α) : ![a, b, c] 2 = c := rfl
private lemma fin3_val_succ0 {α : Type*} (a b c : α) : ![a, b, c] (Fin.succ 0) = b := rfl
private lemma fin3_val_succ1 {α : Type*} (a b c : α) : ![a, b, c] (Fin.succ 0).succ = c := rfl

private lemma multivarPartialDeriv_bivar_mul_mid (q₁ q₃ q₂ : ℕ) (β : ℂ × ℂ → ℂ)
    (z₁ z₃ z₂ : ℂ) :
    multivarPartialDeriv ![q₁, q₃, q₂] (fun z ↦ β (z 0, z 2) * z 1) ![z₁, z₃, z₂] =
      bivarPartialDeriv q₁ q₂ β z₁ z₂ * iteratedDeriv q₃ id z₃ := by
  rw [multivarPartialDeriv_three_eq_trivarPartialDeriv, trivarPartialDeriv_def,
    bivarPartialDeriv_def]
  simp only [fin3_val_0, fin3_val_1, fin3_val_2]
  have hinner : ∀ w₁ w₃ : ℂ,
      iteratedDeriv q₂ (fun w₂ ↦ β (w₁, w₂) * w₃) z₂ =
        w₃ * iteratedDeriv q₂ (fun w₂ ↦ β (w₁, w₂)) z₂ := fun w₁ w₃ ↦ by
    simp [mul_comm]
  simp_rw [hinner]
  have hmid : ∀ w₁ : ℂ,
      iteratedDeriv q₃ (fun w₃ ↦ w₃ * iteratedDeriv q₂ (fun w₂ ↦ β (w₁, w₂)) z₂) z₃ =
        iteratedDeriv q₂ (fun w₂ ↦ β (w₁, w₂)) z₂ * iteratedDeriv q₃ id z₃ := fun w₁ ↦ by
    have hc := iteratedDeriv_const_mul_field
      (iteratedDeriv q₂ (fun w₂ ↦ β (w₁, w₂)) z₂) (f := id) (n := q₃) (x := z₃)
    simpa [mul_comm] using hc
  simp_rw [hmid]
  exact iteratedDeriv_mul_const_field (f := fun w₁ ↦ iteratedDeriv q₂ (fun w₂ ↦ β (w₁, w₂)) z₂)
    (iteratedDeriv q₃ id z₃)

/-- General `r = 3` spectral map representation of `gdoi`: for arbitrary `X₁, X₂, Y`,
`gdoi β X₁ X₂ Y = multivarMatrixFun (fun z ↦ β (z 0, z 2) * z 1) ![X₁, Y, X₂]`. -/
theorem multivarMatrixFun_gdoi (β : ℂ × ℂ → ℂ) (X₁ X₂ Y : Matrix ι ι ℂ) :
    multivarMatrixFun (fun z ↦ β (z 0, z 2) * z 1) ![X₁, Y, X₂] = gdoi β X₁ X₂ Y := by
  rw [multivarMatrixFun_def, gdoi_def, sum_piFinset_three]
  simp only [fin3_val_0, fin3_val_1, fin3_val_2]
  rw [Finset.sum_congr rfl fun lam₁ _ ↦ Finset.sum_comm]
  refine Finset.sum_congr rfl fun lam₁ _ ↦ Finset.sum_congr rfl fun lam₂ _ ↦ ?_
  have hinner : ∀ lam₃ ∈ eigFinset Y,
      (∑ q ∈ Fintype.piFinset (fun l : Fin 3 ↦
        Finset.range
          (nilpotencyClass (spectralNilp (![X₁, Y, X₂] l) (![lam₁, lam₃, lam₂] l)))),
        (multivarPartialDeriv q (fun z ↦ β (z 0, z 2) * z 1) ![lam₁, lam₃, lam₂] /
          ∏ l : Fin 3, ((q l).factorial : ℂ)) •
          (List.ofFn fun l : Fin 3 ↦
            spectralFactor (![X₁, Y, X₂] l) (![lam₁, lam₃, lam₂] l) (q l)).prod) =
      ∑ q₁ ∈ Finset.range (nilpotencyClass (spectralNilp X₁ lam₁)),
      ∑ q₂ ∈ Finset.range (nilpotencyClass (spectralNilp X₂ lam₂)),
        (bivarPartialDeriv q₁ q₂ β lam₁ lam₂ / ((q₁.factorial : ℂ) * (q₂.factorial : ℂ))) •
          (spectralFactor X₁ lam₁ q₁ *
            (∑ q₃ ∈ Finset.range (nilpotencyClass (spectralNilp Y lam₃)),
              (iteratedDeriv q₃ id lam₃ / (q₃.factorial : ℂ)) • spectralFactor Y lam₃ q₃) *
            spectralFactor X₂ lam₂ q₂) := fun lam₃ _ ↦ by
    rw [sum_piFinset_three]
    simp only [fin3_val_0, fin3_val_1, fin3_val_2]
    rw [Finset.sum_congr rfl fun q₁ _ ↦ Finset.sum_comm]
    refine Finset.sum_congr rfl fun q₁ _ ↦ Finset.sum_congr rfl fun q₂ _ ↦ ?_
    simp only [Finset.sum_mul, Finset.mul_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun q₃ _ ↦ ?_
    rw [multivarPartialDeriv_bivar_mul_mid, Fin.prod_univ_three]
    simp only [fin3_val_0, fin3_val_1, fin3_val_2, fin3_val_succ0, fin3_val_succ1,
      List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil, mul_one]
    rw [mul_smul_comm, smul_mul_assoc, smul_smul]
    congr 1
    · ring
    · rw [mul_assoc]
  rw [Finset.sum_congr rfl hinner]
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun q₁ _ ↦ ?_
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun q₂ _ ↦ ?_
  simp only [← Finset.smul_sum, ← Finset.sum_mul, ← Finset.mul_sum, sum_spectralFactor_id]

/-- Section 2 specialization (`eq2-1: conv DOI def`): `convDOI β X₁ X₂ Y` is the `r = 3` spectral
map of `f(z₁, z₂, z₃) = β(z₁, z₃) * z₂` evaluated at `![X₁, Y, X₂]` when `X₁, X₂` are Hermitian. -/
theorem multivarMatrixFun_convDOI (β : ℂ × ℂ → ℂ) {X₁ X₂ : Matrix ι ι ℂ}
    (hX₁ : X₁.IsHermitian) (hX₂ : X₂.IsHermitian) (Y : Matrix ι ι ℂ) :
    multivarMatrixFun (fun z ↦ β (z 0, z 2) * z 1) ![X₁, Y, X₂] = convDOI β X₁ X₂ Y := by
  rw [multivarMatrixFun_gdoi, gdoi_eq_convDOI_of_isHermitian _ hX₁ hX₂]

private lemma multivarPartialDeriv_bivar_left_id (β : ℂ × ℂ → ℂ) (lam₁ lam₂ lam₃ : ℂ) (q₃ : ℕ) :
    multivarPartialDeriv ![q₃, 0, 0] (fun z ↦ β (z 1, z 2) * z 0) ![lam₃, lam₁, lam₂] =
      β (lam₁, lam₂) * iteratedDeriv q₃ id lam₃ := by
  rw [multivarPartialDeriv_three_eq_trivarPartialDeriv, trivarPartialDeriv_def]
  simp only [fin3_val_0, fin3_val_1, fin3_val_2]
  simpa using iteratedDeriv_const_mul_field (β (lam₁, lam₂)) (f := id) (n := q₃) (x := lam₃)

private lemma multivarPartialDeriv_bivar_right_id (β : ℂ × ℂ → ℂ) (lam₁ lam₂ lam₃ : ℂ) (q₃ : ℕ) :
    multivarPartialDeriv ![0, 0, q₃] (fun z ↦ β (z 0, z 1) * z 2) ![lam₁, lam₂, lam₃] =
      β (lam₁, lam₂) * iteratedDeriv q₃ id lam₃ := by
  rw [multivarPartialDeriv_three_eq_trivarPartialDeriv, trivarPartialDeriv_def]
  simp only [fin3_val_0, fin3_val_1, fin3_val_2]
  simpa using iteratedDeriv_const_mul_field (β (lam₁, lam₂)) (f := id) (n := q₃) (x := lam₃)

/-- Section 2 specialization (`eq3-1: conv DOI def`): `convDOILeft β X₁ X₂ Y` is the `r = 3`
spectral map of `f(z₁, z₂, z₃) = β(z₂, z₃) * z₁` evaluated at `![Y, X₁, X₂]` when `X₁, X₂`
are Hermitian. -/
theorem multivarMatrixFun_convDOILeft (β : ℂ × ℂ → ℂ) {X₁ X₂ : Matrix ι ι ℂ}
    (hX₁ : X₁.IsHermitian) (hX₂ : X₂.IsHermitian) (Y : Matrix ι ι ℂ) :
    multivarMatrixFun (fun z ↦ β (z 1, z 2) * z 0) ![Y, X₁, X₂] = convDOILeft β X₁ X₂ Y := by
  by_cases hι : IsEmpty ι
  · simp [multivarMatrixFun_def, convDOILeft_def, eigFinset_eq_empty_of_isEmpty]
  have hnon : Nonempty ι := not_isEmpty_iff.mp hι
  rw [multivarMatrixFun_def, convDOILeft_def, sum_piFinset_three]
  simp only [fin3_val_0, fin3_val_1, fin3_val_2]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun lam₁ _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun lam₂ _ ↦ ?_
  have hstep : ∀ lam₃ ∈ eigFinset Y,
      (∑ q ∈ Fintype.piFinset (fun l : Fin 3 ↦
        Finset.range
          (nilpotencyClass (spectralNilp (![Y, X₁, X₂] l) (![lam₃, lam₁, lam₂] l)))),
        (multivarPartialDeriv q (fun z ↦ β (z 1, z 2) * z 0) ![lam₃, lam₁, lam₂] /
          ∏ l : Fin 3, ((q l).factorial : ℂ)) •
          (List.ofFn fun l : Fin 3 ↦
            spectralFactor (![Y, X₁, X₂] l) (![lam₃, lam₁, lam₂] l) (q l)).prod) =
      ∑ q₃ ∈ Finset.range (nilpotencyClass (spectralNilp Y lam₃)),
        β (lam₁, lam₂) • (((iteratedDeriv q₃ id lam₃ / (q₃.factorial : ℂ)) •
          spectralFactor Y lam₃ q₃) * spectralProj X₁ lam₁ * spectralProj X₂ lam₂) :=
      fun lam₃ _ ↦ by
    rw [sum_piFinset_three]
    simp only [fin3_val_0, fin3_val_1, fin3_val_2]
    rw [nilpotencyClass_spectralNilp_eq_one_of_isHermitian hX₁,
      nilpotencyClass_spectralNilp_eq_one_of_isHermitian hX₂, Finset.range_one]
    simp only [Finset.sum_singleton]
    refine Finset.sum_congr rfl fun q₃ _ ↦ ?_
    rw [multivarPartialDeriv_bivar_left_id, Fin.prod_univ_three]
    simp only [fin3_val_0, fin3_val_1, fin3_val_2, fin3_val_succ0, fin3_val_succ1,
      List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil, mul_one,
      Nat.factorial_zero, Nat.cast_one, spectralFactor_zero]
    rw [mul_assoc, mul_div_assoc, smul_mul_assoc, smul_smul]
  rw [Finset.sum_congr rfl hstep]
  simp only [← Finset.smul_sum, ← Finset.sum_mul, sum_spectralFactor_id]

/-- Section 2 specialization (`eq4-1: conv DOI def`): `convDOIRight β X₁ X₂ Y` is the `r = 3`
spectral map of `f(z₁, z₂, z₃) = β(z₁, z₂) * z₃` evaluated at `![X₁, X₂, Y]` when `X₁, X₂`
are Hermitian. -/
theorem multivarMatrixFun_convDOIRight (β : ℂ × ℂ → ℂ) {X₁ X₂ : Matrix ι ι ℂ}
    (hX₁ : X₁.IsHermitian) (hX₂ : X₂.IsHermitian) (Y : Matrix ι ι ℂ) :
    multivarMatrixFun (fun z ↦ β (z 0, z 1) * z 2) ![X₁, X₂, Y] = convDOIRight β X₁ X₂ Y := by
  by_cases hι : IsEmpty ι
  · simp [multivarMatrixFun_def, convDOIRight_def, eigFinset_eq_empty_of_isEmpty]
  have hnon : Nonempty ι := not_isEmpty_iff.mp hι
  rw [multivarMatrixFun_def, convDOIRight_def, sum_piFinset_three]
  simp only [fin3_val_0, fin3_val_1, fin3_val_2]
  refine Finset.sum_congr rfl fun lam₁ _ ↦ Finset.sum_congr rfl fun lam₂ _ ↦ ?_
  have hstep : ∀ lam₃ ∈ eigFinset Y,
      (∑ q ∈ Fintype.piFinset (fun l : Fin 3 ↦
        Finset.range
          (nilpotencyClass (spectralNilp (![X₁, X₂, Y] l) (![lam₁, lam₂, lam₃] l)))),
        (multivarPartialDeriv q (fun z ↦ β (z 0, z 1) * z 2) ![lam₁, lam₂, lam₃] /
          ∏ l : Fin 3, ((q l).factorial : ℂ)) •
          (List.ofFn fun l : Fin 3 ↦
            spectralFactor (![X₁, X₂, Y] l) (![lam₁, lam₂, lam₃] l) (q l)).prod) =
      ∑ q₃ ∈ Finset.range (nilpotencyClass (spectralNilp Y lam₃)),
        β (lam₁, lam₂) • (spectralProj X₁ lam₁ * spectralProj X₂ lam₂ *
          ((iteratedDeriv q₃ id lam₃ / (q₃.factorial : ℂ)) • spectralFactor Y lam₃ q₃)) :=
    fun lam₃ _ ↦ by
    rw [sum_piFinset_three]
    simp only [fin3_val_0, fin3_val_1, fin3_val_2]
    rw [nilpotencyClass_spectralNilp_eq_one_of_isHermitian hX₁,
      nilpotencyClass_spectralNilp_eq_one_of_isHermitian hX₂, Finset.range_one]
    simp only [Finset.sum_singleton]
    refine Finset.sum_congr rfl fun q₃ _ ↦ ?_
    rw [multivarPartialDeriv_bivar_right_id, Fin.prod_univ_three]
    simp only [fin3_val_0, fin3_val_1, fin3_val_2, fin3_val_succ0, fin3_val_succ1,
      List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil, mul_one, one_mul,
      Nat.factorial_zero, Nat.cast_one, spectralFactor_zero]
    rw [mul_assoc, mul_div_assoc, mul_smul_comm, mul_smul_comm, smul_smul, ← mul_assoc]
  rw [Finset.sum_congr rfl hstep]
  simp only [← Finset.smul_sum, ← Finset.mul_sum, sum_spectralFactor_id]

private lemma analyticOnNhd_bivar_mid_mul {β : ℂ × ℂ → ℂ} {R₁ RY R₂ : ℝ}
    (hβ : AnalyticOnNhd ℂ β {p : ℂ × ℂ | ‖p.1‖ < R₁ ∧ ‖p.2‖ < R₂}) :
    AnalyticOnNhd ℂ (fun z : Fin 3 → ℂ ↦ β (z 0, z 2) * z 1)
      {z : Fin 3 → ℂ | ∀ l, ‖z l‖ < ![R₁, RY, R₂] l} := by
  intro z hz
  have h0 : AnalyticAt ℂ (fun x : Fin 3 → ℂ ↦ x 0) z :=
    (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 3 ↦ ℂ) 0).analyticAt z
  have h1 : AnalyticAt ℂ (fun x : Fin 3 → ℂ ↦ x 1) z :=
    (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 3 ↦ ℂ) 1).analyticAt z
  have h2 : AnalyticAt ℂ (fun x : Fin 3 → ℂ ↦ x 2) z :=
    (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 3 ↦ ℂ) 2).analyticAt z
  have hcomp : AnalyticAt ℂ (fun x : Fin 3 → ℂ ↦ β (x 0, x 2)) z :=
    (hβ (z 0, z 2) ⟨hz 0, hz 2⟩).comp (f := fun x : Fin 3 → ℂ ↦ (x 0, x 2)) (h0.prod h2)
  exact hcomp.mul h1

/-- Analytic power-series form of `gdoi` for arbitrary `X₁, X₂`: when `β` is analytic on the
polydisc `{‖p.1‖ < R₁ ∧ ‖p.2‖ < R₂}` containing `eigFinset X₁ × eigFinset X₂`, `gdoi β X₁ X₂ Y`
equals the convergent ordered power series
`∑' (d₁, d₂), (bivarPartialDeriv d₁ d₂ β 0 0 / (d₁! * d₂!)) • (X₁ ^ d₁ * Y * X₂ ^ d₂)`. -/
theorem hasSum_gdoi_tsum {β : ℂ × ℂ → ℂ} {R₁ R₂ : ℝ} (hR₁ : 0 < R₁) (hR₂ : 0 < R₂)
    (hβ : AnalyticOnNhd ℂ β {p : ℂ × ℂ | ‖p.1‖ < R₁ ∧ ‖p.2‖ < R₂})
    {X₁ X₂ : Matrix ι ι ℂ}
    (hX₁R : ∀ lam ∈ eigFinset X₁, ‖lam‖ < R₁) (hX₂R : ∀ lam ∈ eigFinset X₂, ‖lam‖ < R₂)
    (Y : Matrix ι ι ℂ) :
    HasSum (fun d : ℕ × ℕ ↦
      (bivarPartialDeriv d.1 d.2 β 0 0 / ((d.1.factorial : ℂ) * (d.2.factorial : ℂ))) •
        (X₁ ^ d.1 * Y * X₂ ^ d.2))
      (gdoi β X₁ X₂ Y) := by
  let RY : ℝ := (∑ lam ∈ eigFinset Y, ‖lam‖) + 1
  have hRY : 0 < RY := add_pos_of_nonneg_of_pos (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) one_pos
  have hR : ∀ l : Fin 3, 0 < ![R₁, RY, R₂] l :=
    Fin.cases hR₁ (Fin.cases hRY (Fin.cases hR₂ finZeroElim))
  have han : AnalyticOnNhd ℂ (fun z : Fin 3 → ℂ ↦ β (z 0, z 2) * z 1)
      {z : Fin 3 → ℂ | ∀ l, ‖z l‖ < ![R₁, RY, R₂] l} := analyticOnNhd_bivar_mid_mul hβ
  have hXR : ∀ l : Fin 3, ∀ lam ∈ eigFinset (![X₁, Y, X₂] l), ‖lam‖ < ![R₁, RY, R₂] l := by
    intro l lam hlam; fin_cases l
    · exact hX₁R lam hlam
    · change lam ∈ eigFinset Y at hlam
      change ‖lam‖ < (∑ x ∈ eigFinset Y, ‖x‖) + 1
      exact (Finset.single_le_sum (f := fun x : ℂ ↦ ‖x‖)
        (fun _ _ ↦ norm_nonneg _) hlam).trans_lt (lt_add_one _)
    · exact hX₂R lam hlam
  have hsum := hasSum_multivarMatrixFun_tsum hR han ![X₁, Y, X₂] hXR
  rw [multivarMatrixFun_gdoi] at hsum
  let emb : ℕ × ℕ → (Fin 3 → ℕ) := fun d ↦ ![d.1, 1, d.2]
  have hemb_inj : Function.Injective emb := fun d₁ d₂ h ↦ by
    ext
    · exact congrFun h 0
    · exact congrFun h 2
  have hsum_emb := (hemb_inj.hasSum_iff ?_).mpr hsum
  · refine hsum_emb.congr_fun fun d ↦ ?_
    dsimp only [Function.comp_apply, emb]
    have hzero : (0 : Fin 3 → ℂ) = ![0, 0, 0] := funext fun i ↦ by fin_cases i <;> rfl
    rw [hzero, multivarPartialDeriv_bivar_mul_mid]
    simp only [iteratedDeriv_id, mul_one, Fin.prod_univ_three, fin3_val_0, fin3_val_1,
      fin3_val_2, fin3_val_succ0, fin3_val_succ1, Nat.factorial_one, Nat.cast_one,
      List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil, pow_one, mul_assoc]
    simp
  · intro q hq
    have hq1 : q 1 ≠ 1 := fun h1 ↦ hq ⟨(q 0, q 2), funext fun i ↦ by fin_cases i <;> simp [emb, h1]⟩
    have hder : multivarPartialDeriv q (fun z : Fin 3 → ℂ ↦ β (z 0, z 2) * z 1) 0 = 0 := by
      have hqeq : q = ![q 0, q 1, q 2] := funext fun i ↦ by fin_cases i <;> rfl
      have hzero : (0 : Fin 3 → ℂ) = ![0, 0, 0] := funext fun i ↦ by fin_cases i <;> rfl
      rw [hqeq, hzero, multivarPartialDeriv_bivar_mul_mid]
      simp [iteratedDeriv_id, hq1]
    simp [hder]

/-- Power-series identity for `gdoi` on a polydisc. -/
theorem gdoi_eq_tsum {β : ℂ × ℂ → ℂ} {R₁ R₂ : ℝ} (hR₁ : 0 < R₁) (hR₂ : 0 < R₂)
    (hβ : AnalyticOnNhd ℂ β {p : ℂ × ℂ | ‖p.1‖ < R₁ ∧ ‖p.2‖ < R₂})
    {X₁ X₂ : Matrix ι ι ℂ}
    (hX₁R : ∀ lam ∈ eigFinset X₁, ‖lam‖ < R₁) (hX₂R : ∀ lam ∈ eigFinset X₂, ‖lam‖ < R₂)
    (Y : Matrix ι ι ℂ) :
    gdoi β X₁ X₂ Y = ∑' d : ℕ × ℕ,
      (bivarPartialDeriv d.1 d.2 β 0 0 / ((d.1.factorial : ℂ) * (d.2.factorial : ℂ))) •
        (X₁ ^ d.1 * Y * X₂ ^ d.2) :=
  (hasSum_gdoi_tsum hR₁ hR₂ hβ hX₁R hX₂R Y).tsum_eq.symm

/-- Analytic power-series form of `eq2-1: conv DOI def` for `convDOI β X₁ X₂ Y`. -/
theorem orderedAnalyticEval_convDOI {β : ℂ × ℂ → ℂ} {R₁ R₂ : ℝ} (hR₁ : 0 < R₁) (hR₂ : 0 < R₂)
    (hβ : AnalyticOnNhd ℂ β {p : ℂ × ℂ | ‖p.1‖ < R₁ ∧ ‖p.2‖ < R₂})
    {X₁ X₂ : Matrix ι ι ℂ} (hX₁ : X₁.IsHermitian) (hX₂ : X₂.IsHermitian)
    (hX₁R : ∀ lam ∈ eigFinset X₁, ‖lam‖ < R₁) (hX₂R : ∀ lam ∈ eigFinset X₂, ‖lam‖ < R₂)
    (Y : Matrix ι ι ℂ) :
    orderedAnalyticEval (fun z : Fin 3 → ℂ ↦ β (z 0, z 2) * z 1) ![X₁, Y, X₂] =
      convDOI β X₁ X₂ Y := by
  let RY : ℝ := (∑ lam ∈ eigFinset Y, ‖lam‖) + 1
  have hRY : 0 < RY := add_pos_of_nonneg_of_pos (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) one_pos
  have hR : ∀ l : Fin 3, 0 < ![R₁, RY, R₂] l :=
    Fin.cases hR₁ (Fin.cases hRY (Fin.cases hR₂ finZeroElim))
  have han : AnalyticOnNhd ℂ (fun z : Fin 3 → ℂ ↦ β (z 0, z 2) * z 1)
      {z : Fin 3 → ℂ | ∀ l, ‖z l‖ < ![R₁, RY, R₂] l} := analyticOnNhd_bivar_mid_mul hβ
  have hXR : ∀ l : Fin 3, ∀ lam ∈ eigFinset (![X₁, Y, X₂] l), ‖lam‖ < ![R₁, RY, R₂] l := by
    intro l lam hlam; fin_cases l
    · exact hX₁R lam hlam
    · change lam ∈ eigFinset Y at hlam
      change ‖lam‖ < (∑ x ∈ eigFinset Y, ‖x‖) + 1
      exact (Finset.single_le_sum (f := fun x : ℂ ↦ ‖x‖)
        (fun _ _ ↦ norm_nonneg _) hlam).trans_lt (lt_add_one _)
    · exact hX₂R lam hlam
  rw [← multivarMatrixFun_eq_orderedAnalyticEval hR han ![X₁, Y, X₂] hXR]
  exact multivarMatrixFun_convDOI β hX₁ hX₂ Y

end ThreeVarSpecializations

/-! ### 4. Proposition 1: Parameter-Part Decomposition and Counterexample -/

section PropositionOne

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The `PP` part of `gdoi β X₁ X₂ Y` equals `gdoi β (semisimplePart X₁) (semisimplePart X₂) Y`. -/
theorem gdoiPartPP_eq_gdoi_semisimplePart (β : ℂ × ℂ → ℂ) (X₁ X₂ Y : Matrix ι ι ℂ) :
    gdoiPartPP β X₁ X₂ Y = gdoi β (semisimplePart X₁) (semisimplePart X₂) Y := by
  by_cases hι : IsEmpty ι
  · simp [gdoiPartPP_def, gdoi_def, eigFinset_eq_empty_of_isEmpty]
  have hnon : Nonempty ι := not_isEmpty_iff.mp hι
  rw [gdoi_def, gdoiPartPP_def]
  simp only [eigFinset_semisimplePart, spectralNilp_semisimplePart, nilpotencyClass_zero,
    Finset.range_one, Finset.sum_singleton, bivarPartialDeriv_zero_zero, Nat.factorial_zero,
    Nat.cast_one, one_mul, div_one, spectralFactor_zero, spectralProj_semisimplePart]

/-- Counterexample showing that the literal parameter-splitting identity of Proposition 1 fails:
for `X₁ = 2 • 1 + Matrix.single 0 1 1`, `X₂ = 3 • 1 + Matrix.single 0 1 1`, `Y = 1`, and the
entire bivariate polynomial `β = Prod.fst`, both `X₁` and `X₂` have nonzero nilpotent parts and
`gdoi β X₁ X₂ Y = X₁` whereas the four-term parameter sum evaluates to `2 • X₁`. -/
theorem counterexample_prop_decomp_param_parts :
    ∃ (X₁ X₂ Y : Matrix (Fin 2) (Fin 2) ℂ) (β : ℂ × ℂ → ℂ),
      AnalyticOnNhd ℂ β Set.univ ∧
      nilpotentPart X₁ ≠ 0 ∧ nilpotentPart X₂ ≠ 0 ∧
      gdoi β X₁ X₂ Y ≠
        gdoi β (semisimplePart X₁) (semisimplePart X₂) Y +
        gdoi β (semisimplePart X₁) (nilpotentPart X₂) Y +
        gdoi β (nilpotentPart X₁) (semisimplePart X₂) Y +
        gdoi β (nilpotentPart X₁) (nilpotentPart X₂) Y := by
  let X₁ : Matrix (Fin 2) (Fin 2) ℂ := (2 : ℂ) • 1 + Matrix.single 0 1 1
  let X₂ : Matrix (Fin 2) (Fin 2) ℂ := (3 : ℂ) • 1 + Matrix.single 0 1 1
  have hnilp_ne : ∀ c : ℂ,
      nilpotentPart (c • (1 : Matrix (Fin 2) (Fin 2) ℂ) + Matrix.single 0 1 1) ≠ 0 :=
      fun c h0 ↦ by
    let A : Matrix (Fin 2) (Fin 2) ℂ := c • 1 + Matrix.single 0 1 1
    have heig : eigFinset A = {c} := by
      ext z
      rw [mem_eigFinset_iff, spectrum.mem_iff, Algebra.algebraMap_eq_smul_one,
        Matrix.isUnit_iff_isUnit_det, Finset.mem_singleton]
      simp only [A, Matrix.det_fin_two, Matrix.sub_apply, Matrix.smul_apply, Matrix.add_apply,
        Matrix.one_apply, Matrix.single, Matrix.of_apply, smul_eq_mul, Fin.isValue, Fin.reduceEq,
        ite_true, ite_false, mul_zero, mul_one, isUnit_iff_ne_zero, not_not]
      simp [sub_eq_zero]
    have hss : semisimplePart A = c • 1 := by
      have hp : spectralProj A c = 1 := by
        have hs := sum_spectralProj A; rwa [heig, Finset.sum_singleton] at hs
      rw [semisimplePart_def, heig, Finset.sum_singleton, hp]
    have hA : A = c • 1 := by
      have h := eq_semisimplePart_add_nilpotentPart A
      rwa [h0, add_zero, hss] at h
    have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M 0 1) hA
    simp [A, Matrix.single] at h01
  have hg_eval : ∀ A B : Matrix (Fin 2) (Fin 2) ℂ, gdoi Prod.fst A B 1 = A := fun A B ↦ by
    rw [gdoi_eq_sum_of_le Prod.fst A B 1 (M₁ := fun _ ↦ Fintype.card (Fin 2) + 2)
      (M₂ := fun _ ↦ Fintype.card (Fin 2) + 2)
      (fun l _ ↦ (nilpotencyClass_spectralNilp_le_card A l).trans (Nat.le_add_right _ 2))
      (fun l _ ↦ (nilpotencyClass_spectralNilp_le_card B l).trans (Nat.le_add_right _ 2))]
    have hinner : ∀ lam₁ ∈ eigFinset A, ∀ lam₂ ∈ eigFinset B,
        (∑ q₁ ∈ Finset.range (Fintype.card (Fin 2) + 2),
          ∑ q₂ ∈ Finset.range (Fintype.card (Fin 2) + 2),
            (bivarPartialDeriv q₁ q₂ Prod.fst lam₁ lam₂ /
              ((q₁.factorial : ℂ) * (q₂.factorial : ℂ))) •
              (spectralFactor A lam₁ q₁ * 1 * spectralFactor B lam₂ q₂)) =
        (lam₁ • spectralProj A lam₁ + spectralNilp A lam₁) * spectralProj B lam₂ := by
      intro lam₁ _ lam₂ _
      have hq2 : ∀ q₁ ∈ Finset.range (Fintype.card (Fin 2) + 2),
          (∑ q₂ ∈ Finset.range (Fintype.card (Fin 2) + 2),
            (bivarPartialDeriv q₁ q₂ Prod.fst lam₁ lam₂ /
              ((q₁.factorial : ℂ) * (q₂.factorial : ℂ))) •
              (spectralFactor A lam₁ q₁ * 1 * spectralFactor B lam₂ q₂)) =
          (bivarPartialDeriv q₁ 0 Prod.fst lam₁ lam₂ / (q₁.factorial : ℂ)) •
            (spectralFactor A lam₁ q₁ * spectralProj B lam₂) := fun q₁ _ ↦ by
        rw [Finset.sum_eq_single 0]
        · simp [spectralFactor_zero]
        · intro q₂ _ hq2; rw [bivarPartialDeriv_fst, ite_eq_right hq2, zero_div, zero_smul]
        · intro h0; exact absurd (Finset.mem_range.mpr (Nat.zero_lt_succ _)) h0
      rw [Finset.sum_congr rfl hq2, Finset.sum_range_succ', Finset.sum_range_succ']
      have hq0 : ∑ k ∈ Finset.range (Fintype.card (Fin 2)),
          (bivarPartialDeriv (k + 1 + 1) 0 Prod.fst lam₁ lam₂ / ((k + 1 + 1).factorial : ℂ)) •
            (spectralFactor A lam₁ (k + 1 + 1) * spectralProj B lam₂) = 0 :=
        Finset.sum_eq_zero fun k _ ↦ by rw [bivarPartialDeriv_fst]; simp
      rw [hq0, zero_add, bivarPartialDeriv_fst, bivarPartialDeriv_fst]
      simp [spectralFactor_zero, spectralFactor_of_ne_zero, add_mul, add_comm]
    rw [Finset.sum_congr rfl fun lam₁ h₁ ↦
      Finset.sum_congr rfl fun lam₂ h₂ ↦ hinner lam₁ h₁ lam₂ h₂]
    simp_rw [← Finset.mul_sum, sum_spectralProj, mul_one, Finset.sum_add_distrib,
      ← eq_sum_spectralProj_add_sum_spectralNilp A]
  refine ⟨X₁, X₂, 1, Prod.fst,
    fun p _ ↦ (ContinuousLinearMap.fst ℂ ℂ ℂ).analyticAt p, hnilp_ne 2, hnilp_ne 3, ?_⟩
  rw [hg_eval, hg_eval, hg_eval, hg_eval, hg_eval]
  have hadd : semisimplePart X₁ + semisimplePart X₁ + nilpotentPart X₁ + nilpotentPart X₁ =
      (2 : ℂ) • X₁ := by
    have hX : semisimplePart X₁ + nilpotentPart X₁ = X₁ :=
      (eq_semisimplePart_add_nilpotentPart X₁).symm
    calc _ = (semisimplePart X₁ + nilpotentPart X₁) + (semisimplePart X₁ + nilpotentPart X₁) := by
          abel
      _ = X₁ + X₁ := by rw [hX]
      _ = (2 : ℂ) • X₁ := by rw [two_smul]
  rw [hadd]
  intro hEq
  have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M 0 0) hEq
  simp [X₁, Matrix.single] at h00

end PropositionOne

end Papers.arxiv_2503_16239
