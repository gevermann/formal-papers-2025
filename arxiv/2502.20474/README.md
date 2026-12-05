# Abelian Objects in Categories with Normal Projections (`arXiv:2502.20474`)

Lean 4 formalization of Michael Hoefnagel and Zurab Janelidze, *Abelian objects in categories with normal projections* (`arXiv:2502.20474`), inside `namespace Papers.arxiv_2502_20474`.

## Formalization Notes

Notes on minor statement discrepancies and typographical slips observed while formalizing `main.tex` (*Abelian objects in categories with normal projections*, Michael Hoefnagel and Zurab Janelidze, `arXiv:2502.20474`).

### 1. Omitted `f₂ ≫ g₂ = 0` hypothesis in Remark 1.3 (`main.tex`, lines 137-145)

#### Source statement

In Remark 1.3 (`main.tex`, lines 137-145), the authors consider a diagram in a pointed category

```
X₁ --f₁--> Y₁ --g₁--> Z₁
| p       | r ^ s     ^ i
v         v   |       |
X₂ --f₂--> Y₂ --g₂--> Z₂
```

where the left and right squares commute (`f₁ ≫ r = p ≫ f₂` and `s ≫ g₁ = g₂ ≫ i`) and `r` is a split epimorphism with right inverse `s` (`s ≫ r = 𝟙 Y₂`). The remark states:

> If the top right arrow [`g₁`] is a cokernel of the top left arrow [`f₁`] and the bottom right arrow [`g₂`] is an epimorphism, then it is the cokernel of the bottom left arrow [`f₂`].

#### Discrepancy and counterexample

For `g₂ : Y₂ ⟶ Z₂` to be a cokernel of `f₂ : X₂ ⟶ Y₂` in a pointed category, it is necessary that `f₂ ≫ g₂ = 0`. However, `f₂ ≫ g₂ = 0` does not follow from the stated hypotheses, even when `p` is an isomorphism.

In [`Papers.arxiv_2502_20474.remark13_counterexample_in_addCommGrpCat`](Papers/arxiv_2502_20474/Witnesses.lean), we construct a concrete counterexample in `AddCommGrpCat.{u}` taking `X₁ = Y₁ = X₂ = Y₂ = Z₂ = AddCommGrpCat.of (ULift.{u} ℤ)`, `Z₁ = 0`, `f₁ = p = r = s = f₂ = g₂ = 𝟙 _`, and `g₁ = i = 0`:

- Both squares commute (`𝟙 ≫ 𝟙 = 𝟙 ≫ 𝟙` and `𝟙 ≫ 0 = 𝟙 ≫ 0`).
- `s ≫ r = 𝟙 ≫ 𝟙 = 𝟙 Y₂`.
- Since `Z₁` is a zero object, `g₁ = 0 : X₁ ⟶ 0` is a cokernel of `f₁ = 𝟙 X₁`.
- Both `g₂ = 𝟙 _` and `p = 𝟙 _` are epimorphisms (indeed isomorphisms).
- Yet `f₂ ≫ g₂ = 𝟙 _ ≠ 0`, so `g₂` is not a cokernel of `f₂`.

#### Repair in the formalization

In [`Papers.arxiv_2502_20474.isColimit_cokernel_of_splitEpi_diagram`](Papers/arxiv_2502_20474/NormalProjections.lean), the missing condition `w₂ : f₂ ≫ g₂ = 0` is included as an explicit hypothesis; under this hypothesis, the proof in Remark 1.3 goes through verbatim. For the paper's motivating double-product diagram (`main.tex`, lines 131-135), formalized in [`Papers.arxiv_2502_20474.cokernel_snd_of_diag_cokernel`](Papers/arxiv_2502_20474/NormalProjections.lean), we have `f₂ = prod.inl A B` and `g₂ = prod.snd`, so `f₂ ≫ g₂ = 0` holds via `prod.inl_snd A B` and the paper's deduction `(b) ⇒ (a)` is completely unaffected.

### 2. Minor typographical notes in `main.tex`

These minor prose/notation slips are resolved directly in the formalized statements:

1. **Section 1 title (`main.tex`, line 73)**: writes `(A × B)/B ≅ A` where the text (`main.tex`, lines 91-95, 100) treats `π₂ : A × B → B` as a cokernel of `ι₁ : A → A × B` (i.e., `(A × B)/A ≅ B`, matching line 53 `(X × Y)/X ≈ Y`). Both versions (`prod.snd` vs `prod.fst`) are proved equivalent in `hasNormalProjections_iff_fst`.
2. **Codomain of `f` introducing `(EqnA)` (`main.tex`, line 95)**: writes `f : A × B → A` where item `(a)` of Theorem 1.2 (`main.tex`, line 100) states the intended arbitrary codomain `f : A × B → C` (formalized in `isColimit_cokernelCofork_snd_iff` and `hasNormalProjections_tfae`).
3. **Theorem 1.2 proof typo (`main.tex`, line 119)**: writes "To complete the proof, it suffices to show (c) ⇒ (d). Assume (b)." where `(c)` is the assumed hypothesis (and `(b)` implies `(c)`). The formalization in `hasNormalProjections_tfae` proves `(c) ⇒ (d)` directly from `(c)`.
4. **Spelling slip (`main.tex`, line 196)**: writes "normal projects" in place of "normal projections".

## Source & Attribution

- **Title**: *Abelian objects in categories with normal projections*
- **Author(s)**: Michael Hoefnagel, Zurab Janelidze
- **Copyright**: Copyright © 2025 Michael Hoefnagel, Zurab Janelidze (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2502.20474 (`arXiv:2502.20474`); arXiv math.CT (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Scope**: Formalizes all compiled definitions, lemmas, theorems, and remarks in Sections 1 and 2 of `main.tex`, built on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers (`CategoryTheory.Limits`, `CartesianMonoidalCategory`, `AddGrpObj`, `IsCommAddMonObj`, `IsAddMonHom`, `Pointed` limits in `TauCeti`, `CategoryTheory.PtCat`, and `CategoryTheory.IsInternalEqRel`).
- **Remark 1.3 note**: In the general split-epimorphism diagram lemma of Remark 1.3 (`main.tex`, lines 137-145), the zero-composition condition `f₂ ≫ g₂ = 0` on the bottom row is omitted in the source prose; see `## Formalization Notes` for details, the amended theorem [`isColimit_cokernel_of_splitEpi_diagram`](Papers/arxiv_2502_20474/NormalProjections.lean), and a concrete counterexample [`remark13_counterexample_in_addCommGrpCat`](Papers/arxiv_2502_20474/Witnesses.lean).

## Module Inventory & Source Correspondence

| Module | Source section | Main Lean declarations |
|:--- |:--- |:--- |
| [`NormalProjections.lean`](Papers/arxiv_2502_20474/NormalProjections.lean) | Introduction & Section 1 (`LemC`, `EqnA`, `ThmA`, Remark 1.3) | `prodInl_isLimit_kernelFork_snd`, `HasNormalProjections`, `splitEpi_factor_unique`, `exists_splitEpi_factor_iff`, `isColimit_cokernelCofork_snd_iff`, `hasNormalProjections_iff_fst`, `hasNormalProjections_tfae`, `hasNormalProjections_iff_eqnA`, `hasNormalProjections_iff_diag`, `hasNormalProjections_iff_eqnC`, `hasNormalProjections_iff_elem_diag`, `isColimit_cokernel_of_splitEpi_diagram`, `cokernel_snd_of_diag_cokernel` |
| [`AbelianObjects.lean`](Papers/arxiv_2502_20474/AbelianObjects.lean) | Introduction & Section 2 (`(A1)-(A3)`, Theorem 2.1) | `IsSubtraction`, `IsSubtractionHom`, `PropertyA1`, `PropertyA2`, `PropertyA3`, `HasSubtractiveAbelianTheory`, `PropertyA1.hasSubtractiveAbelianTheory`, `addGrpObjOfSubtractionEq`, `isSubtraction_of_group_iff`, `IsAbelianObject`, `isAbelianObject_iff_exists_isSubtraction`, `HasNormalProjections.subtraction_law`, `HasNormalProjections.propertyA1`, `HasNormalProjections.hasSubtractiveAbelianTheory`, `hasSubtractiveAbelianTheory_of_hasFiniteProducts`, `hasSubtractiveAbelianTheory_of_hasBinaryProducts` |
| [`CongruenceHyperextensible.lean`](Papers/arxiv_2502_20474/CongruenceHyperextensible.lean) | Section 2 (Theorem 2.2, Gumm, centralic, normal local projections) | `InternalRel`, `eqnC_iff_kernelPair_shifting`, `IsGummCategory`, `IsCongruenceHyperextensible`, `IsCentralic`, `IsGummCategory.isCongruenceHyperextensible`, `IsCongruenceHyperextensible.isCentralic`, `IsCentralic.hasNormalProjections`, `IsCongruenceHyperextensible.hasNormalProjections`, `IsGummCategory.hasNormalProjections`, `HasNormalLocalProjections`, `isGummCategory_iff_forall_ptCat_isCongruenceHyperextensible`, `IsGummCategory.hasNormalLocalProjections` |
| [`Witnesses.lean`](Papers/arxiv_2502_20474/Witnesses.lean) | Positive, negative & formalization notes instantiations | `addCommGrpCat_isGummCategory`, `addCommGrpCat_hasNormalProjections`, `addCommGrpCat_hasSubtractiveAbelianTheory`, `int_isAbelianObject_addCommGrpCat`, `grpCat_isGummCategory`, `grpCat_hasNormalProjections`, `grpCat_hasNormalLocalProjections`, `grpCat_hasSubtractiveAbelianTheory`, `int_isAbelianObject_grpCat`, `perm3_not_isAbelianObject_grpCat`, `pointed_not_hasNormalProjections`, `pointed_not_isCentralic`, `pointed_not_isCongruenceHyperextensible`, `pointed_not_isGummCategory`, `remark13_counterexample_in_addCommGrpCat` |

## Verification

From the repository root:

```bash
lake build
lake exe runLinter --no-build
lake exe module-system 'Papers.arxiv_2502_20474'
lake exe axioms --module 'Papers.arxiv_2502_20474'
```
