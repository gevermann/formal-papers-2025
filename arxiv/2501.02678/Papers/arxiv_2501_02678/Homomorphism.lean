module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Muhsang Sudadama Lieko Liedokto, "Structures
   of (m,n)-seminearring", arXiv:2501.02678 (v1), https://arxiv.org/abs/2501.02678v1, DOI:
   https://doi.org/10.17632/vjf88c86gr.1. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original author is implied. See README.md.
-/

public import PaperLib.Algebra.Semiring.MNSeminearring.Hom
public import Papers.arxiv_2501_02678.DefsAndExamples
import Mathlib.Algebra.BigOperators.Fin

/-!
# Sections 3.5–3.6 Homomorphisms, Congruences, and Factor Seminearrings (`arXiv:2501.02678v1`)

This module anchors Sections 3.5 and 3.6 of M. S. L. Liedokto,
*Structures of $(m,n)$-seminearring* (`arXiv:2501.02678v1`,
`main.tex`, lines 307–425), connecting the general theory in
`PaperLib.Algebra.MNSeminearring.Hom` to concrete non-degenerate witnesses on
`ex33Seminearring` (`ℝ × ℝ`):
- Section 3.5 Homomorphism of $(m, n)$-seminearrings (lines 307–365):
  - Definitions of homomorphism (`MNSeminearringHom`), monomorphism
    (`MNSeminearringHom.IsMonomorphism`), epimorphism (`MNSeminearringHom.IsEpimorphism`), and
    isomorphism (`MNSeminearringHom.IsIsomorphism` / `MNSeminearringEquiv`), lines 308–324.
  - `MNSeminearringHom.comp`: composition of two homomorphisms is a homomorphism (lines 325–337).
  - `MNSeminearringHom.range_isSubseminearring`: the image `Set.range ψ` of a homomorphism is an
    $(m, n)$-subseminearring of the codomain (lines 338–341, 345–353).
  - `MNSeminearringHom.image_isIdeal_of_surjective`: the image `ψ '' I` of an $(m, n)$-ideal under
    an epimorphism is an $(m, n)$-ideal of the codomain (lines 338–344, 355–365).
- Section 3.6 Factor $(m, n)$-seminearring (lines 366–425):
  - Definition of congruence (`MNSeminearringCongruence`), lines 367–373.
  - `MNSeminearringHom.kerCongruence`: the kernel relation `Ker(ψ) = {(a, b) | ψ(a) = ψ(b)}` of
    any homomorphism is a congruence on the domain (lines 374–387).
  - `MNSeminearringCongruence.Quotient`, `MNSeminearringCongruence.quotient`,
    `MNSeminearringCongruence.quotient_add_mkQuot`, `MNSeminearringCongruence.quotient_mul_mkQuot`,
    `MNSeminearringCongruence.mkHom`, `MNSeminearringCongruence.lift`,
    `MNSeminearringCongruence.lift_unique`, `MNSeminearringHom.quotientKerEquivOfSurjective`
    (`\label{faktor}`, lines 388–425): well-definedness of `f'` and `g'` on `R / ρ`, the factor
    $t$-$(m, n)$-seminearring `(R / ρ, f', g')`, the quotient epimorphism, universal property, and
    the First Isomorphism Theorem.
- Concrete non-degenerate witness on `ex33Seminearring` (`ℝ × ℝ`): the first-coordinate projection
  `ex33FstProjHom : ex33Seminearring → (MNSeminearring.ofSemiring ℝ 2 3 2)` is an epimorphism
  whose kernel congruence identifies pairs with equal first coordinate and whose factor
  seminearring is isomorphic to `(ℝ, +, ·)`.

## Main declarations

- `Papers.arxiv_2501_02678.ex33FstProjHom`,
  `Papers.arxiv_2501_02678.ex33FstProjHom_isEpimorphism`,
  `Papers.arxiv_2501_02678.ex33FstProjQuotientKerEquiv`,
  `Papers.arxiv_2501_02678.ex33FstProj_kerCongruence_iff`,
  `Papers.arxiv_2501_02678.ex33FstProjHom_range_eq_univ`:
  explicit non-semiring homomorphism, epimorphism, kernel congruence, range, and factor
  isomorphism witnesses on `ex33Seminearring`.

## Source correspondence

- `main.tex` (`arXiv:2501.02678v1`, lines 307–425):
  - Lines 308–315: `MNSeminearringHom`.
  - Lines 317–324: `MNSeminearringHom.IsMonomorphism`, `MNSeminearringHom.IsEpimorphism`,
    `MNSeminearringHom.IsIsomorphism`, `MNSeminearringEquiv`.
  - Lines 325–337: `MNSeminearringHom.comp`, `MNSeminearringHom.comp_apply`.
  - Lines 338–365: `MNSeminearringHom.range_isSubseminearring`,
    `MNSeminearringHom.image_isIdeal_of_surjective`.
  - Lines 367–373: `MNSeminearringCongruence`.
  - Lines 374–387: `MNSeminearringHom.kerCongruence`, `MNSeminearringHom.kerCongruence_r`.
  - Lines 388–425: `MNSeminearringCongruence.Quotient`,
    `MNSeminearringCongruence.quotient`, `MNSeminearringCongruence.quotient_add_mkQuot`,
    `MNSeminearringCongruence.quotient_mul_mkQuot`, `MNSeminearringCongruence.mkHom`,
    `MNSeminearringCongruence.mkHom_isEpimorphism`, `MNSeminearringCongruence.lift`,
    `MNSeminearringCongruence.lift_unique`, `MNSeminearringHom.quotientKerEquivOfSurjective`.

## Formalization Notes

None for Sections 3.5–3.6 (`README.md#formalization-notes`).
-/

@[expose] public section

namespace Papers.arxiv_2501_02678

open PaperLib
open PaperLib.MNSeminearring

section Witnesses

/-- First-coordinate projection from `ex33Seminearring` (`ℝ × ℝ`, left `(2, 3)`-seminearring)
onto the ring-induced left `(2, 3)`-seminearring `(ℝ, +, ·)`. -/
def ex33FstProjHom :
    MNSeminearringHom ex33Seminearring (MNSeminearring.ofSemiring ℝ 2 3 2) where
  toFun := Prod.fst
  map_add' a := by
    rw [ex33Seminearring_add, ex33Add_apply, ofSemiring_add, Fin.sum_univ_two]
  map_mul' b := by
    rw [ex33Seminearring_mul, ex33Mul_apply, ofSemiring_mul_eq_prod, Fin.prod_univ_three]

/-- `ex33FstProjHom` is an epimorphism. -/
theorem ex33FstProjHom_isEpimorphism : ex33FstProjHom.IsEpimorphism := by
  intro r
  exact ⟨(r, 0), rfl⟩

/-- The kernel congruence of `ex33FstProjHom` induces an isomorphism from
`(ℝ × ℝ) / Ker(ex33FstProjHom)` onto `(ℝ, +, ·)`. -/
noncomputable def ex33FstProjQuotientKerEquiv :
    MNSeminearringEquiv
      ex33FstProjHom.kerCongruence.quotient
      (MNSeminearring.ofSemiring ℝ 2 3 2) :=
  ex33FstProjHom.quotientKerEquivOfSurjective ex33FstProjHom_isEpimorphism

/-- Explicit characterization of the kernel congruence relation for `ex33FstProjHom`. -/
theorem ex33FstProj_kerCongruence_iff (p q : ℝ × ℝ) :
    ex33FstProjHom.kerCongruence.r p q ↔ p.1 = q.1 :=
  Iff.rfl

/-- The range of `ex33FstProjHom` is the whole codomain `Set.univ`, witnessing surjectivity and
subseminearring preservation. -/
theorem ex33FstProjHom_range_eq_univ :
    Set.range ex33FstProjHom = Set.univ := by
  ext r
  simp [ex33FstProjHom]

end Witnesses

end Papers.arxiv_2501_02678
