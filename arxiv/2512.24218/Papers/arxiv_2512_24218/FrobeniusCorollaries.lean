module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuhki Hosoya, "An Equivalence Result on the
   Order of Differentiability in Frobenius' Theorem", arXiv:2512.24218 (v3),
   https://arxiv.org/abs/2512.24218, DOI: https://doi.org/10.23952/cot.2027.11. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.List.TFAE
public import Papers.arxiv_2512_24218.Defs

import Papers.arxiv_2512_24218.FrobeniusTheorem
import Papers.arxiv_2512_24218.QuasiconvexCriteria

/-!
# Full Quasiconvexity Corollaries (Theorem 3 and Proposition 3)

Completion of the full `SatisfiesJacobi`-only statements of Theorem 3 and
Proposition 3 by discharging local normal solution existence through Theorem 1
(`TotalDiffEq.frobenius_iff_satisfiesJacobi`), for Yuhki Hosoya's "An Equivalence Result on the
Order of Differentiability in Frobenius' Theorem" (`arXiv:2512.24218v3`). All results are proved
under standard Lean axioms.

## Main declarations

- **Full Theorem 3**:
  `TotalDiffEq.tfae_quasiconvex_criteria`,
  `TotalDiffEq.localSemimonotone_iff_quasiconvex`,
  `TotalDiffEq.nonnegTangentialLimsup_iff_quasiconvex`, and
  `TotalDiffEq.localSemimonotone_iff_nonnegTangentialLimsup`.
- **Full Proposition 3**:
  `TotalDiffEq.tfae_strictQuasiconvex_criteria`,
  `TotalDiffEq.localStrictSemimonotone_iff_strictQuasiconvex`,
  `TotalDiffEq.hasLocalStrictSemimonotoneField_of_hasPosTangentialLimsup`, and
  `TotalDiffEq.strictQuasiconvex_criteria`.

## Source correspondence

Read against `LI4.tex` (`arXiv:2512.24218v3`):
- Section 4, Theorem 3 (`\label{QC}`, lines 545-611): full three-way equivalence assuming open
  domain `U`, local Lipschitzness, nonvanishing `g`, and `SatisfiesJacobi U g`.
- Section 4, Proposition 3 (`\label{QC2}`, lines 619-657): full equivalence `(I) ↔ (III)` and
  implication `(II) → (I) ∧ (III)` assuming open `U`, local Lipschitzness, nonvanishing `g`, and
  `SatisfiesJacobi U g`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2512_24218

namespace TotalDiffEq

/-! ### Full `SatisfiesJacobi` Statements of Theorem 3 and Prop. 3
-/

section FullCriteria

/-- **Theorem 3 (`\label{QC}`, `LI4.tex:545-611`):**
For a locally Lipschitz nowhere-vanishing vector field `g : U → ℝ^n \ {0}` on an open set `U`
satisfying Jacobi's integrability condition, local semimonotonicity (`HasLocalSemimonotoneField`),
nonnegative tangential `limsup` (`HasNonnegTangentialLimsup`), and quasiconvexity of every
regular solution on a convex domain (`AllRegularSolutionsQuasiconvex`) are equivalent. -/
theorem tfae_quasiconvex_criteria {n : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U)
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hg_lip : LocallyLipschitzOn U g) (hg0 : ∀ x ∈ U, g x ≠ 0)
    (hJac : SatisfiesJacobi U g) :
    [ HasLocalSemimonotoneField U g,
      HasNonnegTangentialLimsup U g,
      AllRegularSolutionsQuasiconvex U g ].TFAE :=
  tfae_quasiconvex_criteria_of_forall_exists hU hg_lip hg0
    ((frobenius_iff_satisfiesJacobi hU hg_lip hg0).1 hJac)

/-- Theorem 3, `(i) ↔ (iii)`: local semimonotonicity is equivalent to quasiconvexity
of every regular solution on a convex domain. -/
theorem localSemimonotone_iff_quasiconvex {n : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U)
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hg_lip : LocallyLipschitzOn U g) (hg0 : ∀ x ∈ U, g x ≠ 0)
    (hJac : SatisfiesJacobi U g) :
    HasLocalSemimonotoneField U g ↔ AllRegularSolutionsQuasiconvex U g :=
  (tfae_quasiconvex_criteria hU hg_lip hg0 hJac).out 1 3

/-- Theorem 3, `(ii) ↔ (iii)`: nonnegative tangential `limsup` is equivalent to
quasiconvexity of every regular solution on a convex domain. -/
theorem nonnegTangentialLimsup_iff_quasiconvex {n : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U)
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hg_lip : LocallyLipschitzOn U g) (hg0 : ∀ x ∈ U, g x ≠ 0)
    (hJac : SatisfiesJacobi U g) :
    HasNonnegTangentialLimsup U g ↔ AllRegularSolutionsQuasiconvex U g :=
  (tfae_quasiconvex_criteria hU hg_lip hg0 hJac).out 2 3

/-- Theorem 3, `(i) ↔ (ii)`: local semimonotonicity is equivalent to nonnegative
tangential `limsup`. -/
theorem localSemimonotone_iff_nonnegTangentialLimsup {n : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U)
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hg_lip : LocallyLipschitzOn U g) (hg0 : ∀ x ∈ U, g x ≠ 0)
    (hJac : SatisfiesJacobi U g) :
    HasLocalSemimonotoneField U g ↔ HasNonnegTangentialLimsup U g :=
  (tfae_quasiconvex_criteria hU hg_lip hg0 hJac).out 1 2

/-- **Proposition 3 (`\label{QC2}`, `LI4.tex:619-657`, TFAE part):**
For a locally Lipschitz nowhere-vanishing vector field `g : U → ℝ^n \ {0}` on an open set `U`
satisfying Jacobi's integrability condition, local strict semimonotonicity (`(I)`) and strict
quasiconvexity of every regular solution on a convex domain (`(III)`) are equivalent. -/
theorem tfae_strictQuasiconvex_criteria {n : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U)
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hg_lip : LocallyLipschitzOn U g) (hg0 : ∀ x ∈ U, g x ≠ 0)
    (hJac : SatisfiesJacobi U g) :
    [ HasLocalStrictSemimonotoneField U g,
      AllRegularSolutionsStrictQuasiconvex U g ].TFAE :=
  tfae_strictQuasiconvex_criteria_of_forall_exists hU hg_lip hg0
    ((frobenius_iff_satisfiesJacobi hU hg_lip hg0).1 hJac)

/-- Proposition 3, `(I) ↔ (III)`: local strict semimonotonicity is equivalent to
strict quasiconvexity of every regular solution on a convex domain. -/
theorem localStrictSemimonotone_iff_strictQuasiconvex {n : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U)
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hg_lip : LocallyLipschitzOn U g) (hg0 : ∀ x ∈ U, g x ≠ 0)
    (hJac : SatisfiesJacobi U g) :
    HasLocalStrictSemimonotoneField U g ↔ AllRegularSolutionsStrictQuasiconvex U g :=
  (tfae_strictQuasiconvex_criteria hU hg_lip hg0 hJac).out 1 2

/-- Proposition 3, `(II) → (I)`: positive tangential `limsup` implies local strict
semimonotonicity. -/
theorem hasLocalStrictSemimonotoneField_of_hasPosTangentialLimsup {n : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U)
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hg_lip : LocallyLipschitzOn U g) (hg0 : ∀ x ∈ U, g x ≠ 0)
    (hJac : SatisfiesJacobi U g) (hpos : HasPosTangentialLimsup U g) :
    HasLocalStrictSemimonotoneField U g :=
  hasLocalStrictSemimonotoneField_of_hasPosTangentialLimsup_of_forall_exists hU hg_lip hg0
    ((frobenius_iff_satisfiesJacobi hU hg_lip hg0).1 hJac) hpos

/-- **Proposition 3 (`\label{QC2}`, `LI4.tex:619-657`, combined statement):**
Under local Lipschitzness and Jacobi's integrability condition on open `U`, `(I) ↔ (III)` and
`(II) → (I) ∧ (III)`. -/
theorem strictQuasiconvex_criteria {n : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U)
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hg_lip : LocallyLipschitzOn U g) (hg0 : ∀ x ∈ U, g x ≠ 0)
    (hJac : SatisfiesJacobi U g) :
    (HasLocalStrictSemimonotoneField U g ↔ AllRegularSolutionsStrictQuasiconvex U g) ∧
      (HasPosTangentialLimsup U g →
        HasLocalStrictSemimonotoneField U g ∧ AllRegularSolutionsStrictQuasiconvex U g) :=
  ⟨localStrictSemimonotone_iff_strictQuasiconvex hU hg_lip hg0 hJac, fun hpos ↦
    ⟨hasLocalStrictSemimonotoneField_of_hasPosTangentialLimsup hU hg_lip hg0 hJac hpos,
      allRegularSolutionsStrictQuasiconvex_of_hasPosTangentialLimsup hU hg_lip hg0 hpos⟩⟩

end FullCriteria

end TotalDiffEq

end Papers.arxiv_2512_24218
