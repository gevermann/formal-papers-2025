module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shuzhen Lv, Philip B. Zhang, "Joint
   equidistributions of mesh patterns 123 and 132 with minus antipodal shadings",
   arXiv:2506.23148, https://arxiv.org/abs/2506.23148. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2506_23148.SummaryShadings

/-!
# Extended Non-Minus-Antipodal Shadings (`arXiv:2506.23148`, Table 12)

Formalizes the extended catalogue of 562 listed (558 distinct) non-minus-antipodal, non-symmetric
jointly equidistributed `(123, 132)` mesh-pattern pairs in Table 12 of Lv
and Zhang (`arXiv:2506.23148`), together with exact algebraic characterizations, Row 1 duplicates,
non-minus-antipodality, non-symmetry, disjointness from the `112` proved minus antipodal
shadings, and the four omitted corner-free pairs `shadingX2NoCorner 3, 4` and
`shadingY2NoCorner 3, 4`.

## Main declarations

- **Table 12 lists, sets, and classes**: `extendedRow1Raw` through
  `extendedRow5Raw`, `extendedRow1Set` through `extendedRow5Set`, `extendedRow1Class` through
  `extendedRow5Class`, `extendedShadings` (`558` distinct), `extendedListedShadings` (`562`
  listed), `extendedListedShadings_length`, and `extendedRow1Raw_duplicates`.
- **Algebraic characterizations of Rows 1–5**: `extendedRow1Set_eq` (`96`), `extendedRow2Set_eq`
  (`56`), `extendedRow3Set_eq` (`56`), `extendedRow3Set_eq_transpose`,
  `innerX2_nine_to_seventeen_not_horizSymm2`, `extendedRow4Set_eq` (`71`), `extendedRow5Set_eq`
  (`71`), and `extendedShadings_card` (`558`).
- **Joint equidistribution, non-antipodality, non-symmetry, and omissions**:
  `isJointlyEquidistributed_extendedShadings`, `isJointlyEquidistributed_extendedListedShadings`,
  `not_isMinusAntipodal_extendedShadings`, `transposeShading_ne_self_extendedShadings`,
  `disjoint_provedMinusAntipodal_extendedShadings`, and `omittedCornerFreeShadings_properties`.

## Source correspondence

`mesh_pattern_123_132-antipodal-r2.tex` (`arXiv:2506.23148`):
- Abstract, and `\label{sec-con}` (lines 120, 155, 1472): `562` listed extended
  pairs (`558` distinct after accounting for the two Row 1 duplicates `{(0,1),(2,1)}` and
  `{(1,0),(1,2)}`).
- `\label{sec-X_2 Y_2}` Remark (lines 1043–1069) and Table 12 (`\label{tab-extend}`, lines
  1531–1998): all five extended rows, including `innerX2 9..17` in Rows 4–5 and the omission of
  `shadingX2NoCorner 3, 4` and `shadingY2NoCorner 3, 4`.
-/

public section

namespace Papers.arxiv_2506_23148

open PatternPerm Combinatorics Combinatorics.MeshPattern
open scoped Finset

/-! ### Verbatim Table 12 lists and class sets -/

/-- Verbatim inner `2 × 2` shadings listed in Row 1 (`X^(1)`/`Y^(1)`) of Table 12. -/
def extendedRow1Raw : List (List (ℕ × ℕ)) := [
  [], [(0, 1)], [(1, 1)], [(2, 1)], [(0, 1), (1, 1)], [(0, 1), (2, 1)], [(1, 1), (2, 1)],
  [(0, 0), (0, 2)], [(1, 0), (1, 2)], [(2, 0), (2, 2)], [(0, 0), (0, 1), (0, 2)],
  [(0, 0), (0, 2), (1, 1)], [(0, 0), (0, 2), (2, 1)], [(0, 1), (1, 0), (1, 2)],
  [(1, 0), (1, 1), (1, 2)], [(1, 0), (1, 2), (2, 1)], [(0, 1), (2, 0), (2, 2)],
  [(1, 1), (2, 0), (2, 2)], [(2, 0), (2, 1), (2, 2)], [(0, 1), (1, 1), (2, 1)],
  [(0, 0), (0, 2), (2, 0), (2, 2)], [(0, 0), (0, 1), (0, 2), (1, 1)],
  [(0, 0), (0, 2), (1, 1), (2, 1)], [(0, 1), (1, 0), (1, 1), (1, 2)],
  [(0, 1), (1, 0), (1, 2), (2, 1)], [(1, 0), (1, 1), (1, 2), (2, 1)],
  [(0, 1), (1, 1), (2, 0), (2, 2)], [(1, 1), (2, 0), (2, 1), (2, 2)],
  [(0, 1), (1, 0), (1, 1), (1, 2), (2, 1)], [(0, 0), (0, 1), (0, 2), (1, 0), (1, 2)],
  [(0, 0), (0, 2), (1, 0), (1, 2), (2, 1)], [(0, 0), (0, 1), (0, 2), (2, 0), (2, 2)],
  [(0, 0), (0, 2), (1, 1), (2, 0), (2, 2)], [(0, 0), (0, 2), (2, 0), (2, 1), (2, 2)],
  [(0, 1), (1, 0), (1, 2), (2, 0), (2, 2)], [(1, 0), (1, 2), (2, 0), (2, 1), (2, 2)],
  [(0, 0), (0, 2), (1, 0), (1, 2), (2, 0), (2, 2)],
  [(0, 0), (0, 1), (0, 2), (1, 0), (1, 1), (1, 2)],
  [(0, 0), (0, 1), (0, 2), (1, 0), (1, 2), (2, 1)],
  [(0, 0), (0, 2), (1, 0), (1, 1), (1, 2), (2, 1)],
  [(0, 0), (0, 1), (0, 2), (1, 1), (2, 0), (2, 2)],
  [(0, 0), (0, 1), (0, 2), (2, 0), (2, 1), (2, 2)],
  [(0, 0), (0, 2), (1, 1), (2, 0), (2, 1), (2, 2)],
  [(0, 1), (1, 0), (1, 1), (1, 2), (2, 0), (2, 2)],
  [(0, 1), (1, 0), (1, 2), (2, 0), (2, 1), (2, 2)],
  [(1, 0), (1, 1), (1, 2), (2, 0), (2, 1), (2, 2)],
  [(0, 0), (0, 1), (0, 2), (1, 0), (1, 1), (1, 2), (2, 1)],
  [(0, 0), (0, 1), (0, 2), (1, 1), (2, 0), (2, 1), (2, 2)],
  [(0, 1), (1, 0), (1, 1), (1, 2), (2, 0), (2, 1), (2, 2)],
  [(0, 0), (0, 1), (0, 2), (1, 0), (1, 2), (2, 0), (2, 2)],
  [(0, 0), (0, 2), (1, 0), (1, 1), (1, 2), (2, 0), (2, 2)],
  [(0, 0), (0, 2), (1, 0), (1, 2), (2, 0), (2, 1), (2, 2)],
  [(0, 0), (0, 1), (0, 2), (1, 0), (1, 1), (1, 2), (2, 0), (2, 2)],
  [(0, 0), (0, 1), (0, 2), (1, 0), (1, 2), (2, 0), (2, 1), (2, 2)],
  [(0, 0), (0, 2), (1, 0), (1, 1), (1, 2), (2, 0), (2, 1), (2, 2)],
  [(0, 0), (0, 1), (0, 2), (1, 0), (1, 1), (1, 2), (2, 0), (2, 1), (2, 2)], [(1, 2)], [(1, 0)],
  [(1, 1), (1, 2)], [(1, 0), (1, 2)], [(1, 0), (1, 1)], [(0, 2), (2, 2)], [(0, 1), (2, 1)],
  [(0, 0), (2, 0)], [(0, 2), (1, 2), (2, 2)], [(0, 2), (1, 1), (2, 2)], [(0, 2), (1, 0), (2, 2)],
  [(0, 1), (1, 2), (2, 1)], [(0, 1), (1, 0), (2, 1)], [(0, 0), (1, 2), (2, 0)],
  [(0, 0), (1, 1), (2, 0)], [(0, 0), (1, 0), (2, 0)], [(0, 2), (1, 1), (1, 2), (2, 2)],
  [(0, 2), (1, 0), (1, 1), (2, 2)], [(0, 1), (1, 1), (1, 2), (2, 1)],
  [(0, 1), (1, 0), (1, 1), (2, 1)], [(0, 0), (1, 1), (1, 2), (2, 0)],
  [(0, 0), (1, 0), (1, 1), (2, 0)], [(0, 1), (0, 2), (1, 2), (2, 1), (2, 2)],
  [(0, 1), (0, 2), (1, 0), (2, 1), (2, 2)], [(0, 0), (0, 2), (1, 2), (2, 0), (2, 2)],
  [(0, 0), (0, 2), (1, 0), (2, 0), (2, 2)], [(0, 0), (0, 1), (1, 2), (2, 0), (2, 1)],
  [(0, 0), (0, 1), (1, 0), (2, 0), (2, 1)], [(0, 1), (0, 2), (1, 1), (1, 2), (2, 1), (2, 2)],
  [(0, 1), (0, 2), (1, 0), (1, 2), (2, 1), (2, 2)],
  [(0, 1), (0, 2), (1, 0), (1, 1), (2, 1), (2, 2)],
  [(0, 0), (0, 2), (1, 1), (1, 2), (2, 0), (2, 2)],
  [(0, 0), (0, 2), (1, 0), (1, 1), (2, 0), (2, 2)],
  [(0, 0), (0, 1), (1, 1), (1, 2), (2, 0), (2, 1)],
  [(0, 0), (0, 1), (1, 0), (1, 2), (2, 0), (2, 1)],
  [(0, 0), (0, 1), (1, 0), (1, 1), (2, 0), (2, 1)],
  [(0, 1), (0, 2), (1, 0), (1, 1), (1, 2), (2, 1), (2, 2)],
  [(0, 0), (0, 1), (1, 0), (1, 1), (1, 2), (2, 0), (2, 1)],
  [(0, 0), (0, 1), (0, 2), (1, 2), (2, 0), (2, 1), (2, 2)],
  [(0, 0), (0, 1), (0, 2), (1, 0), (2, 0), (2, 1), (2, 2)],
  [(0, 0), (0, 1), (0, 2), (1, 1), (1, 2), (2, 0), (2, 1), (2, 2)],
  [(0, 0), (0, 1), (0, 2), (1, 0), (1, 1), (2, 0), (2, 1), (2, 2)]]

/-- Verbatim inner `2 × 2` shadings listed in Row 2 (`X^(2)`/`Y^(3)`) of Table 12. -/
def extendedRow2Raw : List (List (ℕ × ℕ)) := [
  [], [(0, 1)], [(1, 1)], [(2, 1)], [(0, 1), (1, 1)], [(0, 1), (2, 1)], [(1, 1), (2, 1)],
  [(0, 0), (0, 2)], [(1, 0), (1, 2)], [(2, 0), (2, 2)], [(0, 0), (0, 1), (0, 2)],
  [(0, 0), (0, 2), (1, 1)], [(0, 0), (0, 2), (2, 1)], [(0, 1), (1, 0), (1, 2)],
  [(1, 0), (1, 1), (1, 2)], [(1, 0), (1, 2), (2, 1)], [(0, 1), (2, 0), (2, 2)],
  [(1, 1), (2, 0), (2, 2)], [(2, 0), (2, 1), (2, 2)], [(0, 1), (1, 1), (2, 1)],
  [(0, 0), (0, 2), (2, 0), (2, 2)], [(0, 0), (0, 1), (0, 2), (1, 1)],
  [(0, 0), (0, 2), (1, 1), (2, 1)], [(0, 1), (1, 0), (1, 1), (1, 2)],
  [(0, 1), (1, 0), (1, 2), (2, 1)], [(1, 0), (1, 1), (1, 2), (2, 1)],
  [(0, 1), (1, 1), (2, 0), (2, 2)], [(1, 1), (2, 0), (2, 1), (2, 2)],
  [(0, 1), (1, 0), (1, 1), (1, 2), (2, 1)], [(0, 0), (0, 1), (0, 2), (1, 0), (1, 2)],
  [(0, 0), (0, 2), (1, 0), (1, 2), (2, 1)], [(0, 0), (0, 1), (0, 2), (2, 0), (2, 2)],
  [(0, 0), (0, 2), (1, 1), (2, 0), (2, 2)], [(0, 0), (0, 2), (2, 0), (2, 1), (2, 2)],
  [(0, 1), (1, 0), (1, 2), (2, 0), (2, 2)], [(1, 0), (1, 2), (2, 0), (2, 1), (2, 2)],
  [(0, 0), (0, 2), (1, 0), (1, 2), (2, 0), (2, 2)],
  [(0, 0), (0, 1), (0, 2), (1, 0), (1, 1), (1, 2)],
  [(0, 0), (0, 1), (0, 2), (1, 0), (1, 2), (2, 1)],
  [(0, 0), (0, 2), (1, 0), (1, 1), (1, 2), (2, 1)],
  [(0, 0), (0, 1), (0, 2), (1, 1), (2, 0), (2, 2)],
  [(0, 0), (0, 1), (0, 2), (2, 0), (2, 1), (2, 2)],
  [(0, 0), (0, 2), (1, 1), (2, 0), (2, 1), (2, 2)],
  [(0, 1), (1, 0), (1, 1), (1, 2), (2, 0), (2, 2)],
  [(0, 1), (1, 0), (1, 2), (2, 0), (2, 1), (2, 2)],
  [(1, 0), (1, 1), (1, 2), (2, 0), (2, 1), (2, 2)],
  [(0, 0), (0, 1), (0, 2), (1, 0), (1, 1), (1, 2), (2, 1)],
  [(0, 0), (0, 1), (0, 2), (1, 1), (2, 0), (2, 1), (2, 2)],
  [(0, 1), (1, 0), (1, 1), (1, 2), (2, 0), (2, 1), (2, 2)],
  [(0, 0), (0, 1), (0, 2), (1, 0), (1, 2), (2, 0), (2, 2)],
  [(0, 0), (0, 2), (1, 0), (1, 1), (1, 2), (2, 0), (2, 2)],
  [(0, 0), (0, 2), (1, 0), (1, 2), (2, 0), (2, 1), (2, 2)],
  [(0, 0), (0, 1), (0, 2), (1, 0), (1, 1), (1, 2), (2, 0), (2, 2)],
  [(0, 0), (0, 1), (0, 2), (1, 0), (1, 2), (2, 0), (2, 1), (2, 2)],
  [(0, 0), (0, 2), (1, 0), (1, 1), (1, 2), (2, 0), (2, 1), (2, 2)],
  [(0, 0), (0, 1), (0, 2), (1, 0), (1, 1), (1, 2), (2, 0), (2, 1), (2, 2)]]

/-- Verbatim inner `2 × 2` shadings listed in Row 3 (`Y^(2)`/`X^(3)`) of Table 12. -/
def extendedRow3Raw : List (List (ℕ × ℕ)) := [
  [], [(1, 2)], [(1, 1)], [(1, 0)], [(1, 1), (1, 2)], [(1, 0), (1, 2)], [(1, 0), (1, 1)],
  [(0, 2), (2, 2)], [(0, 1), (2, 1)], [(0, 0), (2, 0)], [(0, 2), (1, 2), (2, 2)],
  [(0, 2), (1, 1), (2, 2)], [(0, 2), (1, 0), (2, 2)], [(0, 1), (1, 2), (2, 1)],
  [(0, 1), (1, 1), (2, 1)], [(0, 1), (1, 0), (2, 1)], [(0, 0), (1, 2), (2, 0)],
  [(0, 0), (1, 1), (2, 0)], [(0, 0), (1, 0), (2, 0)], [(1, 0), (1, 1), (1, 2)],
  [(0, 0), (0, 2), (2, 0), (2, 2)], [(0, 2), (1, 1), (1, 2), (2, 2)],
  [(0, 2), (1, 0), (1, 1), (2, 2)], [(0, 1), (1, 1), (1, 2), (2, 1)],
  [(0, 1), (1, 0), (1, 2), (2, 1)], [(0, 1), (1, 0), (1, 1), (2, 1)],
  [(0, 0), (1, 1), (1, 2), (2, 0)], [(0, 0), (1, 0), (1, 1), (2, 0)],
  [(0, 1), (0, 2), (1, 2), (2, 1), (2, 2)], [(0, 1), (0, 2), (1, 0), (2, 1), (2, 2)],
  [(0, 0), (0, 2), (1, 2), (2, 0), (2, 2)], [(0, 0), (0, 2), (1, 1), (2, 0), (2, 2)],
  [(0, 0), (0, 2), (1, 0), (2, 0), (2, 2)], [(0, 0), (0, 1), (1, 2), (2, 0), (2, 1)],
  [(0, 0), (0, 1), (1, 0), (2, 0), (2, 1)], [(0, 1), (1, 0), (1, 1), (1, 2), (2, 1)],
  [(0, 0), (0, 1), (0, 2), (2, 0), (2, 1), (2, 2)],
  [(0, 1), (0, 2), (1, 1), (1, 2), (2, 1), (2, 2)],
  [(0, 1), (0, 2), (1, 0), (1, 2), (2, 1), (2, 2)],
  [(0, 1), (0, 2), (1, 0), (1, 1), (2, 1), (2, 2)],
  [(0, 0), (0, 2), (1, 1), (1, 2), (2, 0), (2, 2)],
  [(0, 0), (0, 2), (1, 0), (1, 2), (2, 0), (2, 2)],
  [(0, 0), (0, 2), (1, 0), (1, 1), (2, 0), (2, 2)],
  [(0, 0), (0, 1), (1, 1), (1, 2), (2, 0), (2, 1)],
  [(0, 0), (0, 1), (1, 0), (1, 2), (2, 0), (2, 1)],
  [(0, 0), (0, 1), (1, 0), (1, 1), (2, 0), (2, 1)],
  [(0, 1), (0, 2), (1, 0), (1, 1), (1, 2), (2, 1), (2, 2)],
  [(0, 0), (0, 2), (1, 0), (1, 1), (1, 2), (2, 0), (2, 2)],
  [(0, 0), (0, 1), (1, 0), (1, 1), (1, 2), (2, 0), (2, 1)],
  [(0, 0), (0, 1), (0, 2), (1, 2), (2, 0), (2, 1), (2, 2)],
  [(0, 0), (0, 1), (0, 2), (1, 1), (2, 0), (2, 1), (2, 2)],
  [(0, 0), (0, 1), (0, 2), (1, 0), (2, 0), (2, 1), (2, 2)],
  [(0, 0), (0, 1), (0, 2), (1, 1), (1, 2), (2, 0), (2, 1), (2, 2)],
  [(0, 0), (0, 1), (0, 2), (1, 0), (1, 2), (2, 0), (2, 1), (2, 2)],
  [(0, 0), (0, 1), (0, 2), (1, 0), (1, 1), (2, 0), (2, 1), (2, 2)],
  [(0, 0), (0, 1), (0, 2), (1, 0), (1, 1), (1, 2), (2, 0), (2, 1), (2, 2)]]

/-- Verbatim inner `2 × 2` shadings listed in Row 4 (`baseX2NoCorner`) of Table 12. -/
def extendedRow4Raw : List (List (ℕ × ℕ)) := [
  [], [(0, 1)], [(1, 1)], [(2, 1)], [(0, 1), (1, 1)], [(0, 1), (2, 1)], [(1, 1), (2, 1)],
  [(0, 0), (0, 2)], [(1, 0), (1, 2)], [(2, 0), (2, 2)], [(0, 0), (0, 1), (0, 2)],
  [(0, 0), (0, 2), (1, 1)], [(0, 0), (0, 2), (2, 1)], [(0, 1), (1, 0), (1, 2)],
  [(1, 0), (1, 1), (1, 2)], [(1, 0), (1, 2), (2, 1)], [(0, 1), (2, 0), (2, 2)],
  [(1, 1), (2, 0), (2, 2)], [(2, 0), (2, 1), (2, 2)], [(0, 1), (1, 1), (2, 1)],
  [(0, 0), (0, 2), (1, 0), (1, 2)], [(1, 0), (1, 2), (2, 0), (2, 2)],
  [(0, 0), (0, 2), (2, 0), (2, 2)], [(0, 0), (0, 1), (0, 2), (1, 1)],
  [(0, 0), (0, 2), (1, 1), (2, 1)], [(0, 0), (0, 1), (0, 2), (2, 1)],
  [(0, 1), (2, 0), (2, 1), (2, 2)], [(0, 1), (1, 0), (1, 1), (1, 2)],
  [(0, 1), (1, 0), (1, 2), (2, 1)], [(1, 0), (1, 1), (1, 2), (2, 1)],
  [(0, 1), (1, 1), (2, 0), (2, 2)], [(1, 1), (2, 0), (2, 1), (2, 2)],
  [(0, 0), (0, 1), (0, 2), (1, 1), (2, 1)], [(0, 1), (1, 1), (2, 0), (2, 1), (2, 2)],
  [(0, 1), (1, 0), (1, 1), (1, 2), (2, 1)], [(0, 0), (0, 1), (0, 2), (1, 0), (1, 2)],
  [(0, 0), (0, 2), (1, 0), (1, 2), (2, 1)], [(0, 0), (0, 1), (0, 2), (2, 0), (2, 2)],
  [(0, 0), (0, 2), (1, 1), (2, 0), (2, 2)], [(0, 0), (0, 2), (2, 0), (2, 1), (2, 2)],
  [(0, 1), (1, 0), (1, 2), (2, 0), (2, 2)], [(1, 0), (1, 2), (2, 0), (2, 1), (2, 2)],
  [(0, 0), (0, 2), (1, 0), (1, 2), (2, 0), (2, 2)],
  [(0, 0), (0, 1), (0, 2), (1, 0), (1, 1), (1, 2)],
  [(0, 0), (0, 1), (0, 2), (1, 0), (1, 2), (2, 1)],
  [(0, 0), (0, 2), (1, 0), (1, 1), (1, 2), (2, 1)],
  [(0, 0), (0, 1), (0, 2), (1, 1), (2, 0), (2, 2)],
  [(0, 0), (0, 1), (0, 2), (2, 0), (2, 1), (2, 2)],
  [(0, 0), (0, 2), (1, 1), (2, 0), (2, 1), (2, 2)],
  [(0, 1), (1, 0), (1, 1), (1, 2), (2, 0), (2, 2)],
  [(0, 1), (1, 0), (1, 2), (2, 0), (2, 1), (2, 2)],
  [(1, 0), (1, 1), (1, 2), (2, 0), (2, 1), (2, 2)],
  [(0, 0), (0, 1), (0, 2), (1, 0), (1, 1), (1, 2), (2, 1)],
  [(0, 0), (0, 1), (0, 2), (1, 1), (2, 0), (2, 1), (2, 2)],
  [(0, 1), (1, 0), (1, 1), (1, 2), (2, 0), (2, 1), (2, 2)],
  [(0, 0), (0, 1), (0, 2), (1, 0), (1, 2), (2, 0), (2, 2)],
  [(0, 0), (0, 2), (1, 0), (1, 1), (1, 2), (2, 0), (2, 2)],
  [(0, 0), (0, 2), (1, 0), (1, 2), (2, 0), (2, 1), (2, 2)],
  [(0, 0), (0, 1), (0, 2), (1, 0), (1, 1), (1, 2), (2, 0), (2, 2)],
  [(0, 0), (0, 1), (0, 2), (1, 0), (1, 2), (2, 0), (2, 1), (2, 2)],
  [(0, 0), (0, 2), (1, 0), (1, 1), (1, 2), (2, 0), (2, 1), (2, 2)],
  [(0, 0), (0, 1), (0, 2), (1, 0), (1, 1), (1, 2), (2, 0), (2, 1), (2, 2)],
  [(0, 0), (1, 0), (1, 1), (1, 2), (2, 0)], [(0, 2), (1, 0), (1, 1), (1, 2), (2, 2)],
  [(0, 0), (0, 1), (1, 1), (2, 0), (2, 1)], [(0, 1), (0, 2), (1, 1), (2, 1), (2, 2)],
  [(0, 1), (0, 2), (1, 1), (1, 2)], [(0, 0), (0, 2), (1, 0), (1, 1), (1, 2), (2, 2)],
  [(0, 0), (1, 0), (1, 1), (1, 2), (2, 0), (2, 2)],
  [(0, 0), (0, 1), (0, 2), (1, 1), (2, 1), (2, 2)],
  [(0, 0), (0, 1), (1, 1), (2, 0), (2, 1), (2, 2)]]

/-- Verbatim inner `2 × 2` shadings listed in Row 5 (`baseY2NoCorner`) of Table 12. -/
def extendedRow5Raw : List (List (ℕ × ℕ)) := [
  [], [(1, 2)], [(1, 1)], [(1, 0)], [(1, 1), (1, 2)], [(1, 0), (1, 2)], [(1, 0), (1, 1)],
  [(0, 2), (2, 2)], [(0, 1), (2, 1)], [(0, 0), (2, 0)], [(0, 2), (1, 2), (2, 2)],
  [(0, 2), (1, 1), (2, 2)], [(0, 2), (1, 0), (2, 2)], [(0, 1), (1, 2), (2, 1)],
  [(0, 1), (1, 1), (2, 1)], [(0, 1), (1, 0), (2, 1)], [(0, 0), (1, 2), (2, 0)],
  [(0, 0), (1, 1), (2, 0)], [(0, 0), (1, 0), (2, 0)], [(1, 0), (1, 1), (1, 2)],
  [(0, 0), (0, 1), (2, 0), (2, 1)], [(0, 1), (0, 2), (2, 1), (2, 2)],
  [(0, 0), (0, 2), (2, 0), (2, 2)], [(0, 2), (1, 1), (1, 2), (2, 2)],
  [(0, 2), (1, 0), (1, 1), (2, 2)], [(0, 1), (1, 1), (1, 2), (2, 1)],
  [(0, 1), (1, 0), (1, 2), (2, 1)], [(0, 1), (1, 0), (1, 1), (2, 1)],
  [(0, 0), (1, 1), (1, 2), (2, 0)], [(0, 0), (1, 0), (1, 1), (2, 0)],
  [(0, 0), (1, 0), (1, 2), (2, 0)], [(0, 2), (1, 0), (1, 2), (2, 2)],
  [(0, 1), (0, 2), (1, 2), (2, 1), (2, 2)], [(0, 1), (0, 2), (1, 0), (2, 1), (2, 2)],
  [(0, 0), (0, 2), (1, 2), (2, 0), (2, 2)], [(0, 0), (0, 2), (1, 1), (2, 0), (2, 2)],
  [(0, 0), (0, 2), (1, 0), (2, 0), (2, 2)], [(0, 0), (0, 1), (1, 2), (2, 0), (2, 1)],
  [(0, 0), (0, 1), (1, 0), (2, 0), (2, 1)], [(0, 1), (1, 0), (1, 1), (1, 2), (2, 1)],
  [(0, 0), (1, 0), (1, 1), (1, 2), (2, 0)], [(0, 2), (1, 0), (1, 1), (1, 2), (2, 2)],
  [(0, 0), (0, 1), (0, 2), (2, 0), (2, 1), (2, 2)],
  [(0, 1), (0, 2), (1, 1), (1, 2), (2, 1), (2, 2)],
  [(0, 1), (0, 2), (1, 0), (1, 2), (2, 1), (2, 2)],
  [(0, 1), (0, 2), (1, 0), (1, 1), (2, 1), (2, 2)],
  [(0, 0), (0, 2), (1, 1), (1, 2), (2, 0), (2, 2)],
  [(0, 0), (0, 2), (1, 0), (1, 2), (2, 0), (2, 2)],
  [(0, 0), (0, 2), (1, 0), (1, 1), (2, 0), (2, 2)],
  [(0, 0), (0, 1), (1, 1), (1, 2), (2, 0), (2, 1)],
  [(0, 0), (0, 1), (1, 0), (1, 2), (2, 0), (2, 1)],
  [(0, 0), (0, 1), (1, 0), (1, 1), (2, 0), (2, 1)],
  [(0, 1), (0, 2), (1, 0), (1, 1), (1, 2), (2, 1), (2, 2)],
  [(0, 0), (0, 2), (1, 0), (1, 1), (1, 2), (2, 0), (2, 2)],
  [(0, 0), (0, 1), (1, 0), (1, 1), (1, 2), (2, 0), (2, 1)],
  [(0, 0), (0, 1), (0, 2), (1, 2), (2, 0), (2, 1), (2, 2)],
  [(0, 0), (0, 1), (0, 2), (1, 1), (2, 0), (2, 1), (2, 2)],
  [(0, 0), (0, 1), (0, 2), (1, 0), (2, 0), (2, 1), (2, 2)],
  [(0, 0), (0, 1), (0, 2), (1, 1), (1, 2), (2, 0), (2, 1), (2, 2)],
  [(0, 0), (0, 1), (0, 2), (1, 0), (1, 2), (2, 0), (2, 1), (2, 2)],
  [(0, 0), (0, 1), (0, 2), (1, 0), (1, 1), (2, 0), (2, 1), (2, 2)],
  [(0, 0), (0, 1), (0, 2), (1, 0), (1, 1), (1, 2), (2, 0), (2, 1), (2, 2)],
  [(0, 0), (0, 1), (0, 2), (1, 1), (2, 1)], [(0, 1), (1, 1), (2, 0), (2, 1), (2, 2)],
  [(0, 0), (0, 2), (1, 0), (1, 1), (1, 2)], [(1, 0), (1, 1), (1, 2), (2, 0), (2, 2)],
  [(1, 0), (1, 1), (2, 0), (2, 1)], [(0, 0), (0, 1), (1, 1), (2, 0), (2, 1), (2, 2)],
  [(0, 0), (0, 1), (0, 2), (1, 1), (2, 1), (2, 2)],
  [(0, 0), (1, 0), (1, 1), (1, 2), (2, 0), (2, 2)],
  [(0, 0), (0, 2), (1, 0), (1, 1), (1, 2), (2, 2)]]

/-- Deduplicated `Finset` of Row 1 inner shadings (`96` elements). -/
def extendedRow1Set : Finset (Finset (ℕ × ℕ)) :=
  (extendedRow1Raw.map List.toFinset).toFinset

/-- Deduplicated `Finset` of Row 2 inner shadings (`56` elements). -/
def extendedRow2Set : Finset (Finset (ℕ × ℕ)) :=
  (extendedRow2Raw.map List.toFinset).toFinset

/-- Deduplicated `Finset` of Row 3 inner shadings (`56` elements). -/
def extendedRow3Set : Finset (Finset (ℕ × ℕ)) :=
  (extendedRow3Raw.map List.toFinset).toFinset

/-- Deduplicated `Finset` of Row 4 inner shadings (`71` elements). -/
def extendedRow4Set : Finset (Finset (ℕ × ℕ)) :=
  (extendedRow4Raw.map List.toFinset).toFinset

/-- Deduplicated `Finset` of Row 5 inner shadings (`71` elements). -/
def extendedRow5Set : Finset (Finset (ℕ × ℕ)) :=
  (extendedRow5Raw.map List.toFinset).toFinset

/-- Full `3 × 3` shadings from Row 1 (`baseX1` and `baseY1`, `192` distinct). -/
def extendedRow1Class : Finset (Finset (ℕ × ℕ)) :=
  extendedRow1Set.image (liftShading baseX1) ∪ extendedRow1Set.image (liftShading baseY1)

/-- Full `3 × 3` shadings from Row 2 (`baseX2` and `baseY3`, `112` distinct). -/
def extendedRow2Class : Finset (Finset (ℕ × ℕ)) :=
  extendedRow2Set.image (liftShading baseX2) ∪ extendedRow2Set.image (liftShading baseY3)

/-- Full `3 × 3` shadings from Row 3 (`baseY2` and `baseX3`, `112` distinct). -/
def extendedRow3Class : Finset (Finset (ℕ × ℕ)) :=
  extendedRow3Set.image (liftShading baseY2) ∪ extendedRow3Set.image (liftShading baseX3)

/-- Full `3 × 3` shadings from Row 4 (`baseX2NoCorner`, `71` distinct). -/
def extendedRow4Class : Finset (Finset (ℕ × ℕ)) :=
  extendedRow4Set.image (liftShading baseX2NoCorner)

/-- Full `3 × 3` shadings from Row 5 (`baseY2NoCorner`, `71` distinct). -/
def extendedRow5Class : Finset (Finset (ℕ × ℕ)) :=
  extendedRow5Set.image (liftShading baseY2NoCorner)

/-- Complete `558`-element set of distinct extended `3 × 3` shadings in Table 12. -/
def extendedShadings : Finset (Finset (ℕ × ℕ)) :=
  extendedRow1Class ∪ extendedRow2Class ∪ extendedRow3Class ∪
    extendedRow4Class ∪ extendedRow5Class

/-- Verbatim `562`-entry list of all `3 × 3` shadings printed in Table 12. -/
def extendedListedShadings : List (Finset (ℕ × ℕ)) :=
  (extendedRow1Raw.map (fun xs ↦ liftShading baseX1 xs.toFinset)) ++
  (extendedRow1Raw.map (fun xs ↦ liftShading baseY1 xs.toFinset)) ++
  (extendedRow2Raw.map (fun xs ↦ liftShading baseX2 xs.toFinset)) ++
  (extendedRow2Raw.map (fun xs ↦ liftShading baseY3 xs.toFinset)) ++
  (extendedRow3Raw.map (fun xs ↦ liftShading baseY2 xs.toFinset)) ++
  (extendedRow3Raw.map (fun xs ↦ liftShading baseX3 xs.toFinset)) ++
  (extendedRow4Raw.map (fun xs ↦ liftShading baseX2NoCorner xs.toFinset)) ++
  (extendedRow5Raw.map (fun xs ↦ liftShading baseY2NoCorner xs.toFinset))

/-! ### Boolean checkers, mask-based injectivity, and algebraic row characterizations -/

private lemma card_image_Icc_of_nodup {α β : Type*} [DecidableEq α]
    (n : ℕ) (f : ℕ → α) (g : α → β)
    (hn : ((List.range' 1 n).map (fun j ↦ g (f j))).Nodup) :
    ((Finset.Icc 1 n).image f).card = n := by
  have hmap : ((List.range' 1 n).map f).map g = (List.range' 1 n).map (fun j ↦ g (f j)) :=
    List.map_map
  have hnodup : ((List.range' 1 n).map f).Nodup :=
    List.Nodup.of_map g (hmap.symm ▸ hn)
  have hset : ((List.range' 1 n).map f).toFinset = (Finset.Icc 1 n).image f := by
    ext x
    simp only [List.mem_toFinset, List.mem_map, List.mem_range', Finset.mem_image, Finset.mem_Icc]
    constructor
    · rintro ⟨j, ⟨i, hi, rfl⟩, rfl⟩
      exact ⟨1 + 1 * i, ⟨by omega, by omega⟩, rfl⟩
    · rintro ⟨j, ⟨hj1, hj2⟩, rfl⟩
      exact ⟨j, ⟨j - 1, by omega, by omega⟩, rfl⟩
  rw [← hset, List.toFinset_card_of_nodup hnodup, List.length_map, List.length_range']

private lemma transposeShading_injective : Function.Injective transposeShading :=
  fun _ _ h ↦ by simpa using congrArg transposeShading h

private def extBoxGrid9 : List (ℕ × ℕ) :=
  [(0, 0), (0, 1), (0, 2), (1, 0), (1, 1), (1, 2), (2, 0), (2, 1), (2, 2)]

private def extEncodeGrid9 (p : ℕ × ℕ → Bool) : ℕ :=
  extBoxGrid9.foldl (fun acc b ↦ if p b then acc + 2 ^ (3 * b.1 + b.2) else acc) 0

private def extMask9 (S : Finset (ℕ × ℕ)) : ℕ :=
  extEncodeGrid9 (fun b ↦ decide (b ∈ S))

private def extMask9List (xs : List (ℕ × ℕ)) : ℕ :=
  extEncodeGrid9 (fun b ↦ decide (b ∈ xs))

private lemma extMask9_toFinset (xs : List (ℕ × ℕ)) :
    extMask9 xs.toFinset = extMask9List xs := by
  simp [extMask9, extMask9List]

private def isHorizSymm2Bool (xs : List (ℕ × ℕ)) : Bool :=
  xs.all (fun b ↦ b.1 ≤ 2 && b.2 ≤ 2 && (b.1, 2 - b.2) ∈ xs)

private def isVertSymm2Bool (xs : List (ℕ × ℕ)) : Bool :=
  xs.all (fun b ↦ b.1 ≤ 2 && b.2 ≤ 2 && (2 - b.1, b.2) ∈ xs)

private lemma isHorizSymm2_of_bool {xs : List (ℕ × ℕ)} (h : isHorizSymm2Bool xs = true) :
    IsHorizSymm2 xs.toFinset := by
  simp only [isHorizSymm2Bool, List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  rw [isHorizSymm2_iff_fin]
  refine ⟨fun b hb ↦ (h b (List.mem_toFinset.mp hb)).1, fun x y ↦ ?_⟩
  simp only [List.mem_toFinset]
  constructor
  · intro hxy
    exact (h (x.val, y.val) hxy).2
  · intro hxy
    have h2 := (h (x.val, 2 - y.val) hxy).2
    have heq : 2 - (2 - y.val) = y.val := by omega
    rwa [heq] at h2

private lemma isVertSymm2_of_bool {xs : List (ℕ × ℕ)} (h : isVertSymm2Bool xs = true) :
    IsVertSymm2 xs.toFinset := by
  simp only [isVertSymm2Bool, List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  rw [isVertSymm2_iff_fin]
  refine ⟨fun b hb ↦ (h b (List.mem_toFinset.mp hb)).1, fun x y ↦ ?_⟩
  simp only [List.mem_toFinset]
  constructor
  · intro hxy
    exact (h (x.val, y.val) hxy).2
  · intro hxy
    have h2 := (h (2 - x.val, y.val) hxy).2
    have heq : 2 - (2 - x.val) = x.val := by omega
    rwa [heq] at h2

private def innerX1Masks16 : List ℕ :=
  (List.range' 1 16).map (fun j ↦ extMask9 (innerX1 j))

private def innerX2Masks8 : List ℕ :=
  (List.range' 1 8).map (fun j ↦ extMask9 (innerX2 j))

private def innerX3Masks8 : List ℕ :=
  (List.range' 1 8).map (fun j ↦ extMask9 (innerX3 j))

private lemma notMem_Icc_1_16_innerX1 {xs : List (ℕ × ℕ)}
    (h : !(innerX1Masks16.contains (extMask9List xs)) = true) :
    xs.toFinset ∉ (Finset.Icc 1 16).image innerX1 := by
  intro hm
  rcases Finset.mem_image.mp hm with ⟨j, hj, heq⟩
  rw [Finset.mem_Icc] at hj
  have h1 : extMask9 xs.toFinset = extMask9 (innerX1 j) := congrArg extMask9 heq.symm
  rw [extMask9_toFinset] at h1
  have hmem : extMask9List xs ∈ innerX1Masks16 := by
    rw [h1, innerX1Masks16, List.mem_map]
    exact ⟨j, List.mem_range'.mpr ⟨j - 1, by omega, by omega⟩, rfl⟩
  simp [hmem] at h

private lemma notMem_Icc_1_8_innerX2 {xs : List (ℕ × ℕ)}
    (h : !(innerX2Masks8.contains (extMask9List xs)) = true) :
    xs.toFinset ∉ (Finset.Icc 1 8).image innerX2 := by
  intro hm
  rcases Finset.mem_image.mp hm with ⟨j, hj, heq⟩
  rw [Finset.mem_Icc] at hj
  have h1 : extMask9 xs.toFinset = extMask9 (innerX2 j) := congrArg extMask9 heq.symm
  rw [extMask9_toFinset] at h1
  have hmem : extMask9List xs ∈ innerX2Masks8 := by
    rw [h1, innerX2Masks8, List.mem_map]
    exact ⟨j, List.mem_range'.mpr ⟨j - 1, by omega, by omega⟩, rfl⟩
  simp [hmem] at h

private lemma notMem_Icc_1_8_innerX3 {xs : List (ℕ × ℕ)}
    (h : !(innerX3Masks8.contains (extMask9List xs)) = true) :
    xs.toFinset ∉ (Finset.Icc 1 8).image innerX3 := by
  intro hm
  rcases Finset.mem_image.mp hm with ⟨j, hj, heq⟩
  rw [Finset.mem_Icc] at hj
  have h1 : extMask9 xs.toFinset = extMask9 (innerX3 j) := congrArg extMask9 heq.symm
  rw [extMask9_toFinset] at h1
  have hmem : extMask9List xs ∈ innerX3Masks8 := by
    rw [h1, innerX3Masks8, List.mem_map]
    exact ⟨j, List.mem_range'.mpr ⟨j - 1, by omega, by omega⟩, rfl⟩
  simp [hmem] at h

private def extSig (S : Finset (ℕ × ℕ)) : List Bool :=
  extBoxGrid9.map (fun b ↦ decide (b ∈ S))

private def extSigList (xs : List (ℕ × ℕ)) : List Bool :=
  extBoxGrid9.map (fun b ↦ decide (b ∈ xs))

private lemma extSig_toFinset (xs : List (ℕ × ℕ)) :
    extSig xs.toFinset = extSigList xs := by
  simp [extSig, extSigList]

private inductive SigTrie
  | empty
  | leaf
  | node (l r : SigTrie)

private def SigTrie.mem : List Bool → SigTrie → Bool
  | [], .leaf => true
  | false :: bs, .node l _ => SigTrie.mem bs l
  | true :: bs, .node _ r => SigTrie.mem bs r
  | _, _ => false

private def SigTrie.insert : List Bool → SigTrie → Option SigTrie
  | [], .empty => some .leaf
  | false :: bs, .empty =>
    match SigTrie.insert bs .empty with
    | some l' => some (.node l' .empty)
    | none => none
  | false :: bs, .node l r =>
    match SigTrie.insert bs l with
    | some l' => some (.node l' r)
    | none => none
  | true :: bs, .empty =>
    match SigTrie.insert bs .empty with
    | some r' => some (.node .empty r')
    | none => none
  | true :: bs, .node l r =>
    match SigTrie.insert bs r with
    | some r' => some (.node l r')
    | none => none
  | _, _ => none

private lemma SigTrie.insert_not_mem {k : List Bool} {t t' : SigTrie}
    (h : SigTrie.insert k t = some t') : SigTrie.mem k t = false := by
  induction k generalizing t t' with
  | nil => cases t <;> simp_all [SigTrie.insert, SigTrie.mem]
  | cons b bs ih =>
    cases b <;> cases t with
    | empty => simp [SigTrie.mem]
    | leaf => simp [SigTrie.insert] at h
    | node l r =>
      simp only [SigTrie.insert, SigTrie.mem] at h ⊢
      split at h <;> cases h
      exact ih ‹_›

private lemma SigTrie.mem_insert_self {k : List Bool} {t t' : SigTrie}
    (h : SigTrie.insert k t = some t') : SigTrie.mem k t' = true := by
  induction k generalizing t t' with
  | nil =>
    cases t <;> simp only [SigTrie.insert] at h
    · cases h; rfl
    · cases h
    · cases h
  | cons b bs ih =>
    cases b <;> cases t <;> simp only [SigTrie.insert] at h
    · split at h <;> cases h; exact ih ‹_›
    · cases h
    · split at h <;> cases h; exact ih ‹_›
    · split at h <;> cases h; exact ih ‹_›
    · cases h
    · split at h <;> cases h; exact ih ‹_›

private lemma SigTrie.mem_insert_mono {k x : List Bool} {t t' : SigTrie}
    (h : SigTrie.insert x t = some t') (hm : SigTrie.mem k t = true) :
    SigTrie.mem k t' = true := by
  induction x generalizing k t t' with
  | nil =>
    cases t <;> simp only [SigTrie.insert] at h
    · cases h; simp [SigTrie.mem] at hm
    · cases h
    · cases h
  | cons b bs ih =>
    cases b <;> cases t <;> simp only [SigTrie.insert] at h
    · split at h <;> cases h; simp [SigTrie.mem] at hm
    · cases h
    · split at h <;> cases h
      cases k with
      | nil => simp [SigTrie.mem] at hm
      | cons kb kbs =>
        cases kb <;> simp only [SigTrie.mem] at hm ⊢
        · exact ih ‹_› hm
        · exact hm
    · split at h <;> cases h; simp [SigTrie.mem] at hm
    · cases h
    · split at h <;> cases h
      cases k with
      | nil => simp [SigTrie.mem] at hm
      | cons kb kbs =>
        cases kb <;> simp only [SigTrie.mem] at hm ⊢
        · exact hm
        · exact ih ‹_› hm

private def insertAllSig (t : SigTrie) : List (List (ℕ × ℕ)) → Bool
  | [] => true
  | xs :: rest =>
    match SigTrie.insert (extSigList xs) t with
    | some t' => insertAllSig t' rest
    | none => false

private lemma insertAllSig_spec :
    ∀ (l : List (List (ℕ × ℕ))) (t : SigTrie),
      insertAllSig t l = true →
      (l.map extSigList).Nodup ∧ ∀ xs ∈ l, SigTrie.mem (extSigList xs) t = false
  | [], _, _ => ⟨List.nodup_nil, fun _ h ↦ by simp at h⟩
  | xs :: rest, t, h => by
    simp only [insertAllSig] at h
    split at h
    next t' ht' =>
      have ⟨hnodup, hnotmem⟩ := insertAllSig_spec rest t' h
      refine ⟨List.nodup_cons.mpr ⟨?_, hnodup⟩, fun ys hys ↦ ?_⟩
      · intro hmem
        rw [List.mem_map] at hmem
        rcases hmem with ⟨ys, hys, heq⟩
        have hf := hnotmem ys hys
        rw [heq, SigTrie.mem_insert_self ht'] at hf
        cases hf
      · simp only [List.mem_cons] at hys
        rcases hys with rfl | hys
        · exact SigTrie.insert_not_mem ht'
        · by_contra htrue
          simp only [Bool.not_eq_false] at htrue
          have hf := hnotmem ys hys
          rw [SigTrie.mem_insert_mono ht' htrue] at hf
          cases hf
    · cases h

private lemma extMask9_nodup_card_le {S : Finset (Finset (ℕ × ℕ))}
    {sub : List (List (ℕ × ℕ))} {k : ℕ}
    (hsub : ∀ xs ∈ sub, xs.toFinset ∈ S)
    (htrie : insertAllSig .empty sub = true)
    (hlen : sub.length = k) :
    k ≤ S.card := by
  have hnodup : (sub.map extSigList).Nodup := (insertAllSig_spec sub .empty htrie).1
  have hnodup' : (sub.map List.toFinset).Nodup := by
    have hmap : (sub.map List.toFinset).map extSig = sub.map extSigList := by
      simp [List.map_map, Function.comp_def, extSig_toFinset]
    exact List.Nodup.of_map extSig (hmap.symm ▸ hnodup)
  have hsubSet : (sub.map List.toFinset).toFinset ⊆ S := by
    intro T hT
    rw [List.mem_toFinset, List.mem_map] at hT
    rcases hT with ⟨xs, hxs, rfl⟩
    exact hsub xs hxs
  calc
    k = (sub.map List.toFinset).length := by rw [List.length_map, hlen]
    _ = (sub.map List.toFinset).toFinset.card := (List.toFinset_card_of_nodup hnodup').symm
    _ ≤ S.card := Finset.card_le_card hsubSet

/-- Verbatim list lengths (`98, 56, 56, 71, 71`) and total `562` listed extended pairs. -/
theorem extendedListedShadings_length :
    extendedRow1Raw.length = 98 ∧ extendedRow2Raw.length = 56 ∧
      extendedRow3Raw.length = 56 ∧ extendedRow4Raw.length = 71 ∧
      extendedRow5Raw.length = 71 ∧ extendedListedShadings.length = 562 := by
  have h1 : extendedRow1Raw.length = 98 := by decide
  have h2 : extendedRow2Raw.length = 56 := by decide
  have h3 : extendedRow3Raw.length = 56 := by decide
  have h4 : extendedRow4Raw.length = 71 := by decide
  have h5 : extendedRow5Raw.length = 71 := by decide
  refine ⟨h1, h2, h3, h4, h5, ?_⟩
  simp only [extendedListedShadings, List.length_append, List.length_map, h1, h2, h3, h4, h5]

/-- The elements `{(0, 1), (2, 1)}` and `{(1, 0), (1, 2)}` each appear twice in
`extendedRow1Raw`, accounting for `98` listed vs `96` distinct entries (`562` vs `558`). -/
theorem extendedRow1Raw_duplicates :
    extendedRow1Raw[5]? = some [(0, 1), (2, 1)] ∧
      extendedRow1Raw[62]? = some [(0, 1), (2, 1)] ∧
      extendedRow1Raw[8]? = some [(1, 0), (1, 2)] ∧
      extendedRow1Raw[59]? = some [(1, 0), (1, 2)] := by
  decide

/-- Exact algebraic characterization of `extendedRow1Set` (`96` elements). -/
theorem extendedRow1Set_eq :
    extendedRow1Set =
      (horizSymm2Shadings ∪ vertSymm2Shadings) \ (Finset.Icc 1 16).image innerX1 ∧
      extendedRow1Set.card = 96 := by
  have hall : extendedRow1Raw.all (fun xs ↦
      (isHorizSymm2Bool xs || isVertSymm2Bool xs) &&
        !(innerX1Masks16.contains (extMask9List xs))) = true := by
    decide
  have hsub : extendedRow1Set ⊆
      (horizSymm2Shadings ∪ vertSymm2Shadings) \ (Finset.Icc 1 16).image innerX1 := by
    intro S hS
    rw [extendedRow1Set, List.mem_toFinset, List.mem_map] at hS
    rcases hS with ⟨xs, hxs, rfl⟩
    have hchk := List.all_eq_true.mp hall xs hxs
    simp only [Bool.and_eq_true, Bool.or_eq_true] at hchk
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_union.mpr ?_, notMem_Icc_1_16_innerX1 hchk.2⟩
    rcases hchk.1 with hh | hv
    · exact Or.inl (mem_horizSymm2Shadings.mpr (isHorizSymm2_of_bool hh))
    · exact Or.inr (mem_vertSymm2Shadings.mpr (isVertSymm2_of_bool hv))
  have h16sub : (Finset.Icc 1 16).image innerX1 ⊆ horizSymm2Shadings ∪ vertSymm2Shadings := by
    intro S hS
    rcases Finset.mem_image.mp hS with ⟨j, hj, rfl⟩
    rw [Finset.mem_Icc] at hj
    rcases innerX1_horiz_or_vert_symm_one_to_sixteen hj.1 hj.2 with h | h
    · exact Finset.mem_union_left _ (mem_horizSymm2Shadings.mpr h)
    · exact Finset.mem_union_right _ (mem_vertSymm2Shadings.mpr h)
  have h16card : ((Finset.Icc 1 16).image innerX1).card = 16 :=
    card_image_Icc_of_nodup 16 innerX1 extMask9 (by decide)
  have htargetCard :
      ((horizSymm2Shadings ∪ vertSymm2Shadings) \ (Finset.Icc 1 16).image innerX1).card = 96 := by
    rw [Finset.card_sdiff_of_subset h16sub, card_horizSymm2_union_vertSymm2Shadings.2, h16card]
  let row1Dedup := (extendedRow1Raw.eraseIdx 62).eraseIdx 59
  have hcardGe : 96 ≤ extendedRow1Set.card :=
    extMask9_nodup_card_le (S := extendedRow1Set) (sub := row1Dedup)
      (fun xs hxs ↦ List.mem_toFinset.mpr (List.mem_map.mpr
        ⟨xs, (List.eraseIdx_sublist _ _).mem ((List.eraseIdx_sublist _ _).mem hxs), rfl⟩))
      (by decide) (by decide)
  have hcardTarget :
      ((horizSymm2Shadings ∪ vertSymm2Shadings) \ (Finset.Icc 1 16).image innerX1).card ≤
        extendedRow1Set.card := by
    rw [htargetCard]; exact hcardGe
  have heq := Finset.eq_of_subset_of_card_le hsub hcardTarget
  exact ⟨heq, heq ▸ htargetCard⟩

/-- Exact algebraic characterization of `extendedRow2Set` (`56` elements). -/
theorem extendedRow2Set_eq :
    extendedRow2Set = horizSymm2Shadings \ (Finset.Icc 1 8).image innerX2 ∧
      extendedRow2Set.card = 56 := by
  have hall : extendedRow2Raw.all (fun xs ↦
      isHorizSymm2Bool xs && !(innerX2Masks8.contains (extMask9List xs))) = true := by
    decide
  have hsub : extendedRow2Set ⊆ horizSymm2Shadings \ (Finset.Icc 1 8).image innerX2 := by
    intro S hS
    rw [extendedRow2Set, List.mem_toFinset, List.mem_map] at hS
    rcases hS with ⟨xs, hxs, rfl⟩
    have hchk := List.all_eq_true.mp hall xs hxs
    rw [Bool.and_eq_true] at hchk
    exact Finset.mem_sdiff.mpr
      ⟨mem_horizSymm2Shadings.mpr (isHorizSymm2_of_bool hchk.1), notMem_Icc_1_8_innerX2 hchk.2⟩
  have h8sub : (Finset.Icc 1 8).image innerX2 ⊆ horizSymm2Shadings := by
    intro S hS
    rcases Finset.mem_image.mp hS with ⟨j, hj, rfl⟩
    rw [Finset.mem_Icc] at hj
    exact mem_horizSymm2Shadings.mpr (innerX2_isHorizSymm2_one_to_eight hj.1 hj.2)
  have h8card : ((Finset.Icc 1 8).image innerX2).card = 8 :=
    card_image_Icc_of_nodup 8 innerX2 extMask9 (by decide)
  have htargetCard : (horizSymm2Shadings \ (Finset.Icc 1 8).image innerX2).card = 56 := by
    rw [Finset.card_sdiff_of_subset h8sub, card_horizSymm2Shadings, h8card]
  have hcardGe : 56 ≤ extendedRow2Set.card :=
    extMask9_nodup_card_le (S := extendedRow2Set) (sub := extendedRow2Raw)
      (fun xs hxs ↦ List.mem_toFinset.mpr (List.mem_map.mpr ⟨xs, hxs, rfl⟩))
      (by decide) (by decide)
  have hcardTarget : (horizSymm2Shadings \ (Finset.Icc 1 8).image innerX2).card ≤
      extendedRow2Set.card := by
    rw [htargetCard]; exact hcardGe
  have heq := Finset.eq_of_subset_of_card_le hsub hcardTarget
  exact ⟨heq, heq ▸ htargetCard⟩

private lemma innerX3_isVertSymm2_one_to_eight {j : ℕ} (hj1 : 1 ≤ j) (hj8 : j ≤ 8) :
    IsVertSymm2 (innerX3 j) := by
  match j with
  | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 => decide
  | 0 | _ + 9 => omega

/-- Exact algebraic characterization of `extendedRow3Set` (`56` elements). -/
theorem extendedRow3Set_eq :
    extendedRow3Set = vertSymm2Shadings \ (Finset.Icc 1 8).image innerX3 ∧
      extendedRow3Set.card = 56 := by
  have hall : extendedRow3Raw.all (fun xs ↦
      isVertSymm2Bool xs && !(innerX3Masks8.contains (extMask9List xs))) = true := by
    decide
  have hsub : extendedRow3Set ⊆ vertSymm2Shadings \ (Finset.Icc 1 8).image innerX3 := by
    intro S hS
    rw [extendedRow3Set, List.mem_toFinset, List.mem_map] at hS
    rcases hS with ⟨xs, hxs, rfl⟩
    have hchk := List.all_eq_true.mp hall xs hxs
    rw [Bool.and_eq_true] at hchk
    exact Finset.mem_sdiff.mpr
      ⟨mem_vertSymm2Shadings.mpr (isVertSymm2_of_bool hchk.1), notMem_Icc_1_8_innerX3 hchk.2⟩
  have h8sub : (Finset.Icc 1 8).image innerX3 ⊆ vertSymm2Shadings := by
    intro S hS
    rcases Finset.mem_image.mp hS with ⟨j, hj, rfl⟩
    rw [Finset.mem_Icc] at hj
    exact mem_vertSymm2Shadings.mpr (innerX3_isVertSymm2_one_to_eight hj.1 hj.2)
  have h8card : ((Finset.Icc 1 8).image innerX3).card = 8 :=
    card_image_Icc_of_nodup 8 innerX3 extMask9 (by decide)
  have htargetCard : (vertSymm2Shadings \ (Finset.Icc 1 8).image innerX3).card = 56 := by
    rw [Finset.card_sdiff_of_subset h8sub, card_vertSymm2Shadings, h8card]
  have hcardGe : 56 ≤ extendedRow3Set.card :=
    extMask9_nodup_card_le (S := extendedRow3Set) (sub := extendedRow3Raw)
      (fun xs hxs ↦ List.mem_toFinset.mpr (List.mem_map.mpr ⟨xs, hxs, rfl⟩))
      (by decide) (by decide)
  have hcardTarget : (vertSymm2Shadings \ (Finset.Icc 1 8).image innerX3).card ≤
      extendedRow3Set.card := by
    rw [htargetCard]; exact hcardGe
  have heq := Finset.eq_of_subset_of_card_le hsub hcardTarget
  exact ⟨heq, heq ▸ htargetCard⟩

/-- The `innerX3 1..8` family equals the transpose of `innerX2 1..8`, so `extendedRow3Set` is the
transpose of `extendedRow2Set`. -/
theorem extendedRow3Set_eq_transpose :
    ((Finset.Icc 1 8).image innerX3 = ((Finset.Icc 1 8).image innerX2).image transposeShading) ∧
      extendedRow3Set = extendedRow2Set.image transposeShading := by
  have h32 : (Finset.Icc 1 8).image innerX3 =
      ((Finset.Icc 1 8).image innerX2).image transposeShading := by
    have ht : ∀ j, 1 ≤ j → j ≤ 8 → transposeShading (innerX2 j) = innerX3 j := by
      intro j hj1 hj8
      rw [transposeShading_eq_image_swap]
      match j with
      | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 => decide
      | 0 | _ + 9 => omega
    ext S
    simp only [Finset.mem_image, Finset.mem_Icc]
    constructor
    · rintro ⟨j, ⟨hj1, hj8⟩, rfl⟩
      exact ⟨innerX2 j, ⟨j, ⟨hj1, hj8⟩, rfl⟩, ht j hj1 hj8⟩
    · rintro ⟨T, ⟨j, ⟨hj1, hj8⟩, rfl⟩, rfl⟩
      exact ⟨j, ⟨hj1, hj8⟩, (ht j hj1 hj8).symm⟩
  have hVH : vertSymm2Shadings = horizSymm2Shadings.image transposeShading := by
    ext S
    rw [Finset.mem_image, mem_vertSymm2Shadings]
    constructor
    · intro hS
      refine ⟨transposeShading S, mem_horizSymm2Shadings.mpr ?_,
        transposeShading_transposeShading S⟩
      have hS' := (isVertSymm2_iff_fin S).mp hS
      rw [isHorizSymm2_iff_fin]
      refine ⟨fun ⟨a, b⟩ hab ↦ ?_, fun x y ↦ ?_⟩
      · rw [mem_transposeShading] at hab
        exact ⟨(hS'.1 (b, a) hab).2, (hS'.1 (b, a) hab).1⟩
      · rw [mem_transposeShading, mem_transposeShading]
        exact hS'.2 y x
    · rintro ⟨T, hT, rfl⟩
      rw [mem_horizSymm2Shadings, isHorizSymm2_iff_fin] at hT
      rw [isVertSymm2_iff_fin]
      refine ⟨fun ⟨a, b⟩ hab ↦ ?_, fun x y ↦ ?_⟩
      · rw [mem_transposeShading] at hab
        exact ⟨(hT.1 (b, a) hab).2, (hT.1 (b, a) hab).1⟩
      · rw [mem_transposeShading, mem_transposeShading]
        exact hT.2 y x
  refine ⟨h32, ?_⟩
  rw [extendedRow3Set_eq.1, extendedRow2Set_eq.1, hVH, h32,
    Finset.image_sdiff _ _ transposeShading_injective]

/-- All nine length-2 shadings `innerX2 9..17` fail horizontal symmetry, and `innerX2 13..17`
fail both horizontal and vertical symmetry. -/
theorem innerX2_nine_to_seventeen_not_horizSymm2 :
    (∀ j, 9 ≤ j → j ≤ 17 → ¬ IsHorizSymm2 (innerX2 j)) ∧
      (∀ j, 13 ≤ j → j ≤ 17 → ¬ IsVertSymm2 (innerX2 j)) := by
  refine ⟨fun j hj9 hj17 ↦ ?_, fun j hj13 hj17 ↦ ?_⟩
  · match j with
    | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 16 | 17 => decide
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | _ + 18 => omega
  · match j with
    | 13 | 14 | 15 | 16 | 17 => decide
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | _ + 18 => omega

private lemma extendedRow4_tail_eq :
    ((extendedRow4Raw.drop 62).map List.toFinset).toFinset = (Finset.Icc 9 17).image innerX2 := by
  have hdrop : extendedRow4Raw.drop 62 =
      [[(0, 0), (1, 0), (1, 1), (1, 2), (2, 0)], [(0, 2), (1, 0), (1, 1), (1, 2), (2, 2)],
       [(0, 0), (0, 1), (1, 1), (2, 0), (2, 1)], [(0, 1), (0, 2), (1, 1), (2, 1), (2, 2)],
       [(0, 1), (0, 2), (1, 1), (1, 2)], [(0, 0), (0, 2), (1, 0), (1, 1), (1, 2), (2, 2)],
       [(0, 0), (1, 0), (1, 1), (1, 2), (2, 0), (2, 2)],
       [(0, 0), (0, 1), (0, 2), (1, 1), (2, 1), (2, 2)],
       [(0, 0), (0, 1), (1, 1), (2, 0), (2, 1), (2, 2)]] := by decide
  rw [hdrop]
  ext S
  simp only [List.map_cons, List.map_nil, List.toFinset_cons, List.toFinset_nil,
    Finset.mem_insert, Finset.notMem_empty, or_false, Finset.mem_image, Finset.mem_Icc]
  constructor
  · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
    · exact ⟨9, by omega, by decide⟩
    · exact ⟨10, by omega, by decide⟩
    · exact ⟨11, by omega, by decide⟩
    · exact ⟨12, by omega, by decide⟩
    · exact ⟨13, by omega, by decide⟩
    · exact ⟨14, by omega, by decide⟩
    · exact ⟨15, by omega, by decide⟩
    · exact ⟨16, by omega, by decide⟩
    · exact ⟨17, by omega, by decide⟩
  · rintro ⟨j, ⟨hj9, hj17⟩, rfl⟩
    match j with
    | 9 => exact Or.inl (by decide)
    | 10 => exact Or.inr (Or.inl (by decide))
    | 11 => exact Or.inr (Or.inr (Or.inl (by decide)))
    | 12 => exact Or.inr (Or.inr (Or.inr (Or.inl (by decide))))
    | 13 => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by decide)))))
    | 14 => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by decide))))))
    | 15 => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by decide)))))))
    | 16 => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by decide))))))))
    | 17 => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by decide))))))))
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | _ + 18 => omega

/-- Exact algebraic characterization of `extendedRow4Set` (`71` elements). -/
theorem extendedRow4Set_eq :
    extendedRow4Set =
      (horizSymm2Shadings \ {innerX2 3, innerX2 4}) ∪ (Finset.Icc 9 17).image innerX2 ∧
      extendedRow4Set.card = 71 := by
  let m3 : ℕ := extMask9 (innerX2 3)
  let m4 : ℕ := extMask9 (innerX2 4)
  have htake : (extendedRow4Raw.take 62).all (fun xs ↦
      isHorizSymm2Bool xs && extMask9List xs != m3 && extMask9List xs != m4) = true := by
    decide
  have hsplit : extendedRow4Raw = extendedRow4Raw.take 62 ++ extendedRow4Raw.drop 62 :=
    (List.take_append_drop 62 extendedRow4Raw).symm
  have hsub1 : ((extendedRow4Raw.take 62).map List.toFinset).toFinset ⊆
      horizSymm2Shadings \ {innerX2 3, innerX2 4} := by
    intro S hS
    rw [List.mem_toFinset, List.mem_map] at hS
    rcases hS with ⟨xs, hxs, rfl⟩
    have hchk := List.all_eq_true.mp htake xs hxs
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at hchk
    refine Finset.mem_sdiff.mpr ⟨mem_horizSymm2Shadings.mpr (isHorizSymm2_of_bool hchk.1.1), ?_⟩
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rintro (heq | heq)
    · exact hchk.1.2 (by rw [← extMask9_toFinset, heq])
    · exact hchk.2 (by rw [← extMask9_toFinset, heq])
  have hsub : extendedRow4Set ⊆
      (horizSymm2Shadings \ {innerX2 3, innerX2 4}) ∪ (Finset.Icc 9 17).image innerX2 := by
    rw [extendedRow4Set, hsplit, List.map_append, List.toFinset_append, extendedRow4_tail_eq]
    exact Finset.union_subset_union_left hsub1
  have h34sub : ({innerX2 3, innerX2 4} : Finset (Finset (ℕ × ℕ))) ⊆ horizSymm2Shadings := by
    intro S hS
    simp only [Finset.mem_insert, Finset.mem_singleton] at hS
    rcases hS with rfl | rfl
    · exact mem_horizSymm2Shadings.mpr (innerX2_isHorizSymm2_one_to_eight (by omega) (by omega))
    · exact mem_horizSymm2Shadings.mpr (innerX2_isHorizSymm2_one_to_eight (by omega) (by omega))
  have h34card : ({innerX2 3, innerX2 4} : Finset (Finset (ℕ × ℕ))).card = 2 := by
    refine Finset.card_pair ?_
    intro h
    have hm : extMask9 (innerX2 3) = extMask9 (innerX2 4) := congrArg extMask9 h
    revert hm; decide
  have hdisj : Disjoint (horizSymm2Shadings \ {innerX2 3, innerX2 4})
      ((Finset.Icc 9 17).image innerX2) := by
    rw [Finset.disjoint_right]
    intro S hS hm
    rcases Finset.mem_image.mp hS with ⟨j, hj, rfl⟩
    rw [Finset.mem_Icc] at hj
    exact innerX2_nine_to_seventeen_not_horizSymm2.1 j hj.1 hj.2
      (mem_horizSymm2Shadings.mp (Finset.sdiff_subset hm))
  have h9card : ((Finset.Icc 9 17).image innerX2).card = 9 := by
    have hnodup : ((List.range' 9 9).map (fun j ↦ extMask9 (innerX2 j))).Nodup := by decide
    have hmap : ((List.range' 9 9).map innerX2).map extMask9 =
        (List.range' 9 9).map (fun j ↦ extMask9 (innerX2 j)) :=
      List.map_map
    have hnodup2 : ((List.range' 9 9).map innerX2).Nodup :=
      List.Nodup.of_map extMask9 (hmap.symm ▸ hnodup)
    have hset : ((List.range' 9 9).map innerX2).toFinset = (Finset.Icc 9 17).image innerX2 := by
      ext S
      simp only [List.mem_toFinset, List.mem_map, List.mem_range', Finset.mem_image,
        Finset.mem_Icc]
      constructor
      · rintro ⟨j, ⟨i, hi, rfl⟩, rfl⟩
        exact ⟨9 + 1 * i, ⟨by omega, by omega⟩, rfl⟩
      · rintro ⟨j, ⟨hj1, hj2⟩, rfl⟩
        exact ⟨j, ⟨j - 9, by omega, by omega⟩, rfl⟩
    rw [← hset, List.toFinset_card_of_nodup hnodup2, List.length_map, List.length_range']
  have htargetCard :
      ((horizSymm2Shadings \ {innerX2 3, innerX2 4}) ∪ (Finset.Icc 9 17).image innerX2).card =
        71 := by
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_sdiff_of_subset h34sub,
      card_horizSymm2Shadings, h34card, h9card]
  have hcardGe : 71 ≤ extendedRow4Set.card :=
    extMask9_nodup_card_le (S := extendedRow4Set) (sub := extendedRow4Raw)
      (fun xs hxs ↦ List.mem_toFinset.mpr (List.mem_map.mpr ⟨xs, hxs, rfl⟩))
      (by decide) (by decide)
  have hcardTarget :
      ((horizSymm2Shadings \ {innerX2 3, innerX2 4}) ∪ (Finset.Icc 9 17).image innerX2).card ≤
        extendedRow4Set.card := by
    rw [htargetCard]; exact hcardGe
  have heq := Finset.eq_of_subset_of_card_le hsub hcardTarget
  exact ⟨heq, heq ▸ htargetCard⟩

private lemma toFinset_map_swap (xs : List (ℕ × ℕ)) :
    (xs.map Prod.swap).toFinset = transposeShading xs.toFinset := by
  ext ⟨x, y⟩
  simp only [List.mem_toFinset, List.mem_map, Prod.exists, Prod.swap_prod_mk, Prod.mk.injEq,
    mem_transposeShading]
  exact ⟨fun ⟨a, b, h, ha, hb⟩ ↦ by subst ha hb; exact h, fun h ↦ ⟨y, x, h, rfl, rfl⟩⟩

/-- Exact algebraic characterization of `extendedRow5Set` (`71` elements) as the transpose of
`extendedRow4Set`. -/
theorem extendedRow5Set_eq :
    extendedRow5Set = extendedRow4Set.image transposeShading ∧ extendedRow5Set.card = 71 := by
  have hswap : (extendedRow5Raw.map (fun xs ↦ (xs.map Prod.swap).toFinset)).toFinset =
      extendedRow4Set := by
    let row5T : List (List (ℕ × ℕ)) := extendedRow5Raw.map (fun xs ↦ xs.map Prod.swap)
    have htake : (row5T.take 62).all (fun xs ↦
        isHorizSymm2Bool xs && extMask9List xs != extMask9 (innerX2 3) &&
          extMask9List xs != extMask9 (innerX2 4)) = true := by
      decide
    have hsplit : row5T = row5T.take 62 ++ row5T.drop 62 := (List.take_append_drop 62 row5T).symm
    have hsub1 : ((row5T.take 62).map List.toFinset).toFinset ⊆
        horizSymm2Shadings \ {innerX2 3, innerX2 4} := by
      intro S hS
      rw [List.mem_toFinset, List.mem_map] at hS
      rcases hS with ⟨xs, hxs, rfl⟩
      have hchk := List.all_eq_true.mp htake xs hxs
      simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at hchk
      refine Finset.mem_sdiff.mpr ⟨mem_horizSymm2Shadings.mpr (isHorizSymm2_of_bool hchk.1.1), ?_⟩
      simp only [Finset.mem_insert, Finset.mem_singleton]
      rintro (heq | heq)
      · exact hchk.1.2 (by rw [← extMask9_toFinset, heq])
      · exact hchk.2 (by rw [← extMask9_toFinset, heq])
    have htail5 : ((row5T.drop 62).map List.toFinset).toFinset =
        (Finset.Icc 9 17).image innerX2 := by
      have hdrop5 : row5T.drop 62 =
          [[(0, 0), (1, 0), (2, 0), (1, 1), (1, 2)], [(1, 0), (1, 1), (0, 2), (1, 2), (2, 2)],
           [(0, 0), (2, 0), (0, 1), (1, 1), (2, 1)], [(0, 1), (1, 1), (2, 1), (0, 2), (2, 2)],
           [(0, 1), (1, 1), (0, 2), (1, 2)], [(0, 0), (1, 0), (1, 1), (0, 2), (1, 2), (2, 2)],
           [(0, 0), (1, 0), (2, 0), (1, 1), (1, 2), (2, 2)],
           [(0, 0), (0, 1), (1, 1), (2, 1), (0, 2), (2, 2)],
           [(0, 0), (2, 0), (0, 1), (1, 1), (2, 1), (2, 2)]] := by decide
      rw [hdrop5]
      ext S
      simp only [List.map_cons, List.map_nil, List.toFinset_cons, List.toFinset_nil,
        Finset.mem_insert, Finset.notMem_empty, or_false, Finset.mem_image, Finset.mem_Icc]
      constructor
      · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
        · exact ⟨9, by omega, by decide⟩
        · exact ⟨10, by omega, by decide⟩
        · exact ⟨11, by omega, by decide⟩
        · exact ⟨12, by omega, by decide⟩
        · exact ⟨13, by omega, by decide⟩
        · exact ⟨14, by omega, by decide⟩
        · exact ⟨15, by omega, by decide⟩
        · exact ⟨16, by omega, by decide⟩
        · exact ⟨17, by omega, by decide⟩
      · rintro ⟨j, ⟨hj9, hj17⟩, rfl⟩
        match j with
        | 9 => exact Or.inl (by decide)
        | 10 => exact Or.inr (Or.inl (by decide))
        | 11 => exact Or.inr (Or.inr (Or.inl (by decide)))
        | 12 => exact Or.inr (Or.inr (Or.inr (Or.inl (by decide))))
        | 13 => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by decide)))))
        | 14 => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by decide))))))
        | 15 => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by decide)))))))
        | 16 =>
          exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by decide))))))))
        | 17 =>
          exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by decide))))))))
        | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | _ + 18 => omega
    have hsub : (row5T.map List.toFinset).toFinset ⊆ extendedRow4Set := by
      rw [extendedRow4Set_eq.1, hsplit, List.map_append, List.toFinset_append, htail5]
      exact Finset.union_subset_union_left hsub1
    have hcardGe : 71 ≤ (row5T.map List.toFinset).toFinset.card :=
      extMask9_nodup_card_le (S := (row5T.map List.toFinset).toFinset) (sub := row5T)
        (fun xs hxs ↦ List.mem_toFinset.mpr (List.mem_map.mpr ⟨xs, hxs, rfl⟩))
        (by decide) (by decide)
    have hcardTarget : extendedRow4Set.card ≤ (row5T.map List.toFinset).toFinset.card := by
      rw [extendedRow4Set_eq.2]; exact hcardGe
    have hfinal := Finset.eq_of_subset_of_card_le hsub hcardTarget
    simpa [row5T, List.map_map, Function.comp_def] using hfinal
  have himg : extendedRow5Set.image transposeShading = extendedRow4Set := by
    rw [← hswap, extendedRow5Set]
    ext S
    simp only [Finset.mem_image, List.mem_toFinset, List.mem_map]
    constructor
    · rintro ⟨T, ⟨xs, hxs, rfl⟩, rfl⟩
      exact ⟨xs, hxs, toFinset_map_swap xs⟩
    · rintro ⟨xs, hxs, rfl⟩
      exact ⟨xs.toFinset, ⟨xs, hxs, rfl⟩, (toFinset_map_swap xs).symm⟩
  have heq : extendedRow5Set = extendedRow4Set.image transposeShading := by
    rw [← himg, Finset.image_image]
    simp [Function.comp_def]
  refine ⟨heq, ?_⟩
  rw [heq, Finset.card_image_of_injective _ transposeShading_injective, extendedRow4Set_eq.2]

/-- The deduplicated `Finset` of `extendedListedShadings` equals `extendedShadings`, and
`extendedShadings` contains exactly `558` distinct `3 × 3` shadings. -/
theorem extendedShadings_card :
    extendedListedShadings.toFinset = extendedShadings ∧ extendedShadings.card = 558 := by
  have hto : extendedListedShadings.toFinset = extendedShadings := by
    ext R
    simp only [extendedListedShadings, extendedShadings, extendedRow1Class, extendedRow2Class,
      extendedRow3Class, extendedRow4Class, extendedRow5Class, extendedRow1Set, extendedRow2Set,
      extendedRow3Set, extendedRow4Set, extendedRow5Set, List.toFinset_append, List.mem_toFinset,
      List.mem_map, Finset.mem_union, Finset.mem_image]
    constructor
    · rintro (((((((⟨xs, hxs, rfl⟩ | ⟨xs, hxs, rfl⟩) | ⟨xs, hxs, rfl⟩) |
        ⟨xs, hxs, rfl⟩) | ⟨xs, hxs, rfl⟩) | ⟨xs, hxs, rfl⟩) |
        ⟨xs, hxs, rfl⟩) | ⟨xs, hxs, rfl⟩)
      · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl ⟨xs.toFinset, ⟨xs, hxs, rfl⟩, rfl⟩))))
      · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨xs.toFinset, ⟨xs, hxs, rfl⟩, rfl⟩))))
      · exact Or.inl (Or.inl (Or.inl (Or.inr (Or.inl ⟨xs.toFinset, ⟨xs, hxs, rfl⟩, rfl⟩))))
      · exact Or.inl (Or.inl (Or.inl (Or.inr (Or.inr ⟨xs.toFinset, ⟨xs, hxs, rfl⟩, rfl⟩))))
      · exact Or.inl (Or.inl (Or.inr (Or.inl ⟨xs.toFinset, ⟨xs, hxs, rfl⟩, rfl⟩)))
      · exact Or.inl (Or.inl (Or.inr (Or.inr ⟨xs.toFinset, ⟨xs, hxs, rfl⟩, rfl⟩)))
      · exact Or.inl (Or.inr ⟨xs.toFinset, ⟨xs, hxs, rfl⟩, rfl⟩)
      · exact Or.inr ⟨xs.toFinset, ⟨xs, hxs, rfl⟩, rfl⟩
    · rintro (((((((⟨S, ⟨xs, hxs, rfl⟩, rfl⟩ | ⟨S, ⟨xs, hxs, rfl⟩, rfl⟩) |
        (⟨S, ⟨xs, hxs, rfl⟩, rfl⟩ | ⟨S, ⟨xs, hxs, rfl⟩, rfl⟩)) |
        (⟨S, ⟨xs, hxs, rfl⟩, rfl⟩ | ⟨S, ⟨xs, hxs, rfl⟩, rfl⟩)) |
        ⟨S, ⟨xs, hxs, rfl⟩, rfl⟩) | ⟨S, ⟨xs, hxs, rfl⟩, rfl⟩)))
      · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl ⟨xs, hxs, rfl⟩))))))
      · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨xs, hxs, rfl⟩))))))
      · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨xs, hxs, rfl⟩)))))
      · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨xs, hxs, rfl⟩))))
      · exact Or.inl (Or.inl (Or.inl (Or.inr ⟨xs, hxs, rfl⟩)))
      · exact Or.inl (Or.inl (Or.inr ⟨xs, hxs, rfl⟩))
      · exact Or.inl (Or.inr ⟨xs, hxs, rfl⟩)
      · exact Or.inr ⟨xs, hxs, rfl⟩
  refine ⟨hto, ?_⟩
  have h1 : extendedRow1Class.card = 192 := by
    rw [extendedRow1Class, Finset.card_union_of_disjoint
        (disjoint_liftShading_of_border_ne baseX1_border baseY1_border (by decide) _ _),
      Finset.card_image_of_injective _ (liftShading_injective_of_border baseX1_border),
      Finset.card_image_of_injective _ (liftShading_injective_of_border baseY1_border),
      extendedRow1Set_eq.2]
  have h2 : extendedRow2Class.card = 112 := by
    rw [extendedRow2Class, Finset.card_union_of_disjoint
        (disjoint_liftShading_of_border_ne baseX2_border baseY3_border (by decide) _ _),
      Finset.card_image_of_injective _ (liftShading_injective_of_border baseX2_border),
      Finset.card_image_of_injective _ (liftShading_injective_of_border baseY3_border),
      extendedRow2Set_eq.2]
  have h3 : extendedRow3Class.card = 112 := by
    rw [extendedRow3Class, Finset.card_union_of_disjoint
        (disjoint_liftShading_of_border_ne baseY2_border baseX3_border (by decide) _ _),
      Finset.card_image_of_injective _ (liftShading_injective_of_border baseY2_border),
      Finset.card_image_of_injective _ (liftShading_injective_of_border baseX3_border),
      extendedRow3Set_eq.2]
  have h4 : extendedRow4Class.card = 71 := by
    rw [extendedRow4Class,
      Finset.card_image_of_injective _ (liftShading_injective_of_border baseX2NoCorner_border),
      extendedRow4Set_eq.2]
  have h5 : extendedRow5Class.card = 71 := by
    rw [extendedRow5Class,
      Finset.card_image_of_injective _ (liftShading_injective_of_border baseY2NoCorner_border),
      extendedRow5Set_eq.2]
  have d12 : Disjoint extendedRow1Class extendedRow2Class :=
    Finset.disjoint_union_left.mpr
      ⟨Finset.disjoint_union_right.mpr
          ⟨disjoint_liftShading_of_border_ne baseX1_border baseX2_border (by decide) _ _,
           disjoint_liftShading_of_border_ne baseX1_border baseY3_border (by decide) _ _⟩,
       Finset.disjoint_union_right.mpr
          ⟨disjoint_liftShading_of_border_ne baseY1_border baseX2_border (by decide) _ _,
           disjoint_liftShading_of_border_ne baseY1_border baseY3_border (by decide) _ _⟩⟩
  have d12_3 : Disjoint (extendedRow1Class ∪ extendedRow2Class) extendedRow3Class := by
    refine Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr ⟨?_, ?_⟩,
        Finset.disjoint_union_left.mpr ⟨?_, ?_⟩⟩ <;>
      refine Finset.disjoint_union_right.mpr ⟨?_, ?_⟩
    · exact disjoint_liftShading_of_border_ne baseX1_border baseY2_border (by decide) _ _
    · exact disjoint_liftShading_of_border_ne baseX1_border baseX3_border (by decide) _ _
    · exact disjoint_liftShading_of_border_ne baseY1_border baseY2_border (by decide) _ _
    · exact disjoint_liftShading_of_border_ne baseY1_border baseX3_border (by decide) _ _
    · exact disjoint_liftShading_of_border_ne baseX2_border baseY2_border (by decide) _ _
    · exact disjoint_liftShading_of_border_ne baseX2_border baseX3_border (by decide) _ _
    · exact disjoint_liftShading_of_border_ne baseY3_border baseY2_border (by decide) _ _
    · exact disjoint_liftShading_of_border_ne baseY3_border baseX3_border (by decide) _ _
  have d123_4 :
      Disjoint (extendedRow1Class ∪ extendedRow2Class ∪ extendedRow3Class) extendedRow4Class := by
    refine Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr
        ⟨Finset.disjoint_union_left.mpr ⟨?_, ?_⟩, Finset.disjoint_union_left.mpr ⟨?_, ?_⟩⟩,
        Finset.disjoint_union_left.mpr ⟨?_, ?_⟩⟩
    · exact disjoint_liftShading_of_border_ne baseX1_border baseX2NoCorner_border (by decide) _ _
    · exact disjoint_liftShading_of_border_ne baseY1_border baseX2NoCorner_border (by decide) _ _
    · exact disjoint_liftShading_of_border_ne baseX2_border baseX2NoCorner_border (by decide) _ _
    · exact disjoint_liftShading_of_border_ne baseY3_border baseX2NoCorner_border (by decide) _ _
    · exact disjoint_liftShading_of_border_ne baseY2_border baseX2NoCorner_border (by decide) _ _
    · exact disjoint_liftShading_of_border_ne baseX3_border baseX2NoCorner_border (by decide) _ _
  have d1234_5 :
      Disjoint (extendedRow1Class ∪ extendedRow2Class ∪ extendedRow3Class ∪ extendedRow4Class)
        extendedRow5Class := by
    refine Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr
        ⟨Finset.disjoint_union_left.mpr
          ⟨Finset.disjoint_union_left.mpr ⟨?_, ?_⟩, Finset.disjoint_union_left.mpr ⟨?_, ?_⟩⟩,
         Finset.disjoint_union_left.mpr ⟨?_, ?_⟩⟩, ?_⟩
    · exact disjoint_liftShading_of_border_ne baseX1_border baseY2NoCorner_border (by decide) _ _
    · exact disjoint_liftShading_of_border_ne baseY1_border baseY2NoCorner_border (by decide) _ _
    · exact disjoint_liftShading_of_border_ne baseX2_border baseY2NoCorner_border (by decide) _ _
    · exact disjoint_liftShading_of_border_ne baseY3_border baseY2NoCorner_border (by decide) _ _
    · exact disjoint_liftShading_of_border_ne baseY2_border baseY2NoCorner_border (by decide) _ _
    · exact disjoint_liftShading_of_border_ne baseX3_border baseY2NoCorner_border (by decide) _ _
    · exact disjoint_liftShading_of_border_ne
        baseX2NoCorner_border baseY2NoCorner_border (by decide) _ _
  rw [extendedShadings, Finset.card_union_of_disjoint d1234_5,
    Finset.card_union_of_disjoint d123_4, Finset.card_union_of_disjoint d12_3,
    Finset.card_union_of_disjoint d12, h1, h2, h3, h4, h5]

/-! ### Joint equidistribution, non-antipodality, non-symmetry, and omissions -/

private lemma extendedRow4Set_le_two {S : Finset (ℕ × ℕ)} (hS : S ∈ extendedRow4Set) :
    ∀ b ∈ S, b.1 ≤ 2 ∧ b.2 ≤ 2 := by
  rw [extendedRow4Set_eq.1, Finset.mem_union] at hS
  rcases hS with h1 | h2
  · exact (isHorizSymm2_iff_fin S).mp (mem_horizSymm2Shadings.mp (Finset.sdiff_subset h1)) |>.1
  · rcases Finset.mem_image.mp h2 with ⟨j, _, rfl⟩
    exact innerX2_le_two j

private lemma isJointlyEquidistributed_extendedRow4Class {R : Finset (ℕ × ℕ)}
    (hR : R ∈ extendedRow4Class) : IsJointlyEquidistributed123And132 R := by
  rw [extendedRow4Class, Finset.mem_image] at hR
  rcases hR with ⟨S, hS, rfl⟩
  rw [extendedRow4Set_eq.1, Finset.mem_union] at hS
  rcases hS with h1 | h2
  · exact isJointlyEquidistributed_liftShading_of_horizSymm2 Finset.Subset.rfl (by decide)
      (mem_horizSymm2Shadings.mp (Finset.sdiff_subset h1))
  · rcases Finset.mem_image.mp h2 with ⟨j, hj, rfl⟩
    rw [Finset.mem_Icc] at hj
    exact isJointlyEquidistributed_shadingX2NoCorner (by omega) hj.2

/-- Every one of the 558 distinct extended shadings in Table 12 yields a
jointly equidistributed `(123, R)` and `(132, R)` pair. -/
theorem isJointlyEquidistributed_extendedShadings {R : Finset (ℕ × ℕ)}
    (hR : R ∈ extendedShadings) :
    IsJointlyEquidistributed123And132 R := by
  simp only [extendedShadings, Finset.mem_union] at hR
  rcases hR with (((h1 | h2) | h3) | h4) | h5
  · simp only [extendedRow1Class, Finset.mem_union, Finset.mem_image] at h1
    rcases h1 with ⟨S, hS, rfl⟩ | ⟨S, hS, rfl⟩
    · rw [extendedRow1Set_eq.1] at hS
      rcases Finset.mem_union.mp (Finset.sdiff_subset hS) with hh | hv
      · exact isJointlyEquidistributed_liftShading_baseX1_of_horizSymm2
          (mem_horizSymm2Shadings.mp hh)
      · exact isJointlyEquidistributed_liftShading_baseX1_of_vertSymm2
          (mem_vertSymm2Shadings.mp hv)
    · rw [extendedRow1Set_eq.1] at hS
      rcases Finset.mem_union.mp (Finset.sdiff_subset hS) with hh | hv
      · exact isJointlyEquidistributed_liftShading_baseY1_of_horizSymm2
          (mem_horizSymm2Shadings.mp hh)
      · exact isJointlyEquidistributed_liftShading_baseY1_of_vertSymm2
          (mem_vertSymm2Shadings.mp hv)
  · simp only [extendedRow2Class, Finset.mem_union, Finset.mem_image] at h2
    rcases h2 with ⟨S, hS, rfl⟩ | ⟨S, hS, rfl⟩
    · rw [extendedRow2Set_eq.1] at hS
      exact isJointlyEquidistributed_liftShading_of_horizSymm2 (by decide) Finset.Subset.rfl
        (mem_horizSymm2Shadings.mp (Finset.sdiff_subset hS))
    · rw [extendedRow2Set_eq.1] at hS
      exact isJointlyEquidistributed_liftShading_baseY3_of_horizSymm2
        (mem_horizSymm2Shadings.mp (Finset.sdiff_subset hS))
  · simp only [extendedRow3Class, Finset.mem_union, Finset.mem_image] at h3
    rcases h3 with ⟨S, hS, rfl⟩ | ⟨S, hS, rfl⟩
    · rw [extendedRow3Set_eq.1] at hS
      exact isJointlyEquidistributed_liftShading_baseY2_of_vertSymm2 (by decide) Finset.Subset.rfl
        (mem_vertSymm2Shadings.mp (Finset.sdiff_subset hS))
    · rw [extendedRow3Set_eq.1] at hS
      exact isJointlyEquidistributed_liftShading_baseX3_of_vertSymm2
        (mem_vertSymm2Shadings.mp (Finset.sdiff_subset hS))
  · exact isJointlyEquidistributed_extendedRow4Class h4
  · rw [extendedRow5Class, Finset.mem_image] at h5
    rcases h5 with ⟨S, hS, rfl⟩
    rw [extendedRow5Set_eq.1, Finset.mem_image] at hS
    rcases hS with ⟨S₀, hS₀, rfl⟩
    have htr : liftShading baseY2NoCorner (transposeShading S₀) =
        transposeShading (liftShading baseX2NoCorner S₀) := by
      rw [transposeShading_liftShading, transposeShading_baseX2NoCorner]
    rw [htr, isJointlyEquidistributed123And132_transposeShading_iff]
    exact isJointlyEquidistributed_extendedRow4Class
      (Finset.mem_image.mpr ⟨S₀, hS₀, rfl⟩)

/-- Every one of the 562 listed entries in `extendedListedShadings` yields a jointly
equidistributed `(123, R)` and `(132, R)` pair. -/
theorem isJointlyEquidistributed_extendedListedShadings {R : Finset (ℕ × ℕ)}
    (hR : R ∈ extendedListedShadings) :
    IsJointlyEquidistributed123And132 R :=
  isJointlyEquidistributed_extendedShadings (extendedShadings_card.1 ▸ List.mem_toFinset.mpr hR)

private def isMinusAntipodalInnerBool (xs : List (ℕ × ℕ)) : Bool :=
  [0, 1, 2].all (fun i ↦ [0, 1, 2].all (fun j ↦
    if i = j then true else decide ((i, j) ∈ xs) != decide ((j, i) ∈ xs)))

private lemma isMinusAntipodal2_bool_of_pat123 {B : Finset (ℕ × ℕ)}
    (hB : ∀ b ∈ B, b.1 = 0 ∨ b.2 = 0) {xs : List (ℕ × ℕ)}
    (h : (pat123 (liftShading B xs.toFinset)).IsMinusAntipodalShading) :
    isMinusAntipodalInnerBool xs = true := by
  simp only [isMinusAntipodalInnerBool, List.all_eq_true]
  intro i hi j hj
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hi hj
  by_cases hij : i = j
  · simp [hij]
  · simp only [hij, ↓reduceIte, bne_iff_ne, ne_eq, decide_eq_decide]
    let x : Fin 4 := ⟨i + 1, by omega⟩
    let y : Fin 4 := ⟨j + 1, by omega⟩
    have hma : (x, y) ∈ (pat123 (liftShading B xs.toFinset)).shaded ↔
        (y, x) ∉ (pat123 (liftShading B xs.toFinset)).shaded :=
      (isMinusAntipodalShading_def _).mp h x y
        (fun hfin ↦ hij (by simpa [x, y, Fin.ext_iff] using hfin))
    have hma' : (i + 1, j + 1) ∈ liftShading B xs.toFinset ↔
        (j + 1, i + 1) ∉ liftShading B xs.toFinset := by
      simpa only [mem_shaded_pat123, x, y] using hma
    simp only [mem_liftShading] at hma'
    have hnb1 : (i + 1, j + 1) ∉ B := fun hm ↦ by have := hB (i + 1, j + 1) hm; omega
    have hnb2 : (j + 1, i + 1) ∉ B := fun hm ↦ by have := hB (j + 1, i + 1) hm; omega
    simp only [hnb1, hnb2, List.mem_toFinset, Nat.add_one_sub_one, Nat.le_add_left,
      true_and, false_or] at hma'
    intro heq
    tauto

private lemma not_isMinusAntipodal_of_raw_all {raw : List (List (ℕ × ℕ))}
    (hall : raw.all (fun xs ↦ !isMinusAntipodalInnerBool xs) = true)
    {B : Finset (ℕ × ℕ)} (hB : ∀ b ∈ B, b.1 = 0 ∨ b.2 = 0)
    {R : Finset (ℕ × ℕ)} (hR : R ∈ (raw.map List.toFinset).toFinset.image (liftShading B)) :
    ¬ (pat123 R).IsMinusAntipodalShading := by
  intro hma
  rcases Finset.mem_image.mp hR with ⟨S, hS, rfl⟩
  rw [List.mem_toFinset, List.mem_map] at hS
  rcases hS with ⟨xs, hxs, rfl⟩
  have hchk := List.all_eq_true.mp hall xs hxs
  have htrue := isMinusAntipodal2_bool_of_pat123 hB hma
  simp [htrue] at hchk

private lemma not_isMinusAntipodal_of_no_zero_three {B S : Finset (ℕ × ℕ)}
    (h03 : (0, 3) ∉ B) (h30 : (3, 0) ∉ B) :
    ¬ (pat123 (liftShading B S)).IsMinusAntipodalShading := by
  intro hma
  have h : ((0 : Fin 4), (3 : Fin 4)) ∈ (pat123 (liftShading B S)).shaded ↔
      ((3 : Fin 4), (0 : Fin 4)) ∉ (pat123 (liftShading B S)).shaded :=
    (isMinusAntipodalShading_def _).mp hma (0 : Fin 4) (3 : Fin 4) (by decide : (0 : Fin 4) ≠ 3)
  have h1 : ((0 : Fin 4), (3 : Fin 4)) ∈ (pat123 (liftShading B S)).shaded ↔
      (0, 3) ∈ liftShading B S := mem_shaded_pat123
  have h2 : ((3 : Fin 4), (0 : Fin 4)) ∈ (pat123 (liftShading B S)).shaded ↔
      (3, 0) ∈ liftShading B S := mem_shaded_pat123
  have h' : (0, 3) ∈ liftShading B S ↔ (3, 0) ∉ liftShading B S :=
    h1.symm.trans (h.trans (not_congr h2))
  simp only [mem_liftShading] at h'
  have hL : ¬ ((0, 3) ∈ B ∨ 1 ≤ 0 ∧ 1 ≤ 3 ∧ (0 - 1, 3 - 1) ∈ S) := by simp [h03]
  have hR : ¬ ((3, 0) ∈ B ∨ 1 ≤ 3 ∧ 1 ≤ 0 ∧ (3 - 1, 0 - 1) ∈ S) := by simp [h30]
  tauto

private lemma isMinusAntipodal_pat132_iff_pat123 (R : Finset (ℕ × ℕ)) :
    (pat132 R).IsMinusAntipodalShading ↔ (pat123 R).IsMinusAntipodalShading := by
  simp only [isMinusAntipodalShading_def]
  constructor
  · intro h x y hxy
    have h1 : (x, y) ∈ (pat123 R).shaded ↔ (x, y) ∈ (pat132 R).shaded :=
      (mem_shaded_pat123 (b := (x, y))).trans (mem_shaded_pat132 (b := (x, y))).symm
    have h2 : (y, x) ∈ (pat123 R).shaded ↔ (y, x) ∈ (pat132 R).shaded :=
      (mem_shaded_pat123 (b := (y, x))).trans (mem_shaded_pat132 (b := (y, x))).symm
    exact h1.trans ((h x y hxy).trans (not_congr h2.symm))
  · intro h x y hxy
    have h1 : (x, y) ∈ (pat132 R).shaded ↔ (x, y) ∈ (pat123 R).shaded :=
      (mem_shaded_pat132 (b := (x, y))).trans (mem_shaded_pat123 (b := (x, y))).symm
    have h2 : (y, x) ∈ (pat132 R).shaded ↔ (y, x) ∈ (pat123 R).shaded :=
      (mem_shaded_pat132 (b := (y, x))).trans (mem_shaded_pat123 (b := (y, x))).symm
    exact h1.trans ((h x y hxy).trans (not_congr h2.symm))

/-- None of the 558 extended shadings in Table 12 is minus antipodal for
`123` or `132`. -/
theorem not_isMinusAntipodal_extendedShadings {R : Finset (ℕ × ℕ)}
    (hR : R ∈ extendedShadings) :
    ¬ (pat123 R).IsMinusAntipodalShading ∧ ¬ (pat132 R).IsMinusAntipodalShading := by
  suffices h : ¬ (pat123 R).IsMinusAntipodalShading from
    ⟨h, fun h132 ↦ h ((isMinusAntipodal_pat132_iff_pat123 R).mp h132)⟩
  have hr1 : extendedRow1Raw.all (fun xs ↦ !isMinusAntipodalInnerBool xs) = true := by decide
  have hr2 : extendedRow2Raw.all (fun xs ↦ !isMinusAntipodalInnerBool xs) = true := by decide
  have hr3 : extendedRow3Raw.all (fun xs ↦ !isMinusAntipodalInnerBool xs) = true := by decide
  simp only [extendedShadings, Finset.mem_union] at hR
  rcases hR with (((h1 | h2) | h3) | h4) | h5
  · rcases Finset.mem_union.mp h1 with h | h
    · exact not_isMinusAntipodal_of_raw_all hr1 baseX1_border h
    · exact not_isMinusAntipodal_of_raw_all hr1 baseY1_border h
  · rcases Finset.mem_union.mp h2 with h | h
    · exact not_isMinusAntipodal_of_raw_all hr2 baseX2_border h
    · exact not_isMinusAntipodal_of_raw_all hr2 baseY3_border h
  · rcases Finset.mem_union.mp h3 with h | h
    · exact not_isMinusAntipodal_of_raw_all hr3 baseY2_border h
    · exact not_isMinusAntipodal_of_raw_all hr3 baseX3_border h
  · rcases Finset.mem_image.mp h4 with ⟨S, _, rfl⟩
    exact not_isMinusAntipodal_of_no_zero_three (by decide) (by decide)
  · rcases Finset.mem_image.mp h5 with ⟨S, _, rfl⟩
    exact not_isMinusAntipodal_of_no_zero_three (by decide) (by decide)

private lemma transposeShading_ne_self_lift {B S : Finset (ℕ × ℕ)}
    (hB : ∀ b ∈ B, b.1 = 0 ∨ b.2 = 0) (hne : transposeShading B ≠ B) :
    transposeShading (liftShading B S) ≠ liftShading B S := by
  intro heq
  apply hne
  have hb := congrArg borderOf heq
  rwa [borderOf_transposeShading, borderOf_liftShading hB] at hb

/-- None of the 558 extended shadings in Table 12 equals its own inverse
transpose (`transposeShading R ≠ R`). -/
theorem transposeShading_ne_self_extendedShadings {R : Finset (ℕ × ℕ)}
    (hR : R ∈ extendedShadings) :
    transposeShading R ≠ R := by
  simp only [extendedShadings, Finset.mem_union] at hR
  rcases hR with (((h1 | h2) | h3) | h4) | h5
  · rcases Finset.mem_union.mp h1 with h | h <;> rcases Finset.mem_image.mp h with ⟨S, _, rfl⟩
    · exact transposeShading_ne_self_lift baseX1_border (by rw [transposeShading_baseX1]; decide)
    · exact transposeShading_ne_self_lift baseY1_border (by rw [transposeShading_baseY1]; decide)
  · rcases Finset.mem_union.mp h2 with h | h <;> rcases Finset.mem_image.mp h with ⟨S, _, rfl⟩
    · exact transposeShading_ne_self_lift baseX2_border (by rw [transposeShading_baseX2]; decide)
    · exact transposeShading_ne_self_lift baseY3_border (by rw [transposeShading_baseY3]; decide)
  · rcases Finset.mem_union.mp h3 with h | h <;> rcases Finset.mem_image.mp h with ⟨S, _, rfl⟩
    · exact transposeShading_ne_self_lift baseY2_border (by rw [transposeShading_baseY2]; decide)
    · exact transposeShading_ne_self_lift baseX3_border (by rw [transposeShading_baseX3]; decide)
  · rcases Finset.mem_image.mp h4 with ⟨S, _, rfl⟩
    exact transposeShading_ne_self_lift baseX2NoCorner_border
      (by rw [transposeShading_baseX2NoCorner]; decide)
  · rcases Finset.mem_image.mp h5 with ⟨S, _, rfl⟩
    exact transposeShading_ne_self_lift baseY2NoCorner_border
      (by rw [transposeShading_baseY2NoCorner]; decide)

/-- The 112 proved minus antipodal shadings and 558 extended shadings are disjoint. -/
theorem disjoint_provedMinusAntipodal_extendedShadings :
    Disjoint provedMinusAntipodalShadings extendedShadings := by
  rw [Finset.disjoint_left]
  intro R h1 h2
  exact (not_isMinusAntipodal_extendedShadings h2).1
    (isMinusAntipodal_provedMinusAntipodalShadings h1).1

private lemma innerX2_three_four_notMem_row4Set {j : ℕ} (hj : j = 3 ∨ j = 4) :
    innerX2 j ∉ extendedRow4Set := by
  intro hm
  rw [extendedRow4Set_eq.1, Finset.mem_union, Finset.mem_sdiff, Finset.mem_insert,
    Finset.mem_singleton] at hm
  rcases hm with ⟨_, hnot⟩ | himg
  · rcases hj with rfl | rfl
    · exact hnot (Or.inl rfl)
    · exact hnot (Or.inr rfl)
  · rcases Finset.mem_image.mp himg with ⟨k, hk, heq⟩
    rw [Finset.mem_Icc] at hk
    have hmask := congrArg extMask9 heq
    rcases hj with rfl | rfl <;> revert hmask <;>
      match k with
      | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 16 | 17 => decide
      | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | _ + 18 => omega

private lemma notMem_extendedShadings_of_noCorner_X {S : Finset (ℕ × ℕ)}
    (hS : S ∉ extendedRow4Set) : liftShading baseX2NoCorner S ∉ extendedShadings := by
  intro hm
  simp only [extendedShadings, Finset.mem_union] at hm
  rcases hm with (((h1 | h2) | h3) | h4) | h5
  · rcases Finset.mem_union.mp h1 with h | h
    · exact notMem_liftShading_of_border_ne baseX1_border
        (by rw [borderOf_liftShading baseX2NoCorner_border]; decide) _ h
    · exact notMem_liftShading_of_border_ne baseY1_border
        (by rw [borderOf_liftShading baseX2NoCorner_border]; decide) _ h
  · rcases Finset.mem_union.mp h2 with h | h
    · exact notMem_liftShading_of_border_ne baseX2_border
        (by rw [borderOf_liftShading baseX2NoCorner_border]; decide) _ h
    · exact notMem_liftShading_of_border_ne baseY3_border
        (by rw [borderOf_liftShading baseX2NoCorner_border]; decide) _ h
  · rcases Finset.mem_union.mp h3 with h | h
    · exact notMem_liftShading_of_border_ne baseY2_border
        (by rw [borderOf_liftShading baseX2NoCorner_border]; decide) _ h
    · exact notMem_liftShading_of_border_ne baseX3_border
        (by rw [borderOf_liftShading baseX2NoCorner_border]; decide) _ h
  · rw [extendedRow4Class,
      (liftShading_injective_of_border baseX2NoCorner_border).mem_finset_image] at h4
    exact hS h4
  · exact notMem_liftShading_of_border_ne baseY2NoCorner_border
      (by rw [borderOf_liftShading baseX2NoCorner_border]; decide) _ h5

private lemma notMem_extendedShadings_of_noCorner_Y {S : Finset (ℕ × ℕ)}
    (hS : S ∉ extendedRow4Set) :
    liftShading baseY2NoCorner (transposeShading S) ∉ extendedShadings := by
  intro hm
  simp only [extendedShadings, Finset.mem_union] at hm
  rcases hm with (((h1 | h2) | h3) | h4) | h5
  · rcases Finset.mem_union.mp h1 with h | h
    · exact notMem_liftShading_of_border_ne baseX1_border
        (by rw [borderOf_liftShading baseY2NoCorner_border]; decide) _ h
    · exact notMem_liftShading_of_border_ne baseY1_border
        (by rw [borderOf_liftShading baseY2NoCorner_border]; decide) _ h
  · rcases Finset.mem_union.mp h2 with h | h
    · exact notMem_liftShading_of_border_ne baseX2_border
        (by rw [borderOf_liftShading baseY2NoCorner_border]; decide) _ h
    · exact notMem_liftShading_of_border_ne baseY3_border
        (by rw [borderOf_liftShading baseY2NoCorner_border]; decide) _ h
  · rcases Finset.mem_union.mp h3 with h | h
    · exact notMem_liftShading_of_border_ne baseY2_border
        (by rw [borderOf_liftShading baseY2NoCorner_border]; decide) _ h
    · exact notMem_liftShading_of_border_ne baseX3_border
        (by rw [borderOf_liftShading baseY2NoCorner_border]; decide) _ h
  · exact notMem_liftShading_of_border_ne baseX2NoCorner_border
      (by rw [borderOf_liftShading baseY2NoCorner_border]; decide) _ h4
  · rw [extendedRow5Class,
      (liftShading_injective_of_border baseY2NoCorner_border).mem_finset_image,
      extendedRow5Set_eq.1, transposeShading_injective.mem_finset_image] at h5
    exact hS h5

/-- The four omitted corner-free shadings (`shadingX2NoCorner 3, 4` and
`shadingY2NoCorner 3, 4`) are jointly equidistributed, non-minus-antipodal, non-symmetric, and
absent from `extendedShadings`. -/
theorem omittedCornerFreeShadings_properties {R : Finset (ℕ × ℕ)}
    (hR : R ∈ ({shadingX2NoCorner 3, shadingX2NoCorner 4,
      shadingY2NoCorner 3, shadingY2NoCorner 4} : Finset (Finset (ℕ × ℕ)))) :
    IsJointlyEquidistributed123And132 R ∧ ¬ (pat123 R).IsMinusAntipodalShading ∧
      ¬ (pat132 R).IsMinusAntipodalShading ∧ transposeShading R ≠ R ∧ R ∉ extendedShadings := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at hR
  rcases hR with rfl | rfl | rfl | rfl
  · refine ⟨isJointlyEquidistributed_shadingX2NoCorner (by omega) (by omega),
      not_isMinusAntipodal_of_no_zero_three (by decide) (by decide), ?_,
      transposeShading_ne_self_lift baseX2NoCorner_border
        (by rw [transposeShading_baseX2NoCorner]; decide),
      notMem_extendedShadings_of_noCorner_X (innerX2_three_four_notMem_row4Set (Or.inl rfl))⟩
    rw [isMinusAntipodal_pat132_iff_pat123]
    exact not_isMinusAntipodal_of_no_zero_three (by decide) (by decide)
  · refine ⟨isJointlyEquidistributed_shadingX2NoCorner (by omega) (by omega),
      not_isMinusAntipodal_of_no_zero_three (by decide) (by decide), ?_,
      transposeShading_ne_self_lift baseX2NoCorner_border
        (by rw [transposeShading_baseX2NoCorner]; decide),
      notMem_extendedShadings_of_noCorner_X (innerX2_three_four_notMem_row4Set (Or.inr rfl))⟩
    rw [isMinusAntipodal_pat132_iff_pat123]
    exact not_isMinusAntipodal_of_no_zero_three (by decide) (by decide)
  · refine ⟨isJointlyEquidistributed_shadingY2NoCorner (by omega) (by omega),
      not_isMinusAntipodal_of_no_zero_three (by decide) (by decide), ?_,
      transposeShading_ne_self_lift baseY2NoCorner_border
        (by rw [transposeShading_baseY2NoCorner]; decide),
      notMem_extendedShadings_of_noCorner_Y (innerX2_three_four_notMem_row4Set (Or.inl rfl))⟩
    rw [isMinusAntipodal_pat132_iff_pat123]
    exact not_isMinusAntipodal_of_no_zero_three (by decide) (by decide)
  · refine ⟨isJointlyEquidistributed_shadingY2NoCorner (by omega) (by omega),
      not_isMinusAntipodal_of_no_zero_three (by decide) (by decide), ?_,
      transposeShading_ne_self_lift baseY2NoCorner_border
        (by rw [transposeShading_baseY2NoCorner]; decide),
      notMem_extendedShadings_of_noCorner_Y (innerX2_three_four_notMem_row4Set (Or.inr rfl))⟩
    rw [isMinusAntipodal_pat132_iff_pat123]
    exact not_isMinusAntipodal_of_no_zero_three (by decide) (by decide)

end Papers.arxiv_2506_23148
