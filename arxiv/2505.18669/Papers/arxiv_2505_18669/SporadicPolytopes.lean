module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christoffer Tarmet, "The Optimal Ratio of a
   Generalized Chaos Game in Regular Polytopes", arXiv:2505.18669,
   https://arxiv.org/abs/2505.18669. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_18669.SporadicPolytopes.Helpers
public import Papers.arxiv_2505_18669.SporadicPolytopes.Icosahedron
public import Papers.arxiv_2505_18669.SporadicPolytopes.Dodecahedron
public import Papers.arxiv_2505_18669.SporadicPolytopes.TwentyFourCell

/-!
# Sporadic Regular Polytopes and Section 6 Applications

Umbrella module re-exporting the shared Euclidean, polarity, and flag-symmetry helpers together with
the sporadic regular polytope formalizations for `arXiv:2505.18669` (`SporadicPolytopes.Helpers`,
`SporadicPolytopes.Icosahedron`, `SporadicPolytopes.Dodecahedron`,
`SporadicPolytopes.TwentyFourCell`).

## Main declarations

- **Regular icosahedron & Thomas (2005)**: `Papers.arxiv_2505_18669.icosahedron`,
  `isRegularPolytope_icosahedron`, `edgeLength_icosahedron`, `deltaParallel_icosahedron`,
  `optimalRatioFormula_icosahedron`, `isOptimalRatio_icosahedron`,
  `isOptimalRatio_icosahedron_iff`, `half_lt_optimalRatio_icosahedron`,
  `not_noInteriorOverlap_icosahedron_half`.
- **Regular dodecahedron & Sun et al. (2020)**: `Papers.arxiv_2505_18669.dodecahedron`,
  `isRegularPolytope_dodecahedron`, `edgeLength_dodecahedron`, `deltaParallel_dodecahedron`,
  `deltaParallel_dodecahedron_eq_mul_edgeLength`, `optimalRatioFormula_dodecahedron`,
  `isOptimalRatio_dodecahedron`, `sun_literal_lt_optimalRatio_dodecahedron`,
  `not_noInteriorOverlap_dodecahedron_sun_literal`, `sun_intended_eq_one_sub_sun_literal`,
  `optimalRatio_dodecahedron_lt_sun_intended`, `disjoint_gcgStep_dodecahedron_sun_intended`,
  `noInteriorOverlap_dodecahedron_sun_intended`, `not_regionsTouch_dodecahedron_sun_intended`.
- **Regular 24-cell**: `Papers.arxiv_2505_18669.twentyFourCell`,
  `isRegularPolytope_twentyFourCell`, `edgeLength_twentyFourCell`, `deltaParallel_twentyFourCell`,
  `optimalRatioFormula_twentyFourCell`, `isOptimalRatio_twentyFourCell`,
  `isOptimalRatio_twentyFourCell_iff`, `satisfiesOSC_twentyFourCell`.

## Source correspondence

Corresponds to `main.tex`, Sections 4.1, 5 (Tables 2–3), and 6. See `README.md#formalization-notes`
for the Section 6 Sun et al. (2020) ratio note.
-/

@[expose] public section
