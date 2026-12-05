module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: V. Arvind, Srijan Chakraborty, Samir Datta,
   "Derandomizing Isolation In Catalytic Logspace", arXiv:2512.09374,
   https://arxiv.org/abs/2512.09374. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_09374.SearchApplicationsArb
public import Papers.arxiv_2512_09374.SearchApplicationsPlanar

/-!
# Catalytic Logspace Combinatorial Search Applications (`cor:srchalgos`)

Re-exports all three parts of Corollary `cor:srchalgos` from
`search.tex` in both `CLPSearch` and `CLSearch`:

1. **Part 1 (`minWeightPlanarMatching_{CLPSearch,CLSearch}`)**: minimum-weight perfect matching in
   polynomially weighted genus-zero planar graphs.
2. **Part 2 (`minWeightPlanarRedBlueMatching_{CLPSearch,CLSearch}`)**: minimum-weight red-blue
   exact matching (with target red-edge count `kRed`) in polynomially weighted genus-zero planar
   graphs.
3. **Part 3 (`minWeightArborescence_{CLPSearch,CLSearch}`,
   `minWeightOutArborescence_{CLPSearch,CLSearch}`)**: minimum-weight spanning in-arborescence and
   out-arborescence in polynomially weighted directed graphs.
-/

public section

namespace Papers.arxiv_2512_09374

end Papers.arxiv_2512_09374
