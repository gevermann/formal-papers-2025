module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Samuel Allen Alexander, "Self-graphing
   equations", arXiv:2504.00006 (v1), https://arxiv.org/abs/2504.00006v1. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_00006.Arithmetization
public import Papers.arxiv_2504_00006.ConcreteContext
public import Papers.arxiv_2504_00006.ConcreteSyntax
public import Papers.arxiv_2504_00006.Defs
public import Papers.arxiv_2504_00006.MainTheorem

/-!
# Self-Graphing Equations (`arXiv:2504.00006v1`)

Root umbrella module exporting the Lean 4 formalization of Samuel Allen Alexander,
*Self-graphing equations* (`arXiv:2504.00006v1`, ACMS Conference Proceedings 2024).

## Modules

- `Papers.arxiv_2504_00006.Defs`: notions of equations, glyphed notions of equations,
  horizontal translation, string glyph extension, self-graphing equations, Gödel numberings,
  and self-constraint.
- `Papers.arxiv_2504_00006.MainTheorem`: Kleene's Recursion Theorem for the canonical
  enumeration `partrecEnum`, the $S_{mn}$ constant-index subclaim, and the main theorem proving
  that every self-constrained glyphed notion of equations admits a self-graphing equation.
- `Papers.arxiv_2504_00006.ConcreteSyntax`: concrete 47-symbol mathematical alphabet,
  `100 × 100` pixel glyphs, unambiguous expression/equation syntax and parser, real-valued
  semantics with infinite products `∏' k : ℕ`, and logical combinator gadgets.
- `Papers.arxiv_2504_00006.Arithmetization`: first-order arithmetic over `ℕ` and Gödel's
  `β`-function arithmetization of primitive recursive functions and predicates.
- `Papers.arxiv_2504_00006.ConcreteContext`: constructive proof that the concrete 47-symbol
  pixel-glyphed notion of equations is self-constrained and admits a self-graphing equation.

## Source correspondence

- `Alexander_ACMS2024.tex` (`arXiv:2504.00006v1`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2504_00006

end Papers.arxiv_2504_00006

end
