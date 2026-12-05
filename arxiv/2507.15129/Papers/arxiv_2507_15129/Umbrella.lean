module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Igor Rivin, "Counting Matrices in SL3(Z)
   with Fixed Completely Split Character Polynomial: Preliminary Upper Bounds",
   arXiv:2507.15129, https://arxiv.org/abs/2507.15129. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2507_15129.Defs
public import Papers.arxiv_2507_15129.Triangularization
public import Papers.arxiv_2507_15129.LogLowerBound
public import Papers.arxiv_2507_15129.MixedCubic
public import Papers.arxiv_2507_15129.UnipotentCubic
public import Papers.arxiv_2507_15129.GeneralDim
public import Papers.arxiv_2507_15129.JordanAndHeights

/-!
# Counting Matrices in $\mathrm{SL}_3(\mathbb{Z})$ with Fixed Completely Split Character Polynomial

This umbrella module re-exports the Lean 4 formalization of Igor Rivin, *Counting Matrices in
$\mathrm{SL}_3(\mathbb{Z})$ with Fixed Completely Split Character Polynomial: Preliminary Upper
Bounds* (`arXiv:2507.15129`, licensed under CC BY 4.0).

All definitions, positive theorems, repaired local lemmas, quantitative logarithmic lower bounds,
and compiled refutations depend only on standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Module overview

* `Papers.arxiv_2507_15129.Defs`: entrywise $\ell^\infty$, $\ell^p$, and Frobenius matrix
  heights, characteristic-polynomial counting functions `charpolyCount` and `charpolyCountLp`,
  split characteristic polynomials, and upper-triangular / upper-block matrix constructors.
* `Papers.arxiv_2507_15129.Triangularization`: constructive Bézout $\mathrm{SL}_n(\mathbb{Z})$
  eigenvector reduction and general integral triangularization for matrices whose characteristic
  polynomial splits into linear factors over $\mathbb{Z}$.
* `Papers.arxiv_2507_15129.LogLowerBound`: quantitative lower bound
  $N_p(H) \ge \frac{1}{48} H^{\binom{n}{2}} \log H$ ($H \ge 3$) for all $n \ge 2$ and
  $p(x) = (x - 1)^a (x + 1)^b$ with $a + b = n$ and $b$ even, proving
  $N_p(H) \notin O\bigl(H^{\binom{n}{2}}\bigr)$.
* `Papers.arxiv_2507_15129.MixedCubic`: Section 2 and Appendix A for
  $p_1(x) = (x + 1)^2 (x - 1)$, including Lemma 2.1 (`lem:triangular-mixed`), exact conjugation
  identities, sharp total degree $4$ and height repairs, and refutations of `prop:mixed-bound` and
  the mixed half of `thm:main`.
* `Papers.arxiv_2507_15129.UnipotentCubic`: Sections 1, 3, 4, and Remark 5.2 for
  $p_2(x) = (x - 1)^3$, including the upper unitriangular normal form, nilpotent index criteria,
  degree and height repairs, and refutations of `prop:unipotent-bound` and `thm:main`.
* `Papers.arxiv_2507_15129.GeneralDim`: Sections 6 and 9 and Appendix B for general dimension
  $n = a + b$, including `lem:block-det`, integral reduction to upper-block form, exact parameter
  and crude box counts, the $H^{\binom{n}{2}}$ lower bound of `thm:unipotent-upper`, infinite
  centralizers for all upper-block matrices ($n \ge 2$), and refutations of `thm:general-upper`,
  the upper bound of `thm:unipotent-upper`, `lem:bounded-hermite`, `lem:stabilizer-finite`, and
  `prop:crude-vs-reduced`.
* `Papers.arxiv_2507_15129.JordanAndHeights`: Sections 7 and 8, defining Jordan partition strata
  via `Module.End.jordanPartition`, proving the combinatorial block-parameter identity alongside
  refutations of normalized free-entry equality and the Section 7 Corollary, and establishing
  entrywise $\ell^p$ / Frobenius height norm equivalence.

## Formalization Notes

Statement discrepancies and compiled refutations are documented in
`README.md` (`## Formalization Notes`) and summarized in `Papers/arxiv_2507_15129/README.md`.
-/

public section

namespace Papers.arxiv_2507_15129

end Papers.arxiv_2507_15129
