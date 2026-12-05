module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Galvin, Emily McMillon, JD Nir,
   Amanda Redlich, "Long paths need not minimize $H$-colorings among trees", arXiv:2510.18770 (v1),
   https://arxiv.org/abs/2510.18770. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_18770.Defs
public import Papers.arxiv_2510_18770.PathFamilies
public import Papers.arxiv_2510_18770.AutomorphicSimilarity
public import Papers.arxiv_2510_18770.TxyzOrbits
public import Papers.arxiv_2510_18770.ExplicitSeven
public import Papers.arxiv_2510_18770.AsymptoticTxyz
public import Papers.arxiv_2510_18770.StronglyLeontovich

/-!
# Long Paths Need Not Minimize $H$-Colorings Among Trees (`arXiv:2510.18770v1`)

Formalization of David Galvin, Emily McMillon, JD Nir, and Amanda Redlich,
*"Long paths need not minimize $H$-colorings among trees"*, `arXiv:2510.18770v1` (2025).

All definitions, lemmas, propositions, theorems, and corollaries of the paper are proved under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Module Map & Source Correspondence

* `PaperLib.Combinatorics.ExtremalGraphTheory.TreeHomomorphismBound`:
  Sidorenko's tree homomorphism inequality (Theorem 1.1), Hoffman–London path-to-star
  bound, and forest sharpness witness.
* `Papers.arxiv_2510_18770.Defs`:
  Unweighted and pinned homomorphism counts (`homCount`, `pinnedHomCount`), Leontovich and strongly
  Leontovich target digraphs (`IsLeontovichAt`, `StronglyLeontovich`), depth-3 spherically
  symmetric trees $T(x, y, z)$ (`Txyz`), root-looped target $\widehat{T}(x, y, z)$ (`TxyzHat`), and
  root-joined double tree (`doubleTxyz`).
* `Papers.arxiv_2510_18770.PathFamilies`:
  Path-like extensions (`pathAppend`), the tree family $E_n$ (`enGraph`), isomorphisms from $P_1$
  and $P_4$, and factor-of-two homomorphism scaling for `doubleTxyz`
  (`homCount_doubleTxyz_eq_two_mul`).
* `Papers.arxiv_2510_18770.AutomorphicSimilarity`:
  Sidorenko's theorem and diameter-2 star specialization (`homCount_le_starGraph`,
  `homCount_pathGraph_le_of_diam_le_two`), automorphic similarity classes (`AutomorphicOrbit`),
  equitable neighborhood invariance (Lemma 2.1), representative independence of
  pinned counts (Lemma 2.2), matrix-power formula for path-like families
  (Theorem 2.3), and spectral expansion (Corollary 2.4).
* `Papers.arxiv_2510_18770.TxyzOrbits`:
  Automorphism orbit characterizations, $4 \times 4$ automorphic similarity matrices, characteristic
  polynomials, and $P_4$ seed vectors for $T(x, y, z)$ and $\widehat{T}(x, y, z)$.
* `Papers.arxiv_2510_18770.ExplicitSeven`:
  Explicit 7-vertex example $\mathrm{hom}(E_7, T(18, 3, 32)) < \mathrm{hom}(P_7, T(18, 3, 32))$
  (Theorem 1.3), recursive tree homomorphism vector formula, 7-vertex
  tree extremality of $E_7$, and 78-vertex analysis of $T(7, 1, 9)$ at $n = 7$ and $n = 13$.
* `Papers.arxiv_2510_18770.AsymptoticTxyz`:
  Odd-parity Leontovich property and even-parity reversal for $T(7, 1, 9)$
  (Theorem 1.4, first part).
* `Papers.arxiv_2510_18770.StronglyLeontovich`:
  Strong Leontovich property and $< 0.99994$ asymptotic ratio for $\widehat{T}(400, 3, 800)$ and
  the connected simple graph `doubleTxyz 400 3 800`
  (Theorem 1.4, second part).

## Main declarations

* `Papers.arxiv_2510_18770.path_not_eventually_minimizer`: combined statement of
  Theorem 1.4 establishing both the odd-$n$ inequality and
  eventual odd-$n$ Leontovich property for $T(7, 1, 9)$ and the all-$n$ inequality and strong
  Leontovich property for $\widehat{T}(400, 3, 800)$.
-/

public section

namespace Papers.arxiv_2510_18770

/-- Combined asymptotic main result (Theorem 1.4):
for all sufficiently large odd $n$, $\mathrm{hom}(E_n, T(7, 1, 9)) < \mathrm{hom}(P_n, T(7, 1, 9))$
(so $T(7, 1, 9)$ is Leontovich for all sufficiently large odd $n$), and for all sufficiently large
$n$, $\mathrm{hom}(E_n, \widehat{T}(400, 3, 800)) < \mathrm{hom}(P_n, \widehat{T}(400, 3, 800))$
(so $\widehat{T}(400, 3, 800)$ is strongly Leontovich). -/
theorem path_not_eventually_minimizer :
    (∀ᶠ n in Filter.atTop, Odd n →
      homCount (enGraph n) (Txyz 7 1 9).toDigraph <
        homCount (SimpleGraph.pathGraph n) (Txyz 7 1 9).toDigraph) ∧
    (∀ᶠ n in Filter.atTop,
      homCount (enGraph n) (TxyzHat 400 3 800) <
        homCount (SimpleGraph.pathGraph n) (TxyzHat 400 3 800)) ∧
    (∀ᶠ n in Filter.atTop, Odd n → IsLeontovichAt (Txyz 7 1 9).toDigraph n) ∧
    StronglyLeontovich (TxyzHat 400 3 800) :=
  ⟨eventually_odd_homCount_enGraph_lt_pathGraph_Txyz_7_1_9,
   eventually_homCount_enGraph_lt_pathGraph_TxyzHat_400_3_800,
   eventually_odd_isLeontovichAt_Txyz_7_1_9,
   stronglyLeontovich_TxyzHat_400_3_800⟩

end Papers.arxiv_2510_18770
