module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jose Maria P. Balmaceda, Dom Vito A.
   Briones, Joris Buloron, "Association Scheme on Triples from the Unitary Group",
   arXiv:2511.01604, https://arxiv.org/abs/2511.01604. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2511_01604.TernarySubalgebra

/-!
# Association Scheme on Triples from the Unitary Group ($U(3, q^2)$)

Entry-point module re-exporting all formalization components for `arXiv:2511.01604`
("Association Scheme on Triples from the Unitary Group" by Jose Maria P. Balmaceda, Dom Vito A.
Briones, and Joris N. Buloron, 2025-11-27 source), built on canonical `Mathlib`, `TauCeti`, and
`PaperLib` carriers under standard Lean axioms:

* `Papers.arxiv_2511_01604.HermitianForm`: fixed subfield $F_0$, standard Hermitian form $B$
  of Witt index $1$ in the hyperbolic-plus-unit basis $\{u, v, w\}$, $U(3, q^2)$, and $PGU(3, q^2)$.
* `Papers.arxiv_2511_01604.IsotropicCone`: projective Hermitian quadratic cone $\mathbb{P}C$,
  $2$-transitive action of $U(3, q^2)$ on $\mathbb{P}C$, kernel equal to $Z(U(3, q^2))$, and
  faithful $2$-transitive action of $PGU(3, q^2)$.
* `Papers.arxiv_2511_01604.StabilizerOrbits`: partition
  $\mathbb{P}C = \{[u], [v]\} \sqcup \Omega_0 \sqcup \Omega'$, cardinalities
  $|\Omega_0| = q - 1$, $|\Omega'| = q(q^2 - 1)$, and $|\mathbb{P}C| = q^3 + 1$, diagonal
  two-point stabilizer $U(3, q^2)_{[u], [v]}$, transitivity on $\Omega_0$, and $q$-orbit
  decomposition of $\Omega'$ ($q + 1$ nontrivial classes).
* `Papers.arxiv_2511_01604.UnitaryAST`: canonical and explicit transversal ASTs (`unitaryRel T`)
  with $q + 5$ relations, nontrivial valencies $n_4 = q - 1$ and $n_i = q^2 - 1$ ($i \ge 5$),
  even-characteristic primitive-element transversal, real-carrier errata verifications, and
  Hermitian triple invariant `tripleKappa`.
* `Papers.arxiv_2511_01604.DegenerateIntersections`: intersection numbers $p_{ijk}^\ell$ for
  $\ell \in \{1, 2, 3, 4\}$.
* `Papers.arxiv_2511_01604.NondegenerateIntersections`: intersection numbers $p_{ijk}^\ell$ for
  $\ell \ge 5$ and multiplicative $F_0^\times$-nonvanishing criteria.
* `Papers.arxiv_2511_01604.TernarySubalgebra`: combined parameter summary, prime-power
  inhabitation, $1$-dimensional ternary subalgebra $\mathbb{C} A_4$, characteristic-$2$
  vanishing and non-subalgebra theorems for $\mathbb{C} A_i$ ($i \ge 5$), and concrete finite-field
  witnesses on `GaloisField 2 2` and `GaloisField 3 2`.

All declarations are verified under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`) with zero `sorry`s and zero custom axioms.
-/

public section

namespace Papers.arxiv_2511_01604

end Papers.arxiv_2511_01604
