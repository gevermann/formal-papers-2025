module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xingyu Cheng, Reese Lance, Nikhil
   Nagabandi, Andrey Smirnov, "Quantum Difference Equations for Grassmannians", arXiv:2510.21653
   (v1), https://arxiv.org/abs/2510.21653. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_21653.CohomologicalBethe
public import Papers.arxiv_2510_21653.Combinatorics
public import Papers.arxiv_2510_21653.Errata
public import Papers.arxiv_2510_21653.KTheoreticBethe
public import Papers.arxiv_2510_21653.KTheoreticBetheVectors
public import Papers.arxiv_2510_21653.PartitionFunctions
public import Papers.arxiv_2510_21653.QuantumCohomology
public import Papers.arxiv_2510_21653.QuantumCohomologyP1
public import Papers.arxiv_2510_21653.QuantumKPieri
public import Papers.arxiv_2510_21653.QuantumKTheory
public import Papers.arxiv_2510_21653.RMatrices
public import Papers.arxiv_2510_21653.SymmetricPolynomials
public import Papers.arxiv_2510_21653.TransferQuantumK

/-!
# Quantum Difference Equations for Grassmannians (`arXiv:2510.21653v1`)

Complete Lean 4 formalization of Xingyu Cheng, Reese Lance, Nikhil Nagabandi, and Andrey Smirnov,
*Quantum Difference Equations for Grassmannians* (`arXiv:2510.21653v1`), proved under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `Papers.arxiv_2510_21653.Combinatorics`: Young diagrams in the `k × (n - k)` rectangle,
  the lattice-path bijection to `k`-subsets of `{0, ..., n - 1}`, rook strips, and Pieri boundary
  operations (`addBoxShapes`, `rimRemoveShapes`, `stripFirstRowCol`, `extendFirstRow`).
- `Papers.arxiv_2510_21653.SymmetricPolynomials`: factorial Schur polynomials (`factSchurPoly`),
  double Grothendieck polynomials (`doubleGrothendieckPoly`), division-free bialternant identities,
  `Gr(2, 4)` examples, and the algebraic rook-strip Pieri rule (`Proposition 2.6`).
- `Papers.arxiv_2510_21653.RMatrices`: cohomological and K-theoretic attracting matrices
  `T^+`, `T^-` on `\mathbb{P}^1`, rational and trigonometric 5-vertex `R`-matrices, Yang-Baxter
  equations, `n`-site XXZ monodromy matrix `L(x)`, RTT relation, and transfer matrix
  commutativity `[T(x), T(y)] = 0`.
- `Papers.arxiv_2510_21653.PartitionFunctions`: unified 5-vertex monodromy and row transfer
  operators, cohomological and K-theoretic partition functions coinciding with factorial Schur
  (`cohPartitionFunction_eq_evalFactSchur`, Section 3.2) and double Grothendieck polynomials
  (`kPartitionFunction_eq_evalDoubleGrothendieck`, Section 4.2).
- `Papers.arxiv_2510_21653.QuantumCohomologyP1`: quantum multiplication operator `M^C(z)`
  (`Proposition 3.1`) and `\mathrm{QH}^*_T(\mathrm{Gr}(1, n))` Gamma-series QDE solution
  (`Proposition 3.3`).
- `Papers.arxiv_2510_21653.QuantumCohomology`: double-product Gamma ratio identity
  (`Lemma 3.5`), Satake determinant and Gamma-series QDE solution for
  `\mathrm{QH}^*_T(\mathrm{Gr}(k, n))` (`Theorem 3.4`), and nonequivariant specialization
  `u_i → 0` (`Section 3.6`).
- `Papers.arxiv_2510_21653.CohomologicalBethe`: real and complex sectorial digamma asymptotics,
  cohomological saddle-point limit to the Bethe equations (`Proposition 3.6`), and cohomological
  Bethe eigenvectors of `M^C(z)^T`.
- `Papers.arxiv_2510_21653.QuantumKPieri`: K-theoretic quantum multiplication operator `M(z)`
  (`Proposition 4.1`), `Gr(2, 4)` examples (`Example 4.2`), `q`-Pochhammer splitting identity
  (`Lemma 4.5`), and boundary rook-strip splitting (`Lemma 4.6`).
- `Papers.arxiv_2510_21653.QuantumKTheory`: equivariant K-theoretic QDE solution
  `\Psi_\lambda(x, z)` (`Theorem 4.4`, `Section 4.3`) via minor expansion and
  telescoping sums, and its nonequivariant specialization `u_l = 1` (`Subsection 4.5`).
- `Papers.arxiv_2510_21653.KTheoreticBethe`: analytic `HasDerivAt` / logarithmic derivative
  link between `qPochhammerInf` and `kLogDerivQPochC`/`kLogDerivQPoch`, real and complex
  `q`-Pochhammer logarithmic derivative asymptotics (`Lemma 4.8`), and K-theoretic saddle-point
  derivation of the XXZ Bethe equations (`Proposition 4.7`).
- `Papers.arxiv_2510_21653.KTheoreticBetheVectors`: single-box double Grothendieck identity,
  K-theoretic off-shell Bethe vectors (`kOffShellBetheVector`), and eigenvector theorems for
  `M(z)^T` (`Subsection 4.4`).
- `Papers.arxiv_2510_21653.TransferQuantumK`: Introduction theorem (`maindraft.tex`,
  lines 141--146): spin-weight invariance of `twistedTransferMatrix`, exact `x^{n - k}`
  coefficient identification with `kQuantumMultMat`, and `[T(y), M(z)] = 0`.
- `Papers.arxiv_2510_21653.Errata`: machine-checked counterexamples for the printed
  discrepancies in `Theorem 3.4`, `Lemma 4.5`, and `Lemma 4.8`, plus joint non-vacuity witnesses on
  `Gr(2, 4)`.

## Source correspondence

- `maindraft.tex` (`arXiv:2510.21653v1`, Sections 1--4).

## Formalization notes

- See `Papers/arxiv_2510_21653/README.md` (`## Formalization Notes`).
-/

public section

namespace Papers.arxiv_2510_21653

end Papers.arxiv_2510_21653
