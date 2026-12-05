# Symmetric $2$-$(35,17,8)$ designs with an automorphism of order 2

Lean 4 formalization of theoretical results, explicit involution witness constructions, Hadamard
$3$-design correspondences, and classification table arithmetic identities from Sanja Rukavina and
Vladimir D. Tonchev, *"Symmetric $2$-$(35,17,8)$ designs with an automorphism of order 2"*
(`arXiv:2503.13722`, 2025-03-17), proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Formalization Notes

The notes below record one statement discrepancy found during the Lean 4 formalization of Sanja
Rukavina and Vladimir D. Tonchev, *"Symmetric $2$-$(35,17,8)$ designs with an automorphism of
order 2"* (`arXiv:2503.13722`, 2025-03-17, `main.tex`).

### 1. Sharp Upper Bound on $f = 13$ Non-Fixed Orbit Rows

- **Source location**: `arXiv:2503.13722`, `main.tex`, Section 2,
  proof of Lemma 2.1, line 160.
- **Compiled statement in paper**: After listing the three possible row types for block orbits of
  length $2$ when $f = 13$—Type 1: $(a, n_2, n_1, n_0) = (8, 0, 9, 2)$; Type 2: $(6, 1, 9, 1)$;
  Type 3: $(4, 2, 9, 0)$—the text writes:
  > *"It is easy to check that by using rows of these types it is not possible to construct more
  > than $7$ rows satisfying (2)."*
- **Note**: Eight compatible rows of these types can satisfy Equation `(2)`
  (and Equation `(1)`, together with the orbit-matrix column-sum bounds); the sharp upper bound is
  $8$ rather than $7$.
- **Impact on paper theorems**: None. A full orbit matrix for $f = 13$ requires $(35 - 13)/2 = 11$
  non-fixed block-orbit rows of length $2$. Since $11 > 8$, orbit matrices for $f = 13$ still do not
  exist, and Lemma 2.1 ($f \notin \{13, 17\}$) and Theorem 2.2 remain completely valid.
- **Explicit counterexample (`m = 8` Type-2 rows)**:
  In [OrbitLemma.lean](Papers/arxiv_2503_13722/OrbitLemma.lean), `eightByTwentyFourOrbitSubmatrix : Matrix (Fin 8) (Fin 24) ℕ`
  constructs $8$ Type-2 rows using the $4 \times 6$ pair-incidence matrix `pairIncidenceFourSix` on
  `Fin 4` (columns $0..5$), paired with $M$ on rows $0..3$ and $1 - M$ on rows $4..7$ in columns
  $6..11$, column $12$ equal to $0$, and a split $\{2, 0\}$-star in the $11$ non-fixed columns
  $13..23$. Under all standing assumptions of the paper's orbit-matrix equations:
  1. `eightByTwentyFourOrbitSubmatrix_isTypeTwo` proves every row is of Type 2 with $13$ binary
     fixed entries summing to $6$, $11$ non-fixed entries in $\{0, 1, 2\}$ with counts
     $(n_2, n_1, n_0) = (1, 9, 1)$, and total row sum $17$ (Equation `(1)`).
  2. `eightByTwentyFourOrbitSubmatrix_eq2` proves that every pair of rows $s, t \in \{0, \dots, 7\}$
     satisfies Equation `(2)`:
     $2 \sum_{r=0}^{12} O_{s,r} O_{t,r} + \sum_{j=0}^{10} O_{s,13+j} O_{t,13+j} = 16 + 9 \delta_{s,t}$.
  3. `eightByTwentyFourOrbitSubmatrix_colSums` proves every fixed column satisfies
     $2 \sum_{s=0}^{7} O_{s,r} \le 17$ and every non-fixed column satisfies
     $2 \sum_{s=0}^{7} O_{s,13+j} \le 34$.
- **Sharp amended bound**:
  `card_le_eight_of_nonFixedRows_f13` proves under standard Lean axioms that any family $S$ of
  rows with $13$ fixed columns ($\le 1$) and $11$ non-fixed columns ($\le 2$) satisfying Equations
  `(1)` and `(2)` has $|S| \le 8$ (via centering $v_{s,j} = O_{s,j} - 1 \in \{-1, 0, 1\}$, showing
  that for $|S| \ge 4$ all supports share a common column $j_0$, and evaluating the nonnegative
  quadratic form $\sum_{r=0}^{12} (\sum_s \sigma_s (2 O_{s,r} - 1))^2 \ge 0$), and
  `f13_sharp_eight_rows_witness` bundles sharpness together with `lemma_2_1` ($f \notin \{13, 17\}$).

## Source & Attribution

- **Title**: *Symmetric 2-(35,17,8) designs with an automorphism of order 2*
- **Author(s)**: Sanja Rukavina, Vladimir D. Tonchev
- **Copyright**: Copyright © 2025 Sanja Rukavina, Vladimir D. Tonchev (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2503.13722 (`arXiv:2503.13722`); arXiv math.CO (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Scope

All Lean declarations are proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`), with zero `sorry`s and zero custom axioms:

- **Formally proved in Lean**:
  - Canonical orbit-matrix theory for symmetric $(v, k, \lambda)$-BIBDs (Lander's fixed-point
    equality, Burnside orbit-count equality, Equations `(1)` and `(2)`, involution bounds
    $f + 2(k - \lambda) \le v$, parity $f \equiv v \pmod 2$, and $f \ne 1$ for even $\lambda$).
  - Exclusion of $f \in \{13, 17\}$ (Lemma 2.1) and restriction of nontrivial order-$2$ fixed-point
    counts on symmetric $2$-$(35,17,8)$ designs to $f \in \{3, 5, 7, 9, 11, 15\}$, including the
    sharp bound $m \le 8$ on $f = 13$ non-fixed orbit rows and an explicit $8 \times 24$ Type-2
    realization.
  - Explicit constructions of symmetric $2$-$(35,17,8)$ designs on `Fin 35` admitting nontrivial
    order-$2$ automorphisms for every $f \in \{3, 5, 7, 9, 11, 15\}$ (using the $S_8$-symmetric
    design $D_{35}$, the Latin-$6$ difference set in $\mathbb{Z}_6 \times \mathbb{Z}_6$, and a
    $\mathbb{Z}_6 \times \mathbb{Z}_3$-invariant $4$-orbit design), yielding an exact
    if-and-only-if fixed-point spectrum characterization.
  - General $2$-$(4t - 1, 2t - 1, t - 1) \leftrightarrow 3$-$(4t, 2t, t - 1)$ Hadamard extension,
    derivation, cubic variance identity, $\{0, t\}$ intersection dichotomy, complement closure,
    uniqueness of extension up to isomorphism, derived isomorphism criterion via
    $\mathrm{Aut}(D^*)$-transitivity, point-stabilizer `MulEquiv` correspondence, and involution
    lifting parity ($f \mapsto f + 1 \in \{4, 6, 8, 10, 12, 16\}$) specialized to
    $(35, 17, 8) \leftrightarrow (36, 18, 8)$.
  - Exact arithmetic sums and overcounting balance identities for Tables 2–4.
- **Outside the formalization**:
  - Exhaustive computer enumeration and isomorphism reduction (performed in the paper using
    Ćepulić's orbit-matrix program, Janko's indexing method, and GAP/DESIGN) establishing the exact
    isomorphism-class counts $11{,}642{,}495$ for symmetric $2$-$(35,17,8)$ designs and
    $1{,}015{,}225$ for $3$-$(36,18,8)$ designs, as well as the group structure labels in Tables 3
    and 4.

## Section-to-Module Mapping

| Source (`main.tex`, `arXiv:2503.13722`) | Lean module | Main declarations |
|:--- |:--- |:--- |
| Section 2: orbit equations `(1)`–`(2)` & bounds $3 \le f \le 17$ | [OrbitLemma.lean](Papers/arxiv_2503_13722/OrbitLemma.lean) | `involution_orbitMatrix_equations`, `fixed_point_bounds_and_parity`, `fixed_point_bounds_and_parity_of_aut` |
| Section 2, Lemma 2.1 (`f ∉ {13, 17}`), row types & sharp `m ≤ 8` bound | [OrbitLemma.lean](Papers/arxiv_2503_13722/OrbitLemma.lean) | `lemma_2_1`, `card_fixedPoints_ne_13_and_ne_17_of_aut`, `f17_nonFixedRow_all_one`, `f17_card_le_one_of_nonFixedRows`, `f13_nonFixedRow_three_types`, `card_le_eight_of_nonFixedRows_f13`, `eightByTwentyFourOrbitSubmatrix`, `f13_sharp_eight_rows_witness` |
| Section 2, Theorem 2.2 (bullet 1: `f ∈ {3,5,7,9,11,15}`) & existence witnesses | [OrbitLemma.lean](Papers/arxiv_2503_13722/OrbitLemma.lean), [Witness.lean](Papers/arxiv_2503_13722/Witness.lean), [arxiv-2503.13722.lean](Papers/arxiv_2503_13722/Umbrella.lean) | `fixedPoints_in_allowed_set`, `isSymmetricBIBD_d35Blocks`, `isSymmetricBIBD_latin6Design`, `isSymmetricBIBD_designF9`, `exists_isSymmetricBIBD_35_17_8_with_involution`, `order_two_fixedPoints_spectrum_iff` |
| Section 2, Tables 2–3 arithmetic | [HadamardThreeDesign.lean](Papers/arxiv_2503_13722/HadamardThreeDesign.lean) | `tableTwo_orbitMatrix_sum`, `tableTwo_design_sum`, `tableTwo_largeAut_sum`, `tableThree_total_sum`, `tableThree_nonZ2_sum`, `tableTwo_tableThree_balance` |
| Section 3: Hadamard `3`-design extension, uniqueness, derived isomorphism & stabilizers | [HadamardThreeDesign.lean](Papers/arxiv_2503_13722/HadamardThreeDesign.lean), [Witness.lean](Papers/arxiv_2503_13722/Witness.lean), [arxiv-2503.13722.lean](Papers/arxiv_2503_13722/Umbrella.lean) | `isTDesign_hadamardExtend_36_18_8`, `isSymmetricBIBD_derivedDesign_35_17_8`, `nonempty_iso_hadamardExtend_35_17_8_iff`, `nonempty_iso_derivedDesign_35_17_8_iff_exists_aut`, `stabilizerAutMulEquiv36`, `card_derivedIsoClasses_eq_card_orbits_36`, `involution_lift_hadamardExtend_35_17_8`, `hadamardThree_36_18_8_involution_fixedPoints_of_fixed`, `witness_hadamardExtend_involutions_realized` |
| Section 3, Table 4 arithmetic | [HadamardThreeDesign.lean](Papers/arxiv_2503_13722/HadamardThreeDesign.lean) | `tableFour_length`, `tableFour_total_sum`, `tableFour_nonZ2_sum`, `tableFour_Z2_count_and_diff` |

Reusable symmetric orbit-matrix and Hadamard $3$-design infrastructure is factored into
[SymmetricOrbitMatrix.lean](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Combinatorics/BlockDesign/SymmetricOrbitMatrix.lean)
and [HadamardExtension.lean](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Combinatorics/BlockDesign/HadamardExtension.lean).
