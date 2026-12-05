# Smooth Geometry of Graded Skew Clifford Algebras (`arXiv:2511.15113v1`)

Lean 4 formalization of Andrés Rubiano, *"Smooth geometry of graded skew Clifford algebras"*
(`arXiv:2511.15113v1`), proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`) inside `namespace Papers.arxiv_2511_15113`.

## Source & Attribution

- **Title**: *Smooth geometry of graded skew Clifford algebras*
- **Author(s)**: Andrés Rubiano
- **Copyright**: Copyright © 2025 Andrés Rubiano (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2511.15113 (`arXiv:2511.15113v1`); arXiv math.RA (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and the [Formalization Notes](#formalization-notes) below are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope & Verification

All definitions, lemmas, propositions, theorems, corollaries, examples, and counterexamples in this
directory compile under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with
no external megatheorems and no unproved conjecture hypotheses.

Where statements or proof steps in `arXiv:2511.15113v1` require sharpened hypotheses—most notably:

1. characteristic zero (`[CharZero k]`) and Gelfand–Kirillov dimension $\mathrm{GKdim}_k(C) = n$ for
   differential smoothness of graded (skew) Clifford algebras and polynomial algebras,
2. diagonal defining matrices $M_1, \dotsc, M_n$ (or simultaneous congruence diagonalizability under
   $\mathrm{GL}_n(k)$ in the graded Clifford case) for compatibility of the connected twisted
   exterior differential $x_i\,dx_i = (dx_i) x_i$ with the quadratic Clifford relations,
3. characteristic $\neq 2$, generator linear independence, and disjointness of strict
   upper-triangular products for the `(i) → (ii)` direction of the Cassidy–Vancliff independence
   lemma, and
4. exact sign and parameter restrictions in the four-generator matrix families of Section 4,

this formalization provides both compiling counterexamples on canonical algebraic carriers and the
repaired theorems; see [Formalization Notes](#formalization-notes) for details. Whether non-congruence-diagonalizable
graded (skew) Clifford algebras of Gelfand–Kirillov dimension $n$ in characteristic zero admit
integrable differential calculi outside the diagonal generator-scaling ansatz of Section 3 remains
open, as noted in Section 5 (*Future work*) of `arXiv:2511.15113v1`; Remark 4.5 at the end of
Section 4 is a bibliographic remark on three-dimensional Sklyanin algebras and introduces no new
claims in this paper.

## Module Map

- [`Papers/arxiv_2511_15113.lean`](Papers/arxiv_2511_15113/): top-level umbrella module re-exporting
  all ten modules below.
- [`IntegrableCalculus.lean`](Papers/arxiv_2511_15113/IntegrableCalculus.lean): Section 2.1 differential graded algebras
  (`IsDifferentialGradedAlgebra`, `isDifferentialGradedAlgebra_iff_isDGAlgebra`), differential
  calculi (`DifferentialCalculus`, equivalence of left and right density `𝒜_eq_rightDiffSpan`,
  `IsConnected`), dimension, volume forms, right volume projection `volumeRightProj`, Nakayama
  automorphism `volumeAut`, integral forms `IntegralForms`, contraction `contractForms`,
  divergences `Divergence`, higher extensions `Divergence.extend`, Brzeziński's graded Leibniz rule
  `extend_contractForms`, flatness `Divergence.IsFlat`, and the cokernel integral map `integralMap`.
- [`IntegrableCriteria.lean`](Papers/arxiv_2511_15113/IntegrableCriteria.lean): Section 2.1 automorphism-twisted bimodules
  `TwistedBimodule`, integrable calculi (`IntegrableData`, `IsIntegrable`, automatic flatness
  `IntegrableData.isFlat`), and the Brzeziński–Sitarz dual-basis projectivity and integrability
  criteria (`projective_forms_right_of_dualBasis`, `projective_forms_left_of_dualBasis`,
  `integrableData_of_dualBasis`, `isIntegrable_and_projective_of_dualBasis`).
- [`DifferentialSmoothness.lean`](Papers/arxiv_2511_15113/DifferentialSmoothness.lean): Section 2.1 differential smoothness
  `IsDifferentiallySmooth` via `Algebra.gkDim`, isomorphism invariance `IsDifferentiallySmooth.congr`,
  non-smoothness of finite-dimensional algebras of rank $> 1$, positive-characteristic failure on
  $(\mathbb{Z}/3\mathbb{Z})[X]$ (`not_isDifferentiallySmooth_zmod3_polynomial`), and Remark 2.8 on
  the singular coordinate cross $k[x, y] / \langle x y \rangle$ (`coordCrossQuotient`,
  `gkDim_coordCrossQuotient`, `not_exists_connected_integrable_coordCrossQuotient`,
  `not_isDifferentiallySmooth_coordCrossQuotient_complex`).
- [`SkewClifford.lean`](Papers/arxiv_2511_15113/SkewClifford.lean): Section 2.2 graded Clifford algebras
  (`IsGradedCliffordAlgebra`, universal quotient `GradedCliffordAlgebra`, $\mathbb{Z}$-grading
  `gradedCliffordGrading`, $\mathrm{GL}_n(k)$ congruence isomorphism
  `GradedCliffordAlgebra.congruenceAlgEquiv`), Example 2.10 (`example210M`, defining relations,
  counterexample `example210_x1_sq_ne_y1`, and congruence diagonalization
  `isDiag_congruentMatrices_example210`), $\mu$-symmetric matrices `IsMuSymmetric`, normalizing
  sequences `IsNormalizingSequence`, and graded skew Clifford algebras
  `IsGradedSkewCliffordAlgebra`.
- [`MatrixCriteria.lean`](Papers/arxiv_2511_15113/MatrixCriteria.lean): Section 2.2 Lemma 2.14 (`skewCliffordYMatrix`,
  unconditional implications, Cassidy–Vancliff three-way equivalence `tfae_skewClifford_independent`,
  and sharpness counterexamples `counterexample_char_two_skewClifford` and
  `counterexample_char_zero_deg_y_skewClifford`), Section 3 matrix conditions
  (`SatisfiesRubianoMatrixCond`, `SatisfiesTrueAutCond`), and Section 4 matrix families
  (`example41M`/`Mu`, `example42M`/`Mu`, `example43M`/`Mu`, `example44M`/`Mu`).
- [`QuantumAffineRigidity.lean`](Papers/arxiv_2511_15113/QuantumAffineRigidity.lean): finite generation, exact
  Gelfand–Kirillov dimension $n$ (`gkDim_quantumAffineSpace`), and Gelfand–Kirillov quotient
  rigidity (`bijective_of_surjective_quantumAffineSpace`) of `QuantumAffineSpace`, Example 2.13
  quantum-plane realizations (`quantumPlanePresentedAlgEquiv`,
  `isGradedSkewCliffordAlgebra_quantumPlane`), canonical lifts `diagSkewCliffordLift`, and the
  universal diagonal graded Clifford isomorphism `diagGradedCliffordAlgEquiv`.
- [`TwistedExteriorAlgebra.lean`](Papers/arxiv_2511_15113/TwistedExteriorAlgebra.lean): Section 3 Grassmann algebra carrier
  `TwistedExteriorAlgebra`, diagonal generator-scaling automorphisms `scaleAut`, multiplicative
  $2$-cocycle `wedgeSign` (`wedgeSign_assoc`), ring/algebra structure, and internal $\mathbb{N}$-grading
  `exteriorGrade`.
- [`TwistedExteriorCalculus.lean`](Papers/arxiv_2511_15113/TwistedExteriorCalculus.lean): Section 3 skew partial derivatives
  `skewPartial`, exterior differential `exteriorDiff`, bundled calculus `twistedExteriorCalculus`,
  dimension $n$, connectedness in characteristic zero (`isConnected_twistedExteriorCalculus`),
  volume form `topVolumeForm`, Grassmann dual bases (`dualBasis_twistedExteriorCalculus`),
  integrability and projectivity (`isIntegrable_and_projective_twistedExteriorCalculus`), and
  Remark 2.2 non-graded-commutativity witnesses (`not_gradedCommutative_twistedExteriorCalculus`).
- [`SmoothnessCriteria.lean`](Papers/arxiv_2511_15113/SmoothnessCriteria.lean): Example 2.7 and quantum-plane smoothness
  (`isDifferentiallySmooth_quantumAffineSpace`, `isDifferentiallySmooth_mvPolynomial`,
  `isDifferentiallySmooth_quantumPlanePresented`), Section 3 scaling and connectedness obstructions
  (`scalingRelCoeff_eq_zero_iff_satisfiesTrueAutCond`,
  `not_isConnected_quantumAffineSpace_of_anticomm_dx`,
  `exteriorDiff_skewCliffordRel_eq_zero_iff_isDiag`), positive-characteristic and
  characteristic-zero counterexamples (`counterexample_theo1_cor32_pos_char`,
  `counterexample_theo1_cor32_char_zero_quotient`), repaired Theorem 3.1
  (`isDifferentiallySmooth_of_isGradedSkewCliffordAlgebra_isDiag`,
  `isDifferentiallySmooth_of_isGradedSkewCliffordAlgebra_finrank_Y`,
  `isDifferentiallySmooth_of_isGradedSkewCliffordAlgebra_degOneSq`), repaired Corollary 3.2
  (`isDifferentiallySmooth_diagGradedCliffordAlgebra`,
  `isDifferentiallySmooth_congruenceDiag_gradedCliffordAlgebra`,
  `isDifferentiallySmooth_of_isGradedCliffordAlgebra_isDiag`), Example 2.10 smoothness for all
  $\lambda$ (`isDifferentiallySmooth_example210`), and noncommutative joint witness
  `nonvacuous_diagSkewClifford_rat`.
- [`CliffordExamples.lean`](Papers/arxiv_2511_15113/CliffordExamples.lean): Section 4 printed defining relations, generator
  linear independence (`linearIndependent_example41PrintedGen`), `y`- and `Y`-span rank collapse
  theorems (`example41_collapse_of_printed_and_matrix`, `example42_y_dependent_and_finrank_le_two`,
  `example43_finrank_Y_le_three`, `example43_collapse_of_printed_and_matrix`), printed-relation
  entailment (`example44_printedRels_of_skewClifford`), non-vacuous witnesses
  (`example41_collapse_nonvacuous_complex`, `example42_dependent_nonvacuous_rat`,
  `example43_collapse_nonvacuous_rat`, `example44_nonvacuous_rat`), and congruence-diagonalization
  and twisted-exterior-differential obstructions (`example41_not_congruenceDiag`–`example44_not_congruenceDiag`,
  `example41_exteriorDiff_obstruction`–`example44_exteriorDiff_obstruction`).

## Formalization Notes

This section documents mathematical statement and proof-step discrepancies encountered in the
compiled source `main.tex` of Andrés Rubiano, *"Smooth geometry of graded
skew Clifford algebras"* (`arXiv:2511.15113v1`), together with the corresponding compiling
counterexamples and repaired theorems in `namespace Papers.arxiv_2511_15113`.

---

### 1. Characteristic-Zero Requirement in Example 2.7 (`main.tex`, lines 462–464)

- **Compiled source claim**: Over a fixed base field $\Bbbk$ (`main.tex`, line 140, with no
  characteristic assumption), Example 2.7 states that the polynomial algebra
  $\Bbbk[x_1, \dotsc, x_n]$ has Gelfand–Kirillov dimension $n$ and that its exterior calculus makes
  $\Bbbk[x_1, \dotsc, x_n]$ differentially smooth.
- **Discrepancy**: In positive characteristic $p > 0$, $d(x_i^p) = p x_i^{p-1}\,dx_i = 0$, so the
  exterior calculus is not connected ($\ker(d|_{\Omega^0}) \neq \Bbbk$). More strongly, at $p = 3$
  and $n = 1$, *no* $1$-dimensional connected integrable differential calculus exists over
  $(\mathbb{Z}/3\mathbb{Z})[X]$ for any twisting automorphism.
- **Counterexamples**: `not_isDifferentiallySmooth_zmod3_polynomial` (`DifferentialSmoothness.lean`)
  and `not_isDifferentiallySmooth_zmod3_mvPolynomial` (`SmoothnessCriteria.lean`).
- **Repaired theorem**: `isDifferentiallySmooth_mvPolynomial` (`SmoothnessCriteria.lean`) proves
  that `MvPolynomial (Fin n) k` is differentially smooth for every `n : ℕ` over any field `k` with
  `[CharZero k]`.

---

### 2. Second Diagonal Relation in Example 2.10 (`main.tex`, lines 485–498)

- **Compiled source claim**: For $M_1 = \begin{bmatrix} 2 & \lambda \\ \lambda & 0 \end{bmatrix}$
  and $M_2 = \begin{bmatrix} 0 & 0 \\ 0 & 1 \end{bmatrix}$, Example 2.10 writes the defining
  relations of the graded Clifford algebra $C$ as $2 x_1^2 = 2 y_1$, $x_2^2 = y_2$, and
  $x_1 x_2 + x_2 x_1 = \lambda y_1 = \lambda x_1^2$.
- **Discrepancy**: Evaluating Definition 2.9(i)
  ($x_i x_j + x_j x_i = \sum_{k=1}^n (M_k)_{ij} y_k$) at $i = j = 2$ yields
  $x_2 x_2 + x_2 x_2 = 2 x_2^2 = (M_1)_{22} y_1 + (M_2)_{22} y_2 = y_2$ rather than $x_2^2 = y_2$
  (and cancelling the factor of $2$ in $2 x_1^2 = 2 y_1$ requires $\mathrm{char}(\Bbbk) \neq 2$).
- **Counterexample**: `example210_x1_sq_ne_y1` (`SkewClifford.lean`) proves
  `cliffordX k (example210M k lam) 1 ^ 2 ≠ cliffordY k (example210M k lam) 1` in the universal
  graded Clifford algebra over every field `k` and for every `lam : k`.
- **Repaired theorems**: `example210_rel_x0_sq`, `example210_x0_sq_eq_y0` (`[NeZero (2 : k)]`),
  `example210_rel_x1_sq` (`2 • x_1 ^ 2 = y_1`), `example210_rel_anticomm`, and
  `example210_rel_anticomm_sq` (`[NeZero (2 : k)]`) in `SkewClifford.lean`.

---

### 3. Standing Hypotheses for `(i) → (ii)` in Lemma 2.14 (`main.tex`, lines 531–538)

- **Compiled source claim**: For any graded skew Clifford algebra $C$ (as defined in
  Definition 2.12), Lemma 2.14 states that the following are equivalent:
  (i) $y_i \in (C_1)^2$ for all $1 \le i \le n$;
  (ii) $\dim_\Bbbk(\sum_{i,j=1}^n \Bbbk Y_{ij}) = n$; and
  (iii) $M_1, \dotsc, M_n$ are linearly independent.
- **Discrepancy**: While `(ii) → (iii)` and `(iii) → (i)` hold unconditionally for every graded
  skew Clifford algebra in the sense of Definition 2.12, the implication `(i) → (ii)` uses the
  ambient hypotheses of Cassidy and Vancliff (*J. Lond. Math. Soc.* **81**(1), 2010, Lemma 1.13),
  namely $\mathrm{char}(\Bbbk) \neq 2$, $\dim_\Bbbk(\sum_{l=1}^n \Bbbk y_l) = n$, and
  $\mathrm{span}_\Bbbk\{x_i x_j \mid i < j\} \cap \mathrm{span}_\Bbbk\{y_l\} = \{0\}$, which are
  not part of Definition 2.12 (transcribed from Veerapen, 2017, Definition 3.2):
  1. In characteristic $2$, $x_1^2 + \mu_{11} x_1^2 = 2 x_1^2 = 0$, so $M_1 = [0]$ on
     $\mathbb{F}_2[x_1]$ satisfies $y_1 = x_1^2 \in (C_1)^2$ with linearly independent $y$, while
     $Y = 0$.
  2. In characteristic $0$, $C = \mathbb{Q}[x_1]/(x_1^2)$ with $M_1 = [2]$ and $y_1 = 0$ satisfies
     Definition 2.12, linear independence of $M$, and $y_1 = 0 \in (C_1)^2$, while
     $\dim_\mathbb{Q}(\mathbb{Q} Y_{11}) = 0 \neq 1$.
- **Counterexamples**: `counterexample_char_two_skewClifford` and
  `counterexample_char_zero_deg_y_skewClifford` (`MatrixCriteria.lean`).
- **Repaired theorems**: `linearIndependent_of_finrank_span_Y` (unconditional `(ii) → (iii)`),
  `y_mem_degOneSq_of_linearIndependent` (unconditional `(iii) → (i)`), and
  `tfae_skewClifford_independent` (full three-way equivalence under `[NeZero (2 : k)]`,
  `LinearIndependent k y`, and disjointness of strict upper-triangular products from
  `span (range y)`) in `MatrixCriteria.lean`.

---

### 4. Smoothness Criteria and Calculus Construction in Section 3 (Theorem 3.1 and Corollary 3.2, `main.tex`, lines 544–721)

- **Compiled source claims**:
  - Theorem 3.1 (`main.tex`, lines 544–549) states that if a graded skew Clifford algebra $C$
    satisfies the conditions of Lemma 2.14 and $(M_l)_{ij} = 0$ or $\mu_{lk}^2 = \mu_{ki}\mu_{jk}$
    for $1 \le k, l \le n$ and $1 \le i < j \le n$, then $C$ is differentially smooth.
  - Corollary 3.2 (`main.tex`, lines 717–718) states that if a graded Clifford algebra $C$
    satisfies the conditions of Lemma 2.14, then $C$ is differentially smooth.
  - In the proof of Theorem 3.1 (`main.tex`, lines 551–655), equations (3.1)–(3.5)
    derive $(M_l)_{ij} = 0 \lor \mu_{lk}^2 = \mu_{ki}\mu_{jk}$
    for extending $\nu_{x_k}$, and equations (3.6)–(3.7) (`main.tex`, lines 613–621)
    set $x_i\,dx_i = -(dx_i) x_i$ and conclude at lines 648–652 that
    $\partial_{x_1}(x_1^2) = x_1$ and $\ker(d|_C) = \Bbbk$ (connectedness).
- **Discrepancies**:
  1. **Positive characteristic**: Over $\mathbb{F}_3$ ($\mathrm{char}(\mathbb{F}_3) = 3 \neq 2$) at
     $n = 1$ with $M_1 = [2]$, the universal graded Clifford algebra
     `GradedCliffordAlgebra (ZMod 3) (diagTwoMatrix (ZMod 3))` satisfies Definition 2.9,
     Definition 2.12, all three conditions of Lemma 2.14, $\mathrm{GKdim} = 1$, and both matrix
     conditions, yet is isomorphic to $(\mathbb{Z}/3\mathbb{Z})[X]$ and is not differentially
     smooth.
  2. **Proper graded quotients in characteristic zero**: Over $\mathbb{C}$ at $n = 2$ with
     $M_1 = \mathrm{diag}(2, 0)$ and $M_2 = \mathrm{diag}(0, 2)$, the coordinate-cross quotient
     $C = \mathbb{C}[x_1, x_2] / \langle x_1 x_2 \rangle$ with $y_l = x_l^2$ satisfies
     Definition 2.9, Definition 2.12, all three conditions of Lemma 2.14, linear independence of
     $y$, disjointness of upper-triangular products, and both matrix conditions, yet has
     $\mathrm{GKdim}_\mathbb{C}(C) = 1 \neq 2$ and is not differentially smooth.
  3. **Generator-scaling index transposition (equations (3.4)–(3.5))**: Scaling
     $x_r \mapsto -\mu_{rk} x_r$ transforms $x_i x_j + \mu_{ij} x_j x_i - \sum_l (M_l)_{ij} x_l^2$
     ($i < j$) with coefficient discrepancy $(M_l)_{ij}(\mu_{ik}\mu_{jk} - \mu_{lk}^2) = 0$, giving
     $(M_l)_{ij} = 0 \lor \mu_{lk}^2 = \mu_{ik}\mu_{jk}$ (`SatisfiesTrueAutCond`) rather than
     $\mu_{lk}^2 = \mu_{ki}\mu_{jk}$ (`SatisfiesRubianoMatrixCond`), and assumes $y_l = x_l^2$.
  4. **Connectedness vs. diagonal commutation in equation (3.7)**: In any differential calculus
     where $x_i\,dx_i = -(dx_i) x_i$, the Leibniz rule gives
     $d(x_i^2) = (dx_i) x_i + x_i(dx_i) = 0$, so $\ker(d|_C)$ contains $x_i^2$ and the calculus is
     never connected when $x_i^2 \notin \Bbbk \cdot 1$. Restoring connectedness via
     $x_i\,dx_i = (dx_i) x_i$ (`twistedExteriorCalculus` in characteristic zero) gives
     $d(x_i x_j + \mu_{ij} x_j x_i) = 0$ ($i \neq j$) and $d(x_l^2) = 2 (dx_l) x_l$, so
     $d\bigl(\sum_l (M_l)_{ij} x_l^2\bigr) = 0$ for all $i < j$ holds (for $\mu$-symmetric $M_l$ in
     characteristic $\neq 2$) if and only if every $M_l$ is diagonal.
- **Counterexamples and obstruction theorems**:
  `counterexample_theo1_cor32_pos_char`, `counterexample_theo1_cor32_char_zero_quotient`,
  `scalingRelCoeff_eq_zero_iff_satisfiesTrueAutCond`, `diff_sq_eq_zero_of_anticomm_dx`,
  `not_isConnected_of_anticomm_dx`, `not_isConnected_quantumAffineSpace_of_anticomm_dx`,
  `exteriorDiff_sum_sq_eq_zero_iff_isDiag`, and
  `exteriorDiff_skewCliffordRel_eq_zero_iff_isDiag` (`SmoothnessCriteria.lean`), together with
  `not_satisfiesTrueAutCond_example41` (`MatrixCriteria.lean`).
- **Repaired theorems**:
  - `isDifferentiallySmooth_of_isGradedSkewCliffordAlgebra_isDiag`,
    `isDifferentiallySmooth_of_isGradedSkewCliffordAlgebra_finrank_Y`, and
    `isDifferentiallySmooth_of_isGradedSkewCliffordAlgebra_degOneSq` (`SmoothnessCriteria.lean`):
    over `[Field k] [CharZero k]`, every nontrivial $n$-generator graded skew Clifford algebra of
    Gelfand–Kirillov dimension $n$ with diagonal defining matrices $M_l$ satisfying the
    corresponding condition of Lemma 2.14 is isomorphic to
    `QuantumAffineSpace (cliffordToQuantumParam μ)` (`diagSkewCliffordAlgEquiv`) and is
    differentially smooth.
  - `isDifferentiallySmooth_diagGradedCliffordAlgebra`,
    `isDifferentiallySmooth_congruenceDiag_gradedCliffordAlgebra`, and
    `isDifferentiallySmooth_of_isGradedCliffordAlgebra_isDiag` (`SmoothnessCriteria.lean`):
    over `[Field k] [CharZero k]`, every universal `GradedCliffordAlgebra k M` whose linearly
    independent defining matrices are diagonal—or simultaneously diagonalizable by congruence under
    $\mathrm{GL}_n(k)$ (such as Example 2.10 for every $\lambda \in k$,
    `isDifferentiallySmooth_example210`)—has Gelfand–Kirillov dimension $n$ and is differentially
    smooth.

---

### 5. Parameter Conditions and Rank Collapse in Section 4 Examples (`main.tex`, lines 727–907)

- **First four-generator family (`main.tex`, lines 727–781)**: The source allows $j = \pm i$ and
  $\gamma \in \Bbbk^*$. On the branch $j = i$ with $\gamma \neq 0$ and $\mathrm{char}(\Bbbk) \neq 2$,
  $(M_1)_{24} = \gamma \neq 0$ while $\mu_{13}^2 = (-1)^2 = 1 \neq \mu_{32}\mu_{43} = (-i)(-i) = -1$,
  so the printed condition fails (`not_satisfiesRubianoMatrixCond_example41_pos`,
  `not_satisfiesRubianoMatrixCond_example41_complex`), while on $j = -i$ it holds
  (`satisfiesRubianoMatrixCond_example41_neg`). On both branches $j = \pm i$ with $\gamma \neq 0$,
  the relation-preservation condition `SatisfiesTrueAutCond` fails at $(l, k, i, j) = (1, 1, 2, 4)$
  (`not_satisfiesTrueAutCond_example41`). Moreover, combining the printed relations with the
  defining matrix relations in characteristic $\neq 2$ forces $x_r^2 = 0$ and $y_l = 0$ for all
  $1 \le r, l \le 4$ (`example41_collapse_of_printed_and_matrix`), and `example41M` is neither
  congruence-diagonalizable (`example41_not_congruenceDiag`) nor compatible with the twisted
  exterior differential (`example41_exteriorDiff_obstruction`).
- **Second four-generator family (`main.tex`, lines 784–844)**: The source imposes
  $\alpha_2(\alpha_2 - 1) = 0$ and
  $(\alpha_1^2 + \alpha_2^2 \beta_1)(\beta_1^2 + \beta_2^2 \alpha_1) \neq 0$. Over any field of
  characteristic $\neq 2$, both `SatisfiesRubianoMatrixCond` and `SatisfiesTrueAutCond` hold if and
  only if $\alpha_2 = 0 \land \beta_2 = 0$ (`satisfiesRubianoMatrixCond_example42_iff`,
  `satisfiesTrueAutCond_example42_iff`); in particular, $(\alpha_1, \beta_1, \alpha_2, \beta_2) =
  (1, 1, 0, 1)$ over $\mathbb{Q}$ satisfies all printed parameter constraints while failing the
  matrix condition (`example42_rat_counterexample`). Moreover, combining the printed relations with
  the matrix relations when $\alpha_1, \beta_1 \neq 0$ forces $y_4 = y_2$ and
  $y_1 = \alpha_1 y_3 + \beta_1 y_2$, so $y_1, \dotsc, y_4$ are linearly dependent and the
  $Y$-span has dimension $\le 2$ (`example42_y_dependent_and_finrank_le_two`), while `example42M`
  is never congruence-diagonalizable (`example42_not_congruenceDiag`) or compatible with the
  twisted exterior differential (`example42_exteriorDiff_obstruction`).
- **Third four-generator family (`main.tex`, lines 847–907)**: The displayed matrix $M_3$ is
  identically zero (`example43M_two_eq_zero`), so $M_1, M_2, M_3, M_4$ are never linearly
  independent (`not_linearIndependent_example43M`), and Lemma 2.14(iii) is not satisfied
  (`example43_finrank_Y_le_three`). Combining the printed relations with the matrix relations in
  characteristic $\neq 2$ further forces $x_1^2 = x_3^2 = 0$, $y_1 = 0$, $y_2 = y_4$, and
  $Y$-span dimension $\le 1$ (`example43_collapse_of_printed_and_matrix`), while `example43M`
  fails congruence diagonalizability (`example43_not_congruenceDiag`) and twisted exterior
  differential compatibility (`example43_exteriorDiff_obstruction`). In addition, for
  $\mu_{14}^2 = 1$ in characteristic $\neq 2$, the printed matrix condition holds on the $+$ branch
  of $\mu_{13} = \pm \mu_{14}$ and fails on the $-$ branch
  (`satisfiesRubianoMatrixCond_example43_iff`, `not_satisfiesRubianoMatrixCond_example43_neg`).
