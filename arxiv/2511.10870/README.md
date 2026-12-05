# Minimal simplicial spherical mappings with a given degree

Lean 4 formalization of Ksenia Apolonskaya and Oleg R. Musin, *Minimal simplicial spherical
mappings with a given degree* (`arXiv:2511.10870`, `2026-01-18` revision,
`Lambda_nd4.tex`).

## Formalization Notes

Compiled source checked: `Lambda_nd4.tex` (`arXiv:2511.10870`, `2026-01-18` revision).

### 1. Theorem 1 and Introductory Linear Bound (`Lambda_nd4.tex`, Section 1, lines 120 and 127–130) — implicit nonnegativity `0 ≤ d`

- **Source statements**: After defining $\lambda(n, d)$ for "any integer $d$" (Section 1, line 94) and recording the symmetry $\lambda(n, -d) = \lambda(n, d)$ (line 112), Section 1 states the cited upper bound
  $$\lambda(n, d) \le d + n + 3, \quad d \le n \qquad \text{(line 120)}$$
  and Theorem 1 (lines 127–130)
  $$\lambda(n, d) \le \frac{n + 2}{n} d + (2n + 2)$$
  without writing $d \ge 0$ (or $|d|$ on the right-hand side), whereas the proof of Theorem 1 in Section 2.2 (line 230) explicitly writes $d = kn + l$ with $k \in \mathbb{Z}_{\ge 0}$ and $0 \le l < n$.
- **Note**: Because $\lambda(n, d) = \lambda(n, -d) \ge n + 2 > 0$ for all $n \ge 1$ and $d \in \mathbb{Z}$, both right-hand sides fail when $d$ is a sufficiently negative integer: for instance, in dimension $n = 3$ at $d = -4$ (satisfying $n \ge 3$ and $d \le n$), $\lambda(3, -4) = \lambda(3, 4) = 10$, whereas $-4 + 3 + 3 = 2 < 10$ and $\frac{3 + 2}{3}(-4) + (2 \cdot 3 + 2) = \frac{4}{3} < 10$.
- **Lean counterexamples**: `Papers.arxiv_2511_10870.not_lambda_le_linear_bound_neg` and `Papers.arxiv_2511_10870.not_lambda_le_add_add_three_neg` in `Papers/arxiv_2511_10870/MainResults.lean`.
- **Sharp amended statements**: `Papers.arxiv_2511_10870.lambda_le_linear_bound` (for $0 \le d$) and `Papers.arxiv_2511_10870.lambda_le_linear_bound_abs` (replacing $d$ by $|d|$ for all $d \in \mathbb{Z}$), together with `Papers.arxiv_2511_10870.lambda_le_add_add_three` (for $0 \le d \le n$) and `Papers.arxiv_2511_10870.lambda_le_natAbs_add_add_three` (for $|d| \le n$).

## Source & Attribution

- **Title**: *Minimal simplicial spherical mappings with a given degree*
- **Author(s)**: Ksenia Apolonskaya, Oleg R. Musin
- **Copyright**: Copyright © 2026 Ksenia Apolonskaya, Oleg R. Musin (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2511.10870 (`arXiv:2511.10870`, `2026-01-18` revision); arXiv math.CO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All formalizable definitions, simplicial degree foundations, low-dimensional exact formulas,
auxiliary lemmas (Lemmas 1–4), and main theorems (Theorems 1–3, together with the cited bounds
$\lambda(1, d) = 3|d|$ for $d \neq 0$, Madahar–Sarkaria $\lambda(2, d) = 2|d| + 2$ for $|d| \ge 3$,
and Basak–Gupta–Trivedi $\lambda(n, d) \le d + n + 3$ for $0 \le d \le n$) are proved **under standard
Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`, zero
custom axioms, and zero imported megatheorems.

### Formalized Scope and Boundary Clarifications

- **Model of triangulations and degree**: Combinatorial $n$-spheres $K$ are modeled via
  `PreAbstractSimplicialComplex.IsCombinatorialSphere n` (`AbstractSimplicialComplex` realizations
  homeomorphic to $S^n$). Note that `IsCombinatorialSphere n` restricts to PL/combinatorial
  spheres (excluding non-PL topological triangulations of $S^n$ for $n \ge 5$, consistent with
  Lemma 2's vertex-link argument, which requires vertex links to be $(n - 1)$-spheres). A vertex
  coloring $L : V(K) \to \mathrm{Fin}\,(n + 2)$ induces a continuous sphere map
  `inducedSphereMap hK e L : C(S^n, S^n)` via the piecewise-linear realization map
  $K \to \partial \Delta^{n+1}$, and $\lambda(n, d)$ (`lambda n d`) is the minimal vertex count
  `sInf (AchievableVertexCounts n d)`, proved nonempty for every $n \ge 1$ and $d \in \mathbb{Z}$
  (`achievableVertexCounts_nonempty`).
- **Open problem**: The asymptotic exponent problem $\omega$ ($\limsup_{d \to \infty} \lambda(n, d)/d^\omega < \infty$) stated as an open research question in Section 1 is out of scope for formalization.
- **Sign convention in Theorem 1 and line 120**: After defining $\lambda(n, d)$ for any integer
  $d \in \mathbb{Z}$ (line 94) and noting $\lambda(n, -d) = \lambda(n, d)$ (line 112), Section 1
  line 120 ($\lambda(n, d) \le d + n + 3$) and Theorem 1 ($\lambda(n, d) \le \frac{n+2}{n}d + (2n+2)$)
  leave $d \ge 0$ (or $|d|$) implicit. Both are formalized for $0 \le d$ (`lambda_le_add_add_three`,
  `lambda_le_linear_bound`) and unconditionally for all $d \in \mathbb{Z}$ via $|d|$
  (`lambda_le_natAbs_add_add_three`, `lambda_le_linear_bound_abs`), with explicit counterexamples at
  $n = 3, d = -4$ (`not_lambda_le_add_add_three_neg`, `not_lambda_le_linear_bound_neg`); see
  `## Formalization Notes`.
- **Standing dimension bounds**: Positive sphere dimension $1 \le n$ is made explicit on spherical
  constructions and dimension-changing bounds (`lambda_succ_le`, `lambda_pred_add_one_le`), and
  $1 \le d$ is made explicit whenever $\lambda(d - 1, d)$ appears (`lambda_sub_one_add_le`,
  `lambda_eq_add_lambda_sub_one`), so $d - 1 \ge 0$ is a valid sphere dimension.

## Architecture & Source Mapping

| Source Location (`Lambda_nd4.tex`) | Mathematical Content | Lean Module & Declarations |
|---|---|---|
| Umbrella export | Public formalization export | `Papers/arxiv_2511_10870.lean` |
| Section 1 (lines 80–100) | Unconditional homology naturality; sphere orientability and fundamental cycles | `SimplicialNaturality.lean`: `orderedSimplicialHomologyIsoSingularHomology_hom_naturality_any`, `IsSphereTriangulation`, `exists_isFundamentalChain_of_isSphereTriangulation`, `existsUnique_zsmul_of_outBoundary_eq_zero` |
| Section 1, eq. (2), $\lambda(n, d)$ (lines 86–113) | Coloring map $f_L$, eq. (2) signed-preimage degree formula, $\lambda(n, -d) = \lambda(n, d)$, $\lambda(n, 1) = \lambda(n, 0) = n + 2$ | `SimplicialDegree.lean`: `coloringSimplicialMap`, `inducedSphereMap`, `existsUnique_isFundamentalChain_sphereDegree`, `lambda`, `lambda_neg`, `lambda_one`, `lambda_zero`, `surjective_of_sphereDegree_ne_zero` |
| Section 1 (lines 114–115), eq. (2) | General facet bound $(n+2)|d| \le f_n(K)$ and $n = 1$ exact construction $\lambda(1, d) = 3|d|$ | `CircleConstructions.lean`: `mul_natAbs_le_card_cells_of_chainDegree`, `three_mul_natAbs_le_of_one_dim_chainDegree`, `exists_combinatorialSphere_one_dim_int_chainDegree` |
| Section 1 (lines 116–118), Section 2.4 | Madahar–Sarkaria $n = 2$ bound $2|d| + 2 \le m$ and diamond-flip/subdivision construction for $|d| \ge 3$ | `SurfaceConstructions.lean`: `two_mul_natAbs_add_two_le_of_two_dim_chainDegree`, `exists_combinatorialSphere_two_dim_int_chainDegree` |
| Section 2.1, Lemma 4; Section 2.2 (lines 216–296) | Facet stellar subdivision chain/degree calculus; Steps i & ii; all-facet Kleetope construction | `StellarConstructions.lean`: `facetSubdivide`, `facetSubdivideChain`, `map_facetSubdivideChain`, `exists_combinatorialSphere_step_one`, `exists_combinatorialSphere_step_two_iter`, `exists_combinatorialSphere_kleetope` |
| Section 2.1, Lemmas 1, 2, 4 (lines 171–215) | One-point suspension ($n \mapsto n+1$, vertices $+1$) and unique-preimage link reduction ($n \mapsto n-1$, vertices $-1$) | `DimensionMoves.lean`: `onePointSuspension`, `exists_combinatorialSphere_succ_dim_chainDegree`, `exists_combinatorialSphere_pred_dim_of_unique_preimage` |
| Sections 1 & 2 (lines 114–323) | $\lambda(1, d) = 3|d|$, $\lambda(2, d) = 2|d| + 2$, Basak bound, Lemmas 1–4, Theorems 1–3, concrete evaluations | `MainResults.lean`: `lambda_one_dim`, `lambda_one_dim_pos`, `lambda_two_dim`, `lambda_le_add_add_three`, `lambda_succ_le`, `lambda_pred_add_one_le`, `lambda_sub_one_add_le`, `lambda_three_four`, `lambda_le_linear_bound`, `lambda_le_linear_bound_abs`, `lambda_eq_add_lambda_sub_one`, `lambda_eq_add_add_three`, `lambda_deg_two`, `lambda_deg_three`, `lambda_deg_four` |

## Fidelity Table

| Source Statement | Lean Declaration | Exact Hypotheses Match | Conclusion Match | Status | Source Loc (`Lambda_nd4.tex`) | Notes |
|---|---|---|---|---|---|---|
| Eq. (2) degree formula | `existsUnique_isFundamentalChain_sphereDegree`, `sum_preimageCellSign_eq_of_isFundamentalChain` | Yes ($1 \le n$) | Yes | Proved | Sec. 1, ll. 86–89 | Equates topological `sphereDegree` and signed preimage sum |
| $\lambda(n, -d) = \lambda(n, d)$, $\lambda(n, 1) = n + 2$ | `lambda_neg`, `lambda_one`, `lambda_zero` | Yes | Yes | Proved | Sec. 1, l. 112 | Also proves $\lambda(n, 0) = n + 2$ |
| $\lambda(1, d) = 3d$ ($d > 0$) | `lambda_one_dim_pos`, `lambda_one_dim` | Yes | Yes | Proved | Sec. 1, l. 114 | Also proved for all $d \neq 0$ as $3|d|$ |
| Madahar–Sarkaria $\lambda(2, d) = 2|d| + 2$ ($|d| \ge 3$) | `lambda_two_dim`, `lambda_two_dim_nat` | Yes | Yes | Proved | Sec. 1, ll. 116–118 | Full proof via Euler–handshaking + Kleetope/diamond flip |
| Basak bound $\lambda(n, d) \le d + n + 3$ ($d \le n$) | `lambda_le_add_add_three`, `lambda_le_natAbs_add_add_three` | Scoped ($0 \le d \le n$ / $|d| \le n$) | Yes | Proved | Sec. 1, l. 120 | Counterexample for $d < 0$: `not_lambda_le_add_add_three_neg` |
| Theorem 1: $\lambda(n, d) \le \frac{n+2}{n}d + (2n+2)$ | `lambda_le_linear_bound`, `lambda_le_linear_bound_abs` | Scoped ($0 \le d$ / $|d|$) | Yes | Proved | Sec. 1, Thm. 1, ll. 127–130 | Counterexample for $d < 0$: `not_lambda_le_linear_bound_neg` |
| Theorem 2: $\lambda(n, d) = n + \lambda(d-1, d) - d + 1$ ($n \ge d$) | `lambda_eq_add_lambda_sub_one_of_le`, `lambda_eq_add_lambda_sub_one` | Yes ($1 \le d$, $d \le n$ or $d - 1 \le n$) | Yes | Proved | Sec. 1, Thm. 2, ll. 139–145 | Extends cleanly down to $n \ge d - 1$ and $d \ge 1$ |
| Theorem 3: $\lambda(n, d) = n + d + 3$ ($n \ge d - 1$, $d \in \{2, 3, 4\}$) | `lambda_eq_add_add_three`, `lambda_deg_two`, `lambda_deg_three`, `lambda_deg_four` | Yes | Yes | Proved | Sec. 1, Thm. 3, ll. 148–151, 319–321 | Exact `ℤ` and `ℕ` forms for $d = 2, 3, 4$ |
| Lemma 1: $\lambda(n+1, d) \le \lambda(n, d) + 1$ | `lambda_succ_le` | Yes ($1 \le n$) | Yes | Proved | Sec. 2.1, Lem. 1, ll. 171–180 | Via `onePointSuspension` |
| Lemma 2: $\lambda(n, d) \le 2n+3 \implies \lambda(n, d) \ge \lambda(n-1, d)+1$ | `lambda_pred_add_one_le` | Yes ($1 \le n$) | Yes | Proved | Sec. 2.1, Lem. 2, ll. 190–196 | Via unique-preimage link reduction + $n = 1$ base case |
| Lemma 3: $n \ge d-1 \implies \lambda(n, d) \ge \lambda(d-1, d) + n - d + 1$ | `lambda_sub_one_add_le` | Yes ($1 \le d$, $d - 1 \le n$) | Yes | Proved | Sec. 2.1, Lem. 3, ll. 198–204 | Induction using `lambda_le_add_add_three_nat` and `lambda_pred_add_one_le` |
| Lemma 4: $\lambda(3, 4) = 10$ | `lambda_three_four` | Yes | Yes | Proved | Sec. 2.1, Lem. 4, ll. 206–221 | Lower bound from `lambda_two_dim`, upper bound from Kleetope |
