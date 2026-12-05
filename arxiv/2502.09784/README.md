# On the Constructive Theory of Jordan Curves (`arXiv:2502.09784v1`)

## Formalization Notes

The notes below record statement discrepancies in Douglas S. Bridges, *On the Constructive Theory of Jordan Curves* (`arXiv:2502.09784v1`, dated 14 February 2025; `main.tex`), together with compiling counterexamples on smooth unit circles in [`Papers/arxiv-2502.09784/Errata.lean`](Papers/arxiv_2502_09784/Errata.lean) and amended theorems in the formalization.

### 1. Parity of line crossings in Corollary 40

- **Source location**: `main.tex` (`arXiv:2502.09784v1`), Section 4, Corollary 40, lines 2200–2225.
- **Note**: For $0 = \lambda_0 < \lambda_1 < \dots < \lambda_N$ with $N \ge 2$ and $\zeta_k = \zeta_0 + \lambda_k \mathbf{v}$, the curve is crossed transversely $N - 1$ times at $\zeta_1, \dots, \zeta_{N-1}$, so each crossing toggles $\mathsf{ind}(\cdot;\gamma)$ between $0$ and $1$. The corollary concludes $\mathsf{ind}(\zeta_N;\gamma) = \mathsf{ind}(\zeta_0;\gamma)$ if $N$ is even and $\mathsf{ind}(\zeta_N;\gamma) = 1 - \mathsf{ind}(\zeta_0;\gamma)$ if $N$ is odd, reversing the parity of $N$ versus $N - 1$.
- **Counterexample**: [`counterexample_aug08c1_even_N_flips_index`](Papers/arxiv_2502_09784/Errata.lean#L202) instantiates $\gamma(t) = \exp(t i)$ on $[0, 2\pi]$, $\mathbf{v} = 1$, $\zeta_0 = -2$, $N = 2$ (even), and $\lambda = (0, 1, 2)$, giving a single transverse crossing at $\zeta_1 = -1$ and $\zeta_2 = 0$, where $\mathsf{ind}(0;\gamma) = 1 \ne 0 = \mathsf{ind}(-2;\gamma)$.
- **Formalized statement**: [`IsParamJordanCurve.jordanCurveIndex_line_crossings`](Papers/arxiv_2502_09784/CurveCrossing.lean#L964) proves that $\mathsf{ind}(\zeta_N;\gamma) = \mathsf{ind}(\zeta_0;\gamma)$ when $N$ is odd ($N - 1$ crossings is even) and $\mathsf{ind}(\zeta_N;\gamma) = 1 - \mathsf{ind}(\zeta_0;\gamma)$ when $N$ is even ($N - 1$ crossings is odd).

### 2. Missing orientation hypothesis in Proposition 51

- **Source location**: `main.tex` (`arXiv:2502.09784v1`), Section 5, Proposition 51, lines 2667–2671 (and lines 2683–2686 of its proof).
- **Note**: Proposition 51 states $\mathsf{j}(\gamma, \zeta) = \mathsf{ind}(\zeta;\gamma)$ for every piecewise smooth Jordan curve $\gamma$ avoiding $\zeta$, without requiring positive (counterclockwise) orientation of $\gamma$. Because $\mathsf{ind}(\zeta;\gamma) \in \{0, 1\}$ is invariant under orientation reversal while the winding number $\mathsf{j}(\gamma, \zeta)$ changes sign, the identity fails on negatively oriented Jordan curves when $\zeta \in \mathsf{in}(\gamma)$. In the proof (lines 2678–2686), after rotating so $\operatorname{Im}\gamma'(t_0) = 0$, the argument assumes without loss of generality that $(\zeta_0, \zeta_0 - i\delta] \subset \mathsf{in}(\gamma)$ while orienting the local comparison circle $\sigma$ clockwise; choosing which normal side lies in $\mathsf{in}(\gamma)$ fixes the orientation of $\gamma$ relative to $\gamma'(t_0)$.
- **Counterexample**: [`counterexample_oct25p1_clockwise_circle`](Papers/arxiv_2502_09784/Errata.lean#L118) instantiates the smooth clockwise unit circle `unitCircleNeg(t) = exp (-t * I)` on $[0, 2\pi]$ at $\zeta = 0 \in \mathsf{in}(\gamma)$, establishing $\mathsf{ind}(0; \gamma) = 1$ while $\mathsf{j}(\gamma, 0) = -1 \ne 1$.
- **Amended statements**: In `Papers/arxiv-2502.09784/WindingAndIndex.lean`:
  - [`IsParamJordanCurve.windingNumber_eq_jordanSign_mul_jordanCurveIndex`](Papers/arxiv_2502_09784/WindingAndIndex.lean#L455): proves $\mathsf{j}(\gamma, \zeta) = \mathrm{jordanSign}(\gamma) \cdot \mathsf{ind}(\zeta;\gamma)$ with $\mathrm{jordanSign}(\gamma) \in \{1, -1\}$.
  - [`IsParamJordanCurve.norm_windingNumber_eq_jordanCurveIndex`](Papers/arxiv_2502_09784/WindingAndIndex.lean#L488): proves $|\mathsf{j}(\gamma, \zeta)| = \mathsf{ind}(\zeta;\gamma)$ independently of orientation.
  - [`IsParamJordanCurve.windingNumber_eq_jordanCurveIndex_of_jordanSign_eq_one`](Papers/arxiv_2502_09784/WindingAndIndex.lean#L502) and [`IsParamJordanCurve.windingNumber_eq_jordanCurveIndex_of_inward_normal`](Papers/arxiv_2502_09784/WindingAndIndex.lean#L571): prove $\mathsf{j}(\gamma, \zeta) = \mathsf{ind}(\zeta;\gamma)$ under positive orientation (equivalently, when the left-hand normal ray $\gamma(t_0) + s i \gamma'(t_0)$ enters $\mathsf{in}(\gamma)$ for small $s > 0$; both hypotheses are jointly attested on `unitCirclePos` in [`witness_oct25p1_positive_unitCircle`](Papers/arxiv_2502_09784/Errata.lean#L305)).
  - [`IsParamJordanCurve.windingNumber_eq_neg_jordanCurveIndex_of_jordanSign_eq_neg_one`](Papers/arxiv_2502_09784/WindingAndIndex.lean#L513) and [`IsParamJordanCurve.windingNumber_eq_neg_jordanCurveIndex_of_outward_normal`](Papers/arxiv_2502_09784/WindingAndIndex.lean#L585): prove $\mathsf{j}(\gamma, \zeta) = -\mathsf{ind}(\zeta;\gamma)$ when $\gamma$ is negatively oriented.

### 3. Parameter domain typo in Lemma 44

- **Source location**: `main.tex` (`arXiv:2502.09784v1`), Section 5, Lemma 44, lines 2416–2449 (line 2421).
- **Note**: The statement of Lemma 44 prints the parameter range as $t \in (0, 1)$ instead of $t \in (a, b)$, whereas $\gamma$ is defined on $[a, b]$ and the paper's own proof (line 2432) uses $t \in (a, b)$.
- **Formalized statement**: [`IsParamJordanCurve.exists_proper_triangle_and_acuteAngle_lt`](Papers/arxiv_2502_09784/WindingAndIndex.lean) formalizes the lemma on the intended parameter domain $t \in (a, b)$.

## Source & Attribution

- **Title**: *On the Constructive Theory of Jordan Curves*
- **Author(s)**: Douglas S. Bridges
- **Copyright**: Copyright © Douglas S. Bridges, 14 February 2025
- **Source**: https://arxiv.org/abs/2502.09784 (`arXiv:2502.09784v1`, submitted 13 February 2025); arXiv math.LO (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization (`Papers.arxiv_2502_09784`) covers the compiled text of Douglas S. Bridges, *On the Constructive Theory of Jordan Curves* (`arXiv:2502.09784v1`, dated 14 February 2025, `main.tex`), inside `namespace Papers.arxiv_2502_09784`.

- **Constructive vs. classical logic**: While the source paper works within Bishop-style constructive analysis (**BISH**), this formalization works in classical Lean 4 (using `TauCeti`'s classical Jordan Curve Theorem and contour winding number APIs together with classical compactness and `Real.sqrt`/metric infima where appropriate), while faithfully formalizing all 51 compiled lemmas, propositions, corollaries, and theorems and their geometric/analytic constructions.
- **Canonical shared carriers**: Jordan curves, inside/outside components, piecewise $C^1$ regularity, polygonal chains, winding numbers, and orientation signs are modeled on canonical upstream types (`TauCeti.IsJordanCurve`, `TauCeti.jordanInside`, `TauCeti.jordanOutside`, `TauCeti.IsPiecewiseC1On`, `TauCeti.IsPolygonalOnInterval`, `TauCeti.Contour.windingNumber`, and `TauCeti.Contour.jordanSign`) alongside Mathlib Euclidean segments, metric complements, inner-product angles, and contour integrals.
- **Statement discrepancies**: Two results in the source preprint contain parity or orientation discrepancies documented with compiling counterexamples on smooth unit circles in `## Formalization Notes` and `Papers/arxiv-2502.09784/Errata.lean`, and one lemma contains a parameter-domain typo:
  1. **Corollary 40** (`main.tex`, lines 2200–2225): the printed even/odd parity in `N` (corresponding to `N - 1` crossings) is reversed; `IsParamJordanCurve.jordanCurveIndex_line_crossings` proves the corrected parity (`Odd N` preserves index, `Even N` flips it to `1 - ind(ζ₀; γ)`).
  2. **Proposition 51** (`main.tex`, lines 2667–2671): `j(γ, ζ) = ind(ζ; γ)` requires positive (counterclockwise) orientation of `γ`; `WindingAndIndex.lean` proves the general signed identity `windingNumber = jordanSign * ind`, the orientation-independent norm identity `‖windingNumber‖ = ind`, and both the positively oriented (global `jordanSign = 1` and local inward-normal) and negatively oriented (global `jordanSign = -1` and local outward-normal) versions.
  3. **Lemma 44** (`main.tex`, line 2421): the printed parameter domain `(0, 1)` is a typo for `(a, b)` (matching the source proof at line 2432); `IsParamJordanCurve.exists_proper_triangle_and_acuteAngle_lt` states the result on `(a, b)`.

## Module Inventory

| Module | Source Section / Labels | Main Contents |
|:--- |:--- |:--- |
| `Papers/arxiv-2502.09784.lean` | Umbrella export | Re-exports all modules of `Papers.arxiv_2502_09784`. |
| `MetricComplements.lean` | §2 (`nov12l-1`, Bishop's Lemma) | Half-open/open segments, `IsLocated`, `WellContained`, `metricCompl`, Bishop's Lemma, compact subintervals. |
| `PlanarLines.lean` | §2, §4 (`jan01l1`, `dec27l1`, `dec27p1`) | Planar lines `lineThrough`, projections `lineProj`, unique intersection, opposite sides, open half-planes. |
| `AcuteAngles.lean` | §2, §4 | Acute angles between vectors and lines, triangle inequality, characterization of unique line intersection. |
| `BishopCalculus.lean` | §2 (`no1`) | Uniform continuity and continuous differentiability on compact subsets, `ContDiffOn ℝ 1` bridge. |
| `Paths.lean` | §2 | Parameterized, closed, differentiable, piecewise differentiable, polygonal, and piecewise smooth paths, `pathSum`, `pathCarrier`. |
| `ParamJordanCurves.lean` | §2 (`jun10p3`) | Monotone interval homeomorphisms, equivalent paths, `SatisfiesJ1`, `SatisfiesJ2`, `IsParamJordanCurve`, `TauCeti.IsJordanCurve` bridge. |
| `MetricEmbeddings.lean` | §2 (`dec23p1`, `nov25l1`) | Inverse uniform continuity on totally bounded spaces, dense extensions, Berg Jordan curve embeddings. |
| `J1J2Characterization.lean` | §2 (`jun12p1`, `jan30p1`, `dec23p2`, `nov22p2`, `nov18l1`, `dec20c1`, `jul30c1`) | Pointwise/uniform continuity on `[a, b]`, `J1`/`J2` equivalences, slit logarithm, unit circle chords. |
| `BergEquivalence.lean` | §2 (`nov18l2`, `dec21p1`, `dec21p2`, `nov26p1`, `nov18t1`) | Unit circular path `υ`, circle lifts, equivalence `paramJordanEquivBerg` between parameterized and Berg Jordan curves. |
| `OpenConnectedness.lean` | §2 (`jun06p1`) | Locally compact sets, open-set calculus, `BoundedAwayFrom`, polygonal paths in open sets, homotopies, connectedness. |
| `JordanIndex.lean` | §3 (`oct15p1`, `dec02c1`, `dec02c2`, `mar7p1`, `mar6p2`, `aug02c1`, `oct29p1`, `mar6l3`) | `jordanCurveIndex`, `curveIn`, `curveOut`, Constructive JCT, openness, boundary, and topological separation properties. |
| `BordersAndLinks.lean` | §3 (`nov02p2`, `aug16l1`, `aug16p2`) | `IsBorder`, extended max/min modulus, curve links (`IsCurveLink`), tangent and normal lines `tangentLineAt*`/`normalLineAt*`. |
| `Cones.lean` | §4 (`nov04l1`, `feb01l1`, `may23l2`, `feb12l1`) | Closed cones, symmetric axis-angle cones (`axisCone`), local path/cone lemmas. |
| `CurveCrossing.lean` | §4 (`jun04p1`, `jan24c1`, `feb11c1`, `aug09c1`, `aug08c1`) | Local cone/line crossing, normal well-containedness, open-chord index constancy, repaired crossing-parity law. |
| `ContourEstimates.lean` | §5 (`oct30l1`, `jul28l1`, `jan09l1`, `jan09l2`, `oct31p1`, `oct31l2`, `jan06l1`, `feb06l1`) | `contourIntegral`, `TauCeti.Contour.windingNumber` bridge, segment/angle estimates, outer vanishing. |
| `WindingAndIndex.lean` | §5 (`oct26l1`, `oct26l2`, `oct25p1`) | Normal separation, proper-triangle acute angle bound, general signed/norm/oriented winding-index equivalences. |
| `Errata.lean` | §4–§5 verification | Compiling counterexamples on smooth unit circles for `aug08c1` and `oct25p1`, plus intended-domain positive witness. |
