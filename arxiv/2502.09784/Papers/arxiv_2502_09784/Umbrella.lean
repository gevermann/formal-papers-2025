module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Douglas S. Bridges,
"On the Constructive Theory of Jordan Curves", arXiv:2502.09784 (v1),
https://arxiv.org/abs/2502.09784. Original paper copyright (c) 14 February 2025
Douglas S. Bridges, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (Section 5 of CC BY 4.0; see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import Papers.arxiv_2502_09784.AcuteAngles
public import Papers.arxiv_2502_09784.BergEquivalence
public import Papers.arxiv_2502_09784.BishopCalculus
public import Papers.arxiv_2502_09784.BordersAndLinks
public import Papers.arxiv_2502_09784.Cones
public import Papers.arxiv_2502_09784.ContourEstimates
public import Papers.arxiv_2502_09784.CurveCrossing
public import Papers.arxiv_2502_09784.Errata
public import Papers.arxiv_2502_09784.J1J2Characterization
public import Papers.arxiv_2502_09784.JordanIndex
public import Papers.arxiv_2502_09784.MetricComplements
public import Papers.arxiv_2502_09784.MetricEmbeddings
public import Papers.arxiv_2502_09784.OpenConnectedness
public import Papers.arxiv_2502_09784.ParamJordanCurves
public import Papers.arxiv_2502_09784.Paths
public import Papers.arxiv_2502_09784.PlanarLines
public import Papers.arxiv_2502_09784.WindingAndIndex

/-!
# On the Constructive Theory of Jordan Curves (`arXiv:2502.09784v1`)

Formalization in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) of
Douglas S. Bridges, *On the Constructive Theory of Jordan Curves* (`arXiv:2502.09784v1`,
https://arxiv.org/abs/2502.09784; `main.tex`), stated on canonical
`Mathlib`, `TauCeti`, and `PaperLib` carriers inside `namespace Papers.«arxiv-2502.09784»`.

While Bridges works in Bishop-style constructive analysis, the Lean formalization establishes all
51 compiled lemmas, propositions, corollaries, and theorems in classical Lean 4 (two results with
sign/parity discrepancies in the source are proved in their repaired forms alongside compiling
counterexamples in `Errata`).

## Module overview

- `MetricComplements`: planar segments (`iocSegment`, `icoSegment`), `IsLocated`, `WellContained`,
  `metricCompl`, Bishop's Lemma, and compact subsets of real intervals (`\label{nov12l-1}`).
- `PlanarLines`: `lineThrough`, `lineProj`, `IsLine`, `\label{jan01l1}`, `\label{dec27l1}`,
  `IntersectsUniquelyAt` (`\label{dec27p1}`), `OppositeSidesOfLine`, and open half-planes.
- `AcuteAngles`: `acuteAngle`, `acuteAngleWithLine`, `acuteAngleOfLines`, triangle inequalities, and
  `intersectsUniquelyAt_iff_pos_acuteAngleOfLines`.
- `BishopCalculus`: compact Bishop continuity and differentiability (`\label{no1}`), and bridges to
  `ContDiffOn ℝ 1`.
- `Paths`: parameterized, closed, differentiable, piecewise differentiable, polygonal, and piecewise
  smooth paths, path sums, linear paths, smooth points, and carriers.
- `ParamJordanCurves`: monotone interval homeomorphisms (`\label{jun10p3}`), affine interval
  reparameterization, `AreEquivalentPaths`, `SatisfiesJ1`, `SatisfiesJ2`, `IsParamJordanCurve`, and
  bridge to `TauCeti.IsJordanCurve`.
- `MetricEmbeddings`: inverse uniform continuity (`\label{dec23p1}`), dense extension
  (`\label{nov25l1}`), and Berg Jordan curves (`IsBergJordanCurve`).
- `J1J2Characterization`: pointwise/uniform continuity on `[a, b]` (`\label{jun12p1}`), openness of
  `[a, b]` vs `(a, b)` maps (`\label{jan30p1}`), `\label{dec23p2}`, `\label{nov22p2}`, slit
  logarithm (`\label{nov18l1}`), `\label{dec20c1}`, and `\label{jul30c1}`.
- `BergEquivalence`: unit circular path (`\label{nov18l2}`, `\label{dec21p1}`), composition and
  circle lifting (`\label{dec21p2}`, `\label{nov26p1}`, `\label{nov18t1}`), and the equivalence
  `paramJordanEquivBerg` ($\Phi \leftrightarrow \Psi$).
- `OpenConnectedness`: Bishop local compactness, open-set regularity, `BoundedAwayFrom`, polygonal
  paths in open subsets, `\label{jun06p1}`, homotopies, and connectedness.
- `JordanIndex`: `jordanCurveIndex`, `curveIn`, `curveOut`, Constructive JCT, and Section 3
  propositions `\label{oct15p1}`, `\label{dec02c1}`, `\label{dec02c2}`, `\label{mar7p1}`,
  `\label{mar6p2}`, `\label{aug02c1}`, `\label{oct29p1}`, `\label{mar6l3}`.
- `BordersAndLinks`: `IsBorder`, extended maximum/minimum modulus, `\label{nov02p2}`,
  `\label{aug16l1}`, `\label{aug16p2}`, `IsCurveLink`, `tangentLineAt*`, and `normalLineAt*`.
- `Cones`: closed cones (`\label{nov04l1}`), symmetric axis-angle cones (`axisCone`), and Section 4
  geometric lemmas `\label{feb01l1}`, `\label{may23l2}`, `\label{feb12l1}`.
- `CurveCrossing`: local cone crossing (`\label{jun04p1}`), transverse line crossing
  (`\label{jan24c1}`), normal well-containedness (`\label{feb11c1}`), open-chord constancy
  (`\label{aug09c1}`), and repaired crossing-parity law (`\label{aug08c1}`).
- `ContourEstimates`: `contourIntegral`, `TauCeti.Contour.windingNumber` bridge,
  `\label{oct30l1}`, `\label{jul28l1}`, `\label{jan09l1}`, `\label{jan09l2}`, `\label{oct31p1}`,
  `\label{oct31l2}`, `\label{jan06l1}`, and `\label{feb06l1}`.
- `WindingAndIndex`: normal-line separation (`\label{oct26l1}`), proper-triangle angle bound
  (`\label{oct26l2}`), and general signed/norm/oriented forms of `\label{oct25p1}`.
- `Errata`: compiling counterexamples on smooth unit circles for `\label{oct25p1}` and
  `\label{aug08c1}`, plus an intended-domain witness for positively oriented `\label{oct25p1}`.

## Formalization notes

Two statements in `arXiv:2502.09784v1` have discrepancies documented with compiling
counterexamples in `README.md#formalization-notes` and `Papers/arxiv-2502.09784/Errata.lean`:
- Corollary `\label{aug08c1}` (`main.tex`, lines 2200–2225): reversed even/odd crossing parity for
  `N` (crossing `N - 1` times).
- Proposition `\label{oct25p1}` (`main.tex`, lines 2667–2671): missing positive-orientation
  assumption on `γ`.
-/

public section

namespace Papers.arxiv_2502_09784

end Papers.arxiv_2502_09784
