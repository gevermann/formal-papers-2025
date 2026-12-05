# On Universal-Homogeneous Hyperbolic Graphs and Spaces and Their Isometry Groups

## Formalization Notes

Formalization notes on statement discrepancies observed against the compiled source
`hyperbolicUrysohn.tex` (Katrin Tent, *On universal-homogeneous
hyperbolic graphs and spaces and their isometry groups*, `arXiv:2502.14813`). Each item below has
been checked against a genuine counterexample on the ambient mathematical spaces satisfying all
standing hypotheses of the paper, followed by a proved adjusted formulation. All line numbers refer to
`hyperbolicUrysohn.tex`.

1. **Definition 2.2 / Theorem 2.4 — Countably many automorphism orbits of marked embeddings for infinite structures** (`hyperbolicUrysohn.tex:247-258, 279-289`):
   - *Discrepancy*: Definition 2.2 asks only that $\mathcal{C}$ be a countable (i.e. essentially countable) class of marked structures satisfying `(HP)`, `(JEP)`, and `(AP)`, with no bound on the number of embeddings between members. When structures in $\mathcal{C}$ are allowed to be infinite (which the paper explicitly relies on for Examples 2.3(3) and 3.17(ii)–(iii)), these conditions do not force `IsEssentiallyCountable` / countably many `Aut(B)`-orbits of marked embeddings $A \to B$, and Theorem 2.4 can fail.
   - *Counterexample*: `exists_markedClass_without_countable_emb_no_limit` (`MarkedFraisseSharpness.lean`) constructs an explicit countable-up-to-isomorphism class `sharpClass` of countably infinite marked metric spaces with `Set.univ` distinguished and satisfying `(HP)`, `(JEP)`, and `(AP)` (`sharpClass_essentiallyCountable`, `sharpClass_hasHP`, `sharpClass_hasJEP`, `sharpClass_hasAP`) for which no marked Fraïssé limit exists (universal embedding of finite 1-point extensions would force `Set ℕ` to embed injectively into the countable limit).
   - *Repair*: `IsMarkedFraisse` adds `countable_emb_quot : ∀ A ∈ C, ∀ B ∈ C, Countable (Quotient (MarkedMetricEmb.autSetoid A B))` (`MarkedFraisseBasic.lean`), which holds automatically whenever all members of `C` have finite carriers (`IsMarkedFraisse.of_finite`), suffices for direct-colimit existence of the Fraïssé limit (`IsMarkedFraisse.exists_limit` in `MarkedFraisseLimit.lean`), and carries over cleanly to `IsMarkedDeltaClass.countable_emb` in Theorem 3.14 (`MarkedDeltaClass.lean`).

2. **Examples 2.3(3) — Subtrees of finite diameter in $T_\infty$ vs. finite subtrees** (`hyperbolicUrysohn.tex:270-275`):
   - *Discrepancy*: Examples 2.3(3) defines $\mathcal{C}$ as the class of all subtrees of $T_\infty$ of *finite diameter* with subtrees as distinguished substructures, and asserts that $\mathcal{C}$ is a marked Fraïssé class. Even at diameter `2`, the radius-`1` star subtree $S_* = \{[]\} \cup \{[n] \mid n \in \mathbb{N}\}$ has $2^{\aleph_0}$ distinct connected subtrees (violating `MarkedMetricSpace.countable_distinguished`), and $T_\infty$ contains $2^{\aleph_0}$ pairwise non-isometric subtrees of diameter at most `4` (violating essential countability up to isometry).
   - *Counterexamples*: `uncountable_subtrees_of_rootStar` and `uncountable_nonisometric_diam_four_subtrees_infValTree` (`InfiniteTreeSubtrees.lean`).
   - *Repair*: Restricting to *finite* nonempty subtrees of $T_\infty$ (`finiteSubtreeMarkedClass`) yields a genuine marked Fraïssé class (`isMarkedFraisse_finiteSubtreeMarkedClass`) whose marked Fraïssé limit is $T_\infty$ (`isMarkedFraisseLimit_infValTreeMarkedSpace`, `InfiniteTreeSubtrees.lean`).

3. **Corollary 3.9 — Arbitrary infinite intersections of $\delta$-closed subsets vs. finite-contained closure** (`hyperbolicUrysohn.tex:352-354`):
   - *Discrepancy*: Corollary 3.9 states that any nonempty subset $A$ of a metric space $X$ is contained in a unique smallest $\delta$-closed set $\mathrm{cl}(A) = \bigcap \{B \le_\delta X \mid A \subseteq B\}$. While Lemma 3.7 and Corollary 3.8 yield $\delta$-closedness of nonempty finite intersections, an arbitrary countable decreasing intersection of $\delta$-closed subsets of an infinite $\delta$-hyperbolic metric space need not be gated or $\delta$-closed.
   - *Counterexample*: `exists_countable_isDeltaClosed_iInter_not_isGated_rat` (`DeltaClosed.lean`) exhibits a strictly decreasing sequence of $0$-closed rays in $0$-hyperbolic `ℚ` whose nonempty intersection $\{q \in \mathbb{Q} \mid q > 0 \wedge q^2 > 2\}$ fails to be gated (`¬ IsGated (⋂ n, A n)`).
   - *Repair*: `isDeltaClosed_deltaClosure_of_finite` (`DeltaClosed.lean`) proves `IsDeltaClosed δ (deltaClosure δ S)` whenever `S` is nonempty and contained in a finite $\delta$-closed subset (and in particular for any finite metric space, `isDeltaClosed_deltaClosure`, as well as inside `H_C` in Corollary 5.1, `markedClosure_mem_distinguished` in `MarkedClosure.lean`, because marked subsets are finite-dimensional/closed under intersection via `sInter_mem_of_finite_distinguished`).

4. **Passing discreteness remark for $\mathbb{H}_\delta$** (`hyperbolicUrysohn.tex:501`):
   - *Discrepancy*: The sentence immediately preceding Examples 3.17 (`hyperbolicUrysohn.tex:501`) asserts that $\mathbb{H}_\delta$ (like $\Gamma_\delta$) is a discrete $\delta$-hyperbolic metric space. Since rational metric spaces with arbitrarily small positive distances belong to $\mathcal{C}_\delta$, every open ball around every point of $\mathbb{H}_\delta$ contains another point of $\mathbb{H}_\delta$ (even as a $\delta$-closed pair).
   - *Counterexample*: `exists_deltaClosed_pair_of_rat` (`UniversalHyperbolic.lean`), `exists_deltaClosed_pair_from_of_rat`, and `not_discreteTopology_universalHyperbolicSpace` (`IsometryForest.lean`) prove `¬ DiscreteTopology (universalHyperbolicSpace δ hδ)` for every $\delta \ge 0$. (Only the universal graph $\Gamma_\delta$ has discrete topology, proved in `discreteTopology_universalHyperbolicGraphSpace` in `HyperbolicGraphs.lean`.)

5. **Remark 4.2 — Gate images $G_A(B)$ of disjoint $\delta$-closed sets are always $\delta$-closed, and the 5-point example** (`hyperbolicUrysohn.tex:550-552`):
   - *Discrepancy*: Remark 4.2 states that if $A, B$ are $\delta$-closed and disjoint then $G_A(B)$ and $G_B(A)$ need not be $\delta$-closed, and offers a 5-point configuration $A = \{x_0, x_1, x_2\}$, $B = \{y_0, y_2\}$ with $d(x_0, y_0) = d(x_2, y_2) = d(x_0, x_2) = d(y_0, y_2) = \delta$, $d(x_1, x_0) = \delta / 3$, $d(x_1, x_2) = 2\delta / 3$. In fact, whenever $A, B$ are disjoint and $\delta$-closed, $G_A(B)$ and $G_B(A)$ are always $\delta$-closed (since by Lemma 4.1 they are gated with diameter at most $\delta$, so the $\delta$-closedness condition $d(g_1, g_2) > \delta$ is vacuously satisfied); moreover, in the 5-point configuration, $A$ and $B$ cannot both be gated inside $A \cup B$.
   - *Counterexamples / Theorems*: `gateImage_isDeltaClosed` proves `IsDeltaClosed δ (gateImage A hA.isGated B)` unconditionally for disjoint $\delta$-closed sets, while `remark_gateSet_example_not_gated` and `remark_gateSet_example_not_both_gated` (`ProjectionSubspaces.lean`) prove that $A$ and $B$ cannot both be gated in the 5-point configuration for any $\delta > 0$.

6. **Lemma 4.4 — Threshold in the distance-separation inequality** (`hyperbolicUrysohn.tex:561-567`):
   - *Discrepancy*: Lemma 4.4 states that if $X, Y, Z$ are pairwise disjoint $\delta$-closed subsets and $d_Y^\pi(X, Z) > \delta$, then $d(X, Z) > d(X, Y) + d(Y, Z) + \delta$. In the proof, picking $x \in X$ and $z \in Z$ with $d(g_Y(x), g_Y(z)) > \delta$ yields the geodetic tuple $(x, g_Y(x), g_Y(z), z)$ because $Y$ is $\delta$-closed, so $d(x, z) = d(x, g_Y(x)) + d(g_Y(x), g_Y(z)) + d(g_Y(z), z) > d(X, Y) + d(Y, Z) + \delta$. However, $d(x, g_Y(x))$ can exceed $d(X, Y)$ by up to $\delta$ (since $\mathrm{diam}(G_Y(X)) \le \delta$), so passing to infimal set distances requires $d_Y^\pi(X, Z) > 2\delta$ for $d(X, Z) > d(X, Y) + d(Y, Z)$ and $d_Y^\pi(X, Z) > 3\delta$ for $d(X, Z) > d(X, Y) + d(Y, Z) + \delta$.
   - *Counterexamples*: For every $\delta > 0$, `counterexample_closedSetsBetween_sixPt` constructs a 6-point Gromov $\delta$-hyperbolic space with $d_Y^\pi(X, Z) = \frac{6}{5}\delta > \delta$, $d(X, Y) = d(Y, Z) = \delta$, yet $d(X, Z) = \frac{11}{5}\delta < 3\delta$; `counterexample_closedSetsBetween_below_sum` constructs a 9-point $\delta$-hyperbolic space with $d_Y^\pi(X, Z) = \frac{6}{5}\delta > \delta$, $d(X, Y) = d(Y, Z) = \delta$, yet $d(X, Z) = \frac{6}{5}\delta < 2\delta$; `counterexample_closedSetsBetween_below_left` refutes even $d(X, Z) \ge d(X, Y)$ at $\frac{6}{5}\delta$; and `sharpness_closedSetsBetween_at_two_mul_delta` shows $2\delta$ is sharp (`ProjectionSubspaces.lean`).
   - *Repairs*: `closedSetsBetween_two_mul_delta` proves $d(X, Y) + d(Y, Z) + (d_Y^\pi(X, Z) - 2\delta) \le d(X, Z)$ and $d(X, Z) > d(X, Y) + d(Y, Z)$ whenever $d_Y^\pi(X, Z) > 2\delta$; `closedSetsBetween_three_mul_delta` proves $d(X, Z) > d(X, Y) + d(Y, Z) + \delta$ whenever $d_Y^\pi(X, Z) > 3\delta$ (`ProjectionSubspaces.lean`).

7. **Proposition 4.5 — Projection complex constants `(PC 3)` and `(PC 4)`** (`hyperbolicUrysohn.tex:570-593`):
   - *Discrepancy*: Proposition 4.5 asserts `(PC 3)` ($\min\{d_Y^\pi(X, Z), d_Z^\pi(X, Y)\} \le \delta$) and `(PC 4)` (finiteness of $\{Y \in \mathbf{C} \mid d_Y^\pi(X, Z) > \delta\}$) at threshold $\delta$ (following the uncalibrated threshold $\delta$ from Lemma 4.4, and using a two-step application of Lemma 4.4 plus diameter bounds in `(PC 4)`). Because Lemma 4.4 fails at threshold $\delta$, `(PC 4)` fails at $\delta$ for every $\delta > 0$; furthermore, passing to `d_Y^\pi(X, Z) > 3\delta` gives only `(a - 3\delta)`-gap, while applying Behrstock (`2\delta`) and the `3\delta` separation bound cleanly requires threshold $6\delta$ to separate `|d(X, Y_1) - d(X, Y_2)| > \delta` and recover the explicit bound $\le \lfloor d(X, Z)/\delta \rfloor$.
   - *Counterexample*: For every $\delta > 0$, `counterexample_pc4_at_delta` (`ProjectionComplex.lean`) constructs a countable Gromov $\delta$-hyperbolic metric space on `Fin 4 ⊕ (ℕ × Fin 3)` and a pairwise disjoint family $(F_i)$ of $\delta$-closed subsets with $d_{F_{\mathrm{inr}\,n}}^\pi(F_{\mathrm{inl}\,0}, F_{\mathrm{inl}\,1}) = \frac{6}{5}\delta > \delta$ for every $n \in \mathbb{N}$, giving a counterexample to both `(PC 4)` and `Metric.IsBBFProjection δ`.
   - *Repairs*: `behrstock_two_mul_delta` proves `(PC 3)` with constant $2\delta$; `finite_projDist_gt_six_mul_delta` and `card_le_floor_setDist_div` prove `(PC 4)` at threshold $6\delta$ with cardinality bounded by $\lfloor d(X, Z)/\delta \rfloor$; `projection_axioms_repaired` and `isBBFProjection_of_deltaClosedFamily` verify `Metric.IsBBFProjection (6 * δ)` and instantiate the Bestvina–Bromberg–Fujiwara metric quasi-tree `deltaClosedQuasiTreeMetricSpace` (`ProjectionComplex.lean`).

8. **Corollary 5.1 & Proposition 5.3 — Finiteness of members in $\mathcal{C}_0$ for marked closure and local stationary independence** (`hyperbolicUrysohn.tex:602-627`):
   - *Discrepancy*: Corollary 5.1 states that any nonempty finite subset $A$ of $\mathbb{H}_{\mathcal{C}}$ is contained in a unique smallest $\delta$-closed marked subset $\mathrm{cl}(A) = \bigcap \{B \le_\delta X \mid A \subseteq B\}$, and Proposition 5.3 asserts that $\downarrow$ defines a local stationary independence relation on $\mathbb{H}_{\mathcal{C}}$ without assuming that the spaces in $\mathcal{C}_0$ (or the distinguished subsets of $\mathbb{H}_{\mathcal{C}}$) are finite. In general, a marked class $\mathcal{C}_0$ may contain infinite spaces whose distinguished families are closed under binary intersections yet fail arbitrary intersections (as in Corollary 3.9), causing $\mathrm{cl}(A)$ to fail to be distinguished in $\mathbb{H}_{\mathcal{C}}$ and breaking axioms `(2)` (monotonicity) and `(4)` (existence) of Proposition 5.3.
   - *Counterexamples*: For every $\delta \ge 0$, on the real-interval marked Fraïssé limit `realIntervalHyperbolicLimit hδ` from Examples 3.17(iii), `not_markedClosure_mem_distinguished_realIntervalHyperbolicLimit` and `exists_isMarkedDeltaClass_not_markedClosure_mem` prove that the singleton $\{f(\sqrt{2})\}$ of an irrational point along an embedded copy of $\mathbb{R}$ satisfies $\mathrm{cl}(\{f(\sqrt{2})\}) = \{f(\sqrt{2})\} \notin \mathbb{H}_{\mathcal{C}}.\mathrm{distinguished}$; `exists_isMarkedDeltaClass_not_exists_stationaryIndep` refutes Proposition 5.3(4) at $B = \{f(\sqrt{2})\}$; and `exists_isMarkedDeltaClass_not_stationaryIndep_mono_right` exhibits finite subsets with $\emptyset \downarrow_{\{f(0)\}} \{f(\sqrt{2}), f(2)\}$ holding (via closures $\{f(0)\}$ and $f([0, 2])$) while $\emptyset \downarrow_{\{f(0)\}} \{f(\sqrt{2})\}$ fails (`StationaryIndepBasic.lean`).
   - *Repair*: `markedClosure_mem_distinguished_limit` (`MarkedClosure.lean`) proves $\mathrm{cl}(A) \in \mathbb{H}_{\mathcal{C}}.\mathrm{distinguished}$ for every nonempty finite $A \subseteq \mathbb{H}_{\mathcal{C}}$ whenever every space in $\mathcal{C}_0$ is finite (`hfin : ∀ M ∈ C₀, Finite M`), and `isLocalSIR_stationaryIndep` (`StationaryIndepTrans.lean`) proves all five local stationary independence axioms under `hfin`; in particular, for $\mathbb{H}_\delta$ (Corollary 3.15), every distinguished subset is finite (`universalHyperbolicSpace_all_finite`), so `markedClosureH_mem_distinguished` and `isLocalSIR_stationaryIndepH` hold with zero extra hypotheses (`StationaryIndepTrans.lean`).

## Source & Attribution

- **Title**: *On universal‐homogeneous hyperbolic graphs and spaces and their isometry groups*
- **Author(s)**: Katrin Tent
- **Copyright**: Copyright © 2026 Katrin Tent (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2502.14813 (`arXiv:2502.14813`, version `v1`); DOI: https://doi.org/10.1112/blms.70307; Bulletin of the London Mathematical Society
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This Lean 4 formalization covers Katrin Tent, *On universal-homogeneous hyperbolic graphs and
spaces and their isometry groups*, `arXiv:2502.14813` (`https://doi.org/10.1112/blms.70307`), under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero
imported external axioms.

Every compiled theorem, proposition, lemma, corollary, definition, remark, and mathematical
example in Sections 1–6 of `hyperbolicUrysohn.tex` (together with
the 6-parameter configuration in `deltadiagram.pdf`) is formalized
inside `namespace Papers.arxiv_2502_14813`. Eight statement discrepancies found in the compiled
source (covering infinite marked classes, finite-diameter subtrees of $T_\infty$, arbitrary
intersections of $\delta$-closed sets, non-discreteness of $\mathbb{H}_\delta$, $\delta$-closedness
of gate images and the 5-point remark configuration, the separation threshold in Lemma 4.4, the
projection complex thresholds in Proposition 4.5, and finite-member requirements for marked closure
and stationary independence in Corollary 5.1 and Proposition 5.3) are documented alongside
compiling counterexamples and proved adjusted formulations in `## Formalization Notes`.

In Section 7 (*Final remarks and open questions*), the paper poses four open problems (simplicity of
$\mathrm{Isom}(\mathbb{H}_\delta)$, existence of stable hyperbolic classes for $\delta > 0$,
bounded hyperbolic analogs for $\delta > 0$, and $\omega$-categorical hyperbolic classes for
$\delta > 0$); these open questions are not claimed as theorems, while the cited background
results from Tent–Ziegler (`Metric.exists_dense_conjugacyClass_iff`) and
Bestvina–Bromberg–Fujiwara (`Metric.IsBBFProjection`, `Metric.QuasiTreeOfSpaces`) are connected
directly to the paper's objects.

## Upstream & Shared Library Foundations

- `PaperLib.Geometry.Metric.GatedSet`: gated subsets (`Metric.IsGate`, `Metric.IsGated`,
  `Metric.gate`), geodetic tuples (`Metric.IsGeodeticTriple`, `Metric.IsGeodeticTuple`), metric
  convexity (`Metric.IsMetricConvex`), 1-Lipschitz gate projections, transitivity, and nonempty
  binary intersections.
- `PaperLib.Topology.MetricSpace.PolishIsometryGroup`: Polish group structure on `X ≃ᵢ X`
  and pointwise-fixing subgroups under countable carriers with open point stabilizers, and the
  topological conjugacy-density characterization (`Metric.exists_dense_conjugacyClass_iff`).
- Additional reused shared carriers and theorems: `PaperLib.Analysis.GromovHyperbolicDomains.GromovHyperbolic`
  (`Metric.IsDeltaHyperbolic`), `PaperLib.Geometry.Metric.HopfRinow`,
  `PaperLib.GroupTheory.HyperbolicProjectionHierarchy.MetricTree` (`Metric.IsRealTree`),
  `PaperLib.GroupTheory.HyperbolicProjectionHierarchy.ProjectionComplex.QuasiTree`
  (`Metric.IsBBFProjection`, `Metric.QuasiTreeOfSpaces`), `PaperLib.Topology.GeodesicQuasiIsometry`,
  and `TauCeti.Topology.MetricSpace.Length` (`TauCeti.IsGeodesicSpace`, `TauCeti.IsGeodesicSegment`).

## Module Map (`Papers.arxiv_2502_14813`)

| Module | Source correspondence | Main formalized content |
|:--- |:--- |:--- |
| `Papers/arxiv_2502_14813.lean` | Sections 1–6 | Root umbrella exporting all 25 modules |
| `MetricAmalgamation.lean` | Lemma 1.1, Def. 1.2 | `(AP)`, `(JEP)`, `(HP)`, universality, homogeneity; `hasMetricAP_of_universal_homogeneous` |
| `NonExistence.lean` | Theorem 1.3, `deltadiagram.pdf` | 6-parameter 4-point extensions; `not_exists_universal_homogeneous_deltaHyperbolic` |
| `MarkedFraisseBasic.lean` | Defs. 2.1–2.2 | `MarkedMetricSpace`, `MarkedMetricIso`, `MarkedMetricEmb`, `IsMarkedFraisse` |
| `MarkedFraisseLimit.lean` | Theorem 2.4 | `IsMarkedFraisseLimit`, back-and-forth uniqueness/extension, `IsMarkedFraisse.exists_limit` |
| `MarkedFraisseSharpness.lean` | Def. 2.2 / Thm. 2.4 formalization note | `exists_markedClass_without_countable_emb_no_limit` |
| `MarkedFraisseExamples.lean` | Hrushovski limit, Ex. 2.3(1)–(2) | Classical Fraïssé limits, Rado graph, `IsMetricHrushovskiClass`, finite $\delta$-hyperbolic spaces |
| `InfiniteTreeSubtrees.lean` | Ex. 2.3(3) | $T_\infty$, `uncountable_subtrees_of_rootStar`, finite-subtree Fraïssé limit |
| `DeltaClosed.lean` | Defs. 3.1, 3.5; Lem. 3.7; Cors. 3.8–3.9; Lem. 3.10 | `IsDeltaClosed`, transitivity, intersections, `deltaClosure`, `ℚ` intersection counterexample, strong union |
| `CanonicalAmalgam.lean` | Def. 3.11, Lem. 3.12 | `CanonicalAmalgam`, `isDeltaClosed_range_{inl,inr}`, `isDeltaHyperbolic_canonicalAmalgam` |
| `MarkedAmalgam.lean` | Section 3 amalgam infrastructure | `canonicalAmalgamMarked`, distinguished unions/singletons, embedding countability, finite `sInter` |
| `MarkedDeltaClass.lean` | Def. 3.13, Thm. 3.14 | `IsMarkedDeltaClass`, `markedDeltaClosureClass`, `exists_markedHyperbolicLimit_of_markedDeltaClass` |
| `UniversalHyperbolic.lean` | Cor. 3.15 | `universalHyperbolicSpace` ($\mathbb{H}_\delta$), universality, strong homogeneity, uniqueness |
| `HyperbolicGraphs.lean` | Ex. 3.3, Cor. 3.16 | Graph metric characterization, `universalHyperbolicGraph` ($\Gamma_\delta$), cycle non-gatedness |
| `HyperbolicExamples.lean` | Ex. 3.17(i) & (ii)/(iii) classes | `RegTree`, uncountable $\delta$-closed rays, marked $\delta$-classes on $\mathbb{Q}$ and $\mathbb{R}$ |
| `HyperbolicRealTreeExamples.lean` | Ex. 3.17(ii) | `ratHyperbolicLimit`, rational geodesic lines, `isRealTree_completion_ratHyperbolicLimit` |
| `RealIntervalTreeExamples.lean` | Ex. 3.17(iii) | `realIntervalHyperbolicLimit`, `IsRealTree`, branching iff rational singleton |
| `ProjectionSubspaces.lean` | Lem. 4.1, Rem. 4.2, Def. 4.3, Lem. 4.4 | `gateImage`, `projDist`, gate isometry, `gateImage_isDeltaClosed`, $2\delta$/$3\delta$ separation & witnesses |
| `ProjectionComplex.lean` | Prop. 4.5, Section 4 intro | `counterexample_pc4_at_delta`, `behrstock_two_mul_delta`, `projection_axioms_repaired`, BBF quasi-tree |
| `MarkedClosure.lean` | Cor. 5.1, Def. 5.2 | `markedClosure`, `MarkedStationaryIndep`, `StationaryIndep`, cross-distance criterion |
| `AmalgamFunctoriality.lean` | Prop. 5.3 support | `canonicalAmalgamMarkedSwap`, `canonicalAmalgamSubEmb`, right monotonicity |
| `StationaryIndepBasic.lean` | Prop. 5.3 (1), (3), (4), (5) | Automorphism invariance, symmetry, existence, stationarity |
| `StationaryIndepTrans.lean` | Prop. 5.3 (2) & $\mathbb{H}_\delta$ SIR | Base monotonicity, transitivity, `IsLocalSIR`, `StationaryIndepH` on $\mathbb{H}_\delta$ |
| `IsometryForest.lean` | Lem. 6.1, Prop. 6.2, Def. 6.3, Rem. 6.4 | Non-discreteness, Polish $\mathrm{Isom}(\mathbb{H}_\delta)$, forest $E_R$, imprimitivity |
| `IsometryTranslations.lean` | Cors. 6.5–6.6, Prop. 6.7 (pt. 1) | No nontrivial bounded-displacement elements, no fixed points, no dense conjugacy class in $G$ |
| `IsometryStabilizerDensity.lean` | Prop. 6.7 (pt. 2) | Dense conjugacy class in $G_{\mathrm{cl}(B)}$ for nonempty finite $B \subseteq \mathbb{H}_\delta$ |

## Verification

All declarations across `Papers.arxiv_2502_14813`, `PaperLib.Geometry.Metric.GatedSet`, and
`PaperLib.Topology.MetricSpace.PolishIsometryGroup` build with zero warnings/errors and use only
the standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
