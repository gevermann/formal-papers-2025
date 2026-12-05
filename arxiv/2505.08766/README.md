# Morphisms and Comorphisms of Sites I -- Double Categories of Sites (`arXiv:2505.08766v1`)

## Source & Attribution

- **Title**: *Morphisms and comorphisms of sites I -- Double categories of sites*
- **Author(s)**: Olivia Caramello, Axel Osmond
- **Copyright**: Copyright © 2026 Olivia Caramello, Axel Osmond (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2505.08766 (`arXiv:2505.08766v1`); DOI: https://doi.org/10.1007/s10485-026-09853-3; Applied Categorical Structures
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This package formalizes Olivia Caramello and Axel Osmond's paper *Morphisms and comorphisms of sites I -- Double categories of sites* (`arXiv:2505.08766v1`, published in *Applied Categorical Structures* 2026) in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

All sound definitions, lemmas, propositions, corollaries, and theorems of Sections 1–3 are formalized and proved with zero `sorry`s. In addition, the formalization proves explicit counterexamples to two repairable statements (Proposition 1.1.3's right-extension identity and Proposition 2.6.3's Giraud-topology vertical tabulator claim, both paired with sharp proved repairs) and refutes two false global 2-comonad claims in Section 3 (Lemma 3.2.13 / Proposition 3.2.15 for the cofree site construction $\mathbb{S}$, and the global functoriality $\mathbb{T}(m)$ claim in Section 3.4), while proving all pointwise comonad laws, copointed endofunctor coalgebra characterizations, and pointwise indexed coalgebra bijections unconditionally. See `## Refuted Key Results` and `## Formalization Notes` below for exact details.

Reusable paper-independent foundations introduced alongside this formalization:
- `PaperLib.CategoryTheory.Sites.GeometricMorphism`: geometric morphisms, geometric transformations, local and totally connected geometric morphisms, finite-limit preservation for covering-flat site morphisms, and geometric morphisms induced by morphisms and comorphisms of sites.
- `PaperLib.CategoryTheory.HigherDimensional.Quintet`: lax and oplax quintet double categories, pseudo double functors, conjoints and companions (and their interchange under horizontal contravariance), and vertical tabulators.

## Refuted Key Results

The following compiled claims in `arXiv:2505.08766v1` are false as stated under all standing hypotheses of the paper, and are refuted by zero-`sorry`, standard-Lean-axioms disproof theorems:

- **Lemma 3.2.13** (`Sections/Coalg.tex:477-479`, `arXiv:2505.08766v1`) and **Proposition 3.2.15** (`Sections/Coalg.tex:490-525`, `arXiv:2505.08766v1`) — disproved by `Papers.arxiv_2505_08766.not_natural_cofreeSiteComul`, `Papers.arxiv_2505_08766.not_natural_cofreeSiteComul_meetFilter`, and `Papers.arxiv_2505_08766.not_twoComonad_cofreeSite` (with standing-hypothesis non-vacuity witness `Papers.arxiv_2505_08766.fanCat_cofiniteFilter_nonvacuity`). Strict naturality of $\delta_{\mathcal{C}} : \mathbb{S}\mathcal{C} \to \mathbb{S}\mathbb{S}\mathcal{C}$ fails on the terminal functor from the countable fan category `FanCat` (objects $\mathbb{N} \sqcup \{\infty\}$ with unique rays $n \to \infty$) equipped with the cofinite filter of sieves (both for upsets and for meet-closed filters), so $(\mathbb{S}, \pi, \delta)$ is not a strict 2-comonad on $\mathbf{Cat}$. (All sound pointwise comonad laws `cofreeSiteProj_comp_comul`, `cofreeSiteMap_proj_comp_comul`, `cofreeSiteComul_coassoc`, the lax naturality 2-cell `cofreeSiteComul_laxNat`, and the full copointed-endofunctor versions of Propositions 3.3.1, 3.3.3, 3.3.5, and 3.3.8 are proved unconditionally.)
  - Downstream results depending on refuted Lemma 3.2.13 / Proposition 3.2.15 (omitted): the full comonad-level comultiplication coherence clause of Proposition 3.3.5 (`Sections/Coalg.tex:630-635,694-728`) for $(\mathbb{S}, \pi, \delta)$, which assumes $\delta_{\mathcal{D}} \circ \mathbb{S}f = \mathbb{S}\mathbb{S}f \circ \delta_{\mathcal{C}}$ to match the boundary of its coherence pasting.
- **Section 3.4 global functoriality of $\mathbb{T}(m)$ and global 2-comonad on $\mathbf{Cat}/\mathcal{C}$** (`Sections/Coalg.tex:796-812`, `arXiv:2505.08766v1`) — disproved by `Papers.arxiv_2505_08766.not_functorial_indexedCofreeMap` and `Papers.arxiv_2505_08766.not_twoComonad_indexedCofree` (with standing-hypothesis non-vacuity witness `Papers.arxiv_2505_08766.indexedCofree_counterexample_nonvacuity`). For every nonempty small category $\mathcal{C}$, the inclusion of the walking arrow into the walking cospan over a constant object $c_0 \in \mathcal{C}$ fails to preserve morphisms of $\mathbb{T}$, so $(d, F) \mapsto (m(d), \overline{\mathrm{lext}_m[F]})$ does not define an endo-2-functor or 2-comonad on $\mathbf{Cat}/\mathcal{C}$. By contrast, $\mathbb{T}(\pi)$, $\mathbb{T}(\delta)$, and $\mathbb{T}(J)$ for every section $J : \mathcal{D} \to \mathbb{T}(\mathcal{D}, p)$ are well-defined functors, so all pointwise comonad equations (`indexedCofreeProj_comp_comul`, `indexedCofreeMapProj_comp_comul`, `indexedCofreeComul_coassoc`) and the exact coalgebra bijections Proposition 3.4.5 (`pCoverageEquivIndexedCoalgebra`), Lemma 3.4.6 (`isPSaturated_id`), and Theorem 3.4.7 (`grothendieckCoverageEquivIdIndexedCoalgebra`) are proved unconditionally.
  - Downstream results depending on refuted global functoriality of $\mathbb{T}_{\mathcal{C}}$ (omitted): the global `TwoComonad` packaging of $\mathbb{T}_{\mathcal{C}}$ on $\mathbf{Cat}/\mathcal{C}$.

## Formalization Notes

1. **Proposition 1.1.3 (right-extension formula, `Sections/Morphismsandcomorphisms.tex:105`, `arXiv:2505.08766v1`)** — *Repairable*:
   - The first four identities of Proposition 1.1.3 ($\mathrm{rest}_f \simeq \mathrm{Lan}_{y_{\mathcal{D}}}\mathcal{D}(f, 1) \simeq \widehat{\mathcal{D}}(y_{\mathcal{D}} f, 1) \simeq \mathrm{Lan}_{\mathcal{D}(1, f)} y_{\mathcal{C}}$ and $\mathrm{lext}_f \simeq \mathrm{Lan}_{y_{\mathcal{C}}}\mathcal{D}(1, f)$) hold and are proved directly in `ExtensionsAndSites.lean`.
   - The fifth identity $\mathrm{rext}_f = \mathrm{Ran}_{y_{\mathcal{C}}} \mathcal{D}(1, f)$ is false in general: because $y_{\mathcal{C}}$ is fully faithful, $(\mathrm{Ran}_{y_{\mathcal{C}}}(y_{\mathcal{D}} \circ f))(y_c) \simeq y_{f(c)}$, whereas for the unique functor $f : \mathrm{Discrete}(\mathrm{Bool}) \to \mathrm{Discrete}(\mathrm{PUnit})$, $\mathrm{rext}_f(y_{\mathrm{true}})(*)$ is empty while $y_{f(\mathrm{true})}(*)$ is nonempty. This is proved in `Papers.arxiv_2505_08766.not_rext_iso_ran_yoneda_leftNerve` (with non-vacuity witness `counterexampleFunctor_nonvacuous`), and the sharp repair $\mathrm{rext}_f \simeq \widehat{\mathcal{C}}(\mathcal{D}(f, 1), 1)$ is proved in `Papers.arxiv_2505_08766.rext_iso_restrictedYoneda_rightNerve`. No downstream result relies on the fifth identity.

2. **Proposition 2.6.3 (vertical tabulators in $\mathbf{Site}^\natural_{\mathrm{lax}}$, `Sections/Locallyexactsquares.tex:930-1027`, `arXiv:2505.08766v1`)** — *Repairable*:
   - Equipping the comma category $\mathcal{D} \downarrow f$ with the Giraud topology $K_f$ (where a sieve is covering iff its pushforward along $\pi_{\mathcal{D}}^f$ is $K$-covering) makes $\pi_{\mathcal{D}}^f$ dense and both projections comorphisms of sites, but fails the vertical tabulator universal property in $\mathbf{Site}^\natural_{\mathrm{lax}}$: the proof at `Sections/Locallyexactsquares.tex:946` verifies cover-reflection rather than cover-lifting. For $f : (0 \to 1, \bot) \to (*, \bot)$ and the cone $G(*) = 1$, $H(*) = *$, $\phi = \mathrm{id}_*$, the sieve $\{0 \to 1\}$ on $(*, 1, \mathrm{id}_*)$ is $K_f$-covering, while its pullback along $\langle \phi \rangle$ is empty. This is proved in `Papers.arxiv_2505_08766.not_isVerticalTabulator_giraudTopology` (with non-vacuity `giraudTabulatorCone_nonvacuous`).
   - Sharp repair: equipping $\mathcal{D} \downarrow f$ with `tabulatorTopology f` (the coarsest Grothendieck topology generated by the pullbacks of $J$ along $\pi_{\mathcal{C}}^f$ and $K$ along $\pi_{\mathcal{D}}^f$) makes $\lambda_f$ a genuine vertical tabulator in $\mathbf{Site}^\natural_{\mathrm{lax}}$ (both 1-cell universal property and 2-cell tetrahedron condition), proved in `Papers.arxiv_2505_08766.isVerticalTabulator_tabulatorTopology`.

3. **Lemma 3.2.13 & Proposition 3.2.15 (`Sections/Coalg.tex:477-525`, `arXiv:2505.08766v1`)** — *Refuted (see `## Refuted Key Results` above)*:
   - While $\delta_{\mathcal{C}} : \mathbb{S}\mathcal{C} \to \mathbb{S}\mathbb{S}\mathcal{C}$ is a functor (`cofreeSiteComul`, Lemma 3.2.12) satisfying both counit laws and coassociativity pointwise (`cofreeSiteProj_comp_comul`, `cofreeSiteMap_proj_comp_comul`, `cofreeSiteComul_coassoc`), strict naturality $\delta_{\mathcal{D}} \circ \mathbb{S}f = \mathbb{S}\mathbb{S}f \circ \delta_{\mathcal{C}}$ fails on non-principal filters (`Papers.arxiv_2505_08766.not_natural_cofreeSiteComul`, `Papers.arxiv_2505_08766.not_natural_cofreeSiteComul_meetFilter`, `Papers.arxiv_2505_08766.not_twoComonad_cofreeSite`, with non-vacuity witness `Papers.arxiv_2505_08766.fanCat_cofiniteFilter_nonvacuity`). Instead, $\delta$ satisfies lax naturality `cofreeSiteComul_laxNat`.

4. **Section 3.4 global functoriality of $\mathbb{T}(m)$ (`Sections/Coalg.tex:796-812`, `arXiv:2505.08766v1`)** — *Refuted (see `## Refuted Key Results` above)*:
   - The map $(d, F) \mapsto (m(d), \overline{\mathrm{lext}_m[F]})$ does not preserve morphisms of $\mathbb{T}$ for arbitrary strict slice morphisms $m$ (`Papers.arxiv_2505_08766.not_functorial_indexedCofreeMap`, `Papers.arxiv_2505_08766.not_twoComonad_indexedCofree`, with non-vacuity witness `Papers.arxiv_2505_08766.indexedCofree_counterexample_nonvacuity`). It is functorial along projections $\pi$, comultiplications $\delta$, and arbitrary sections $J$ of $\pi$ (`indexedCofreeMapProj`, `indexedCofreeMapSection`), which suffices for all pointwise comonad laws and for Proposition 3.4.5, Lemma 3.4.6, and Theorem 3.4.7.

5. **Minor terminology clarification in Proposition 3.3.5 (`Sections/Coalg.tex:633`, `arXiv:2505.08766v1`)**:
   - The statement reads "cover reflecting" where the proof (`Sections/Coalg.tex:691-692`) proves $K(f(c)) \le \mathrm{lext}_f[J(c)]$, i.e., cover-lifting (`GrothendieckCoverage.CoverLifting`). Formalized faithfully as `colaxHom_iff_coverLifting`.

## Module Architecture & Paper Correspondence

| Paper Location | Paper Result | Lean Declaration (`Papers.arxiv_2505_08766.*`) | Module |
| :--- | :--- | :--- | :--- |
| §1.1 Div. 1.1.1 | Nerve as left Kan extension | `rightNerve_isLeftKanExtension_yoneda`, `yonedaExtension_adj_rightNerve` | `ExtensionsAndSites` |
| §1.1 Prop. 1.1.3 | Formulas for `rest`, `lext`, `rext` | `rest_iso_lan_yoneda_rightNerve`, `rest_iso_restrictedYoneda_leftNerve`, `rest_iso_lan_leftNerve_yoneda`, `lext_iso_lan_yoneda_leftNerve`, `not_rext_iso_ran_yoneda_leftNerve`, `rext_iso_restrictedYoneda_rightNerve` | `ExtensionsAndSites` |
| §1.1 | Functoriality & cross-adjoint cells | `lext_comp_iso`, `rest_comp_iso`, `rext_comp_iso`, `crossAdjointFlat`, `crossAdjointSharp`, `crossAdjointFlat_universal` | `ExtensionsAndSites` |
| §1.2–1.4 | Sieves, morphisms, `$J$-continuous`, comorphisms | `sievePullback_isPullback`, `IsJContinuous`, `shMorphism`, `comorphismGeometric` | `ExtensionsAndSites` |
| §2.2 Def. 2.2.1, 2.2.3 | Double categories $\mathbf{Site}^\natural_{\mathrm{lax}}$, $\mathbf{Site}^\natural_{\mathrm{oplax}}$, $\mathbf{GTop}^\square_{\mathrm{lax}}$ | `SiteLaxDouble`, `SiteOplaxDouble`, `GTop`, `GTopQuintetDouble` | `DoubleCatOfSites` |
| §2.2 Thm. 2.2.5 | Sheafification double functor | `sheafificationDoubleFunctor` (+ `sheafificationDoubleFunctor_nonvacuous`) | `DoubleCatOfSites` |
| §2.3 Def. 2.3.1–2 | Exact & locally exact squares | `IsExactSquare`, `isExactSquare_iff_guitartExact`, `IsLocallyExactSquare` | `LocallyExactSquares` |
| §2.3 Prop. 2.3.3 | Caramello's relative cofinality lemma | `isIso_colimDiagramMap_iff_relativelyCofinal` | `LocallyExactSquares` |
| §2.3 Prop. 2.3.5 | Local exactness ↔ relative $L$-cofinality | `isLocallyExactSquare_iff_forall_relativelyCofinal` | `LocallyExactSquares` |
| §2.3 Cor. 2.3.6 | Double cells inverted by $\mathbf{Sh}$ | `isIso_sheafMapSq_iff_isLocallyExact` | `LocallyExactSquares` |
| §2.4 Lem. 2.4.1–2, Cor. 2.4.3 | Comma square exactness & topology $J_{G,f}$ | `guitartExact_comma`, `isIso_crossAdjointFlat_comma`, `commaTopology`, `commaFst_isSiteMorphism`, `commaSnd_isCocontinuous`, `commaGeometricIso` | `CommaCocomma` |
| §2.4 Lem. 2.4.6–7 | Cocomma category, exactness & topology $J_{f,G}$ | `Cocomma`, `guitartExact_cocomma`, `cocommaTopology`, `cocommaInl_isCocontinuous`, `cocommaInr_isSiteMorphism`, `cocommaGeometricIso` | `CommaCocomma` |
| §2.5 Cor. 2.5.4, 2.5.6 | Adjoints vs geometric iso; conjoints → companions | `representablyFlat_isRightAdjoint_iff_geomIso`, `sheafification_maps_conjoint_to_companion` | `ConjointsCompanions` |
| §2.5 Prop. 2.5.8 | Weakly $K$-right adjoint morphisms | `WeaklyRightAdjoint`, `geomIso_of_weaklyRightAdjoint` | `ConjointsCompanions` |
| §2.5 Prop. 2.5.11, 2.5.14 | Local & totally connected geometric morphisms | `shMorphism_isLocal_iff_idSquare_locallyExact`, `comorphismGeometric_isTotallyConnected_iff_idSquare_locallyExact` | `ConjointsCompanions` |
| §2.6 Prop. 2.6.3 | Vertical tabulators in $\mathbf{Site}^\natural_{\mathrm{lax}}$ | `not_isVerticalTabulator_giraudTopology`, `isVerticalTabulator_tabulatorTopology` | `Tabulators` |
| §3.1 Prop. 3.1.2 | Double category of coalgebras $T\text{-}\mathbf{coAlg}$ | `CoalgebraDouble`, `CoalgebraDouble.instStrictDoubleCategory` | `CoalgebrasOfSites` |
| §3.2 Lem. 3.2.12 | Functoriality of $\delta_{\mathcal{C}}$ & pointwise laws | `cofreeSiteComul`, `cofreeSiteProj_comp_comul`, `cofreeSiteMap_proj_comp_comul`, `cofreeSiteComul_coassoc`, `cofreeSiteComul_laxNat` | `CoalgebrasOfSites` |
| §3.2 Lem. 3.2.13, Prop. 3.2.15 | Naturality of $\delta$ & comonad on $\mathbf{Cat}$ (refuted) | `not_natural_cofreeSiteComul`, `not_natural_cofreeSiteComul_meetFilter`, `not_twoComonad_cofreeSite` | `CoalgebrasOfSites` |
| §3.3 Prop. 3.3.1, 3.3.3 | Coverages as $(\mathbb{S}, \pi)$-coalgebras & inequality | `grothendieckCoverageEquivCoalgebra`, `grothendieckCoverage_stabilizing_le` | `CoalgebrasOfSites` |
| §3.3 Prop. 3.3.5 | Lax/colax homs ↔ cover-preserving / cover-lifting | `laxHom_iff_coverPreserving`, `colaxHom_iff_coverLifting`, `laxHom_unique`, `colaxHom_unique` | `CoalgebrasOfSites` |
| §3.3 Prop. 3.3.8 | No terminal pseudomorphism coalgebra | `no_terminal_pseudoCoalgebra` | `CoalgebrasOfSites` |
| §3.4 | Indexed construction $\mathbb{T}$ (global functoriality refuted) | `not_functorial_indexedCofreeMap`, `not_twoComonad_indexedCofree`, `indexedCofreeComul_coassoc` | `IndexedCoalgebras` |
| §3.4 Prop. 3.4.5, Lem. 3.4.6, Thm. 3.4.7 | $p$-coverages & coverages as pointwise $\mathbb{T}$-coalgebras | `pCoverageEquivIndexedCoalgebra`, `isPSaturated_id`, `grothendieckCoverageEquivIdIndexedCoalgebra` | `IndexedCoalgebras` |
