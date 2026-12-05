# On a New Filtration of the Variational Bicomplex

Lean 4 formalization of the local coordinate model $J^\infty(\mathbb{R}^m \times \mathbb{R}^q) \to \mathbb{R}^m$ for Siye Wu and Haoran Yang, *On a new filtration of the variational bicomplex* (`arXiv:2512.24931v1`).

## Source & Attribution

- **Title**: *On a new filtration of the variational bicomplex*
- **Author(s)**: Siye Wu, Haoran Yang
- **Copyright**: Copyright © 2025 Siye Wu, Haoran Yang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2512.24931 (`arXiv:2512.24931v1`); arXiv math.DG (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Mathematical Scope

This formalization models the local coordinate variational bicomplex on the infinite jet space $J^\infty(\mathbb{R}^m \times \mathbb{R}^q) \to \mathbb{R}^m$ over the smooth infinite-jet ring $\mathcal{R}^\infty = C^\infty(J^\infty(\mathbb{R}^m, \mathbb{R}^q))$ (`Manifold.JetSmoothRing`), using exterior powers $\Omega^{m,s} = \bigwedge^s_{\mathcal{R}^\infty} \Omega^{0,1}$ (`Manifold.TopVertForm`), total derivatives $D_j$, vertical exterior differentiation $d_V$, the interior Euler operator $I$, horizontal divergence $d_H$, functional forms $\mathcal{F}^s = I(\Omega^{m,s})$, and the variational differential $\delta_V = I \circ d_V$. Coordinate invariance of the filtration on general smooth fibre bundles $E \to M$ (remarked in `filt.tex:283–285`) is outside the local coordinate model formalized here.

Every numbered proposition, lemma, theorem, corollary, and Section 5 example in `filt.tex` is proved without `sorry` under standard Lean axioms, with two minor sign repairs in intermediate Section 5 Helmholtz displays documented in `## Formalization Notes` below.

## Module Structure

### Shared `PaperLib` Foundations (`namespace Manifold`)

- `PaperLib/Geometry/Manifold/JetBundle/InfiniteJetRing.lean`: smooth infinite-jet ring $\mathcal{R}^\infty = C^\infty(J^\infty(\mathbb{R}^m, \mathbb{R}^q))$, total derivatives $D_j$, iterated/signed total derivatives and multi-index Leibniz rules, vertical partial derivatives $\partial^I_\alpha$ (finite jet support, commutativity, commutation with $D_j$), and higher Euler operators $E^I_\alpha$.
- `PaperLib/Geometry/Manifold/JetBundle/VariationalBicomplex.lean`: contact generators $\theta^\alpha_I$ with order-graded lexicographical order, contact exterior algebra and top-horizontal vertical $s$-forms $\Omega^{m,s}$, interior contraction $\partial^I_\alpha \lrcorner$, coefficient and shift derivations, full form total derivative $D_j$, multi-index Leibniz rule for $(-D)_I$, and vertical exterior derivative $d_V$ ($d_V^2 = 0$, $d_V D_j = D_j d_V$).
- `PaperLib/Geometry/Manifold/JetBundle/InteriorEuler.lean`: interior Euler operator $I$, horizontal divergence $d_H$, homotopy $\omega = I(\omega) + d_H \eta$, $I \circ d_H = 0$, idempotence $I^2 = I$, $\ker I = \mathrm{im}\, d_H$, functional forms $\mathcal{F}^s$, variational differential $\delta_V = I \circ d_V$ ($\delta_V^2 = 0$), and Euler–Lagrange relation $\delta_V \lambda = \sum_\alpha E_\alpha(\lambda) \theta^\alpha$.

### Paper Modules (`namespace Papers.arxiv_2512_24931`)

- `Papers/arxiv_2512_24931/Defs.lean`: ascending and descending jet-order filtrations $F^l \Omega^{m,s}$, ${}'F^l \Omega^{m,s}$, zero-order submodule $\Omega^{m,s}_0$, induced filtrations $F^l \Omega^{m,s}_0$ and $F^l \mathcal{F}^s$, and associated graded spaces $\mathrm{Gr}^l \Omega^{m,s}$, $\mathrm{Gr}^l \Omega^{m,s}_0$, $\mathrm{Gr}^l \mathcal{F}^s$.
- `Papers/arxiv_2512_24931/Filtration.lean`: span characterizations, direct-sum splittings $F^l \Omega^{m,s}_0 \cong F^{l-1} \Omega^{m,s}_0 \oplus \mathrm{Gr}^l \Omega^{m,s}_0$, Proposition 3.1 (Parts 1 and 2), explicit formula for $\bar I_l$, $\mathcal{F}^1 = \Omega^{m,1}_0$, and non-$\mathcal{R}^\infty$-linearity witness for $I$ and $\mathcal{F}^2$.
- `Papers/arxiv_2512_24931/FunctionalGraded.lean`: Lemma 4.1, Lemma 4.2, block-matrix decomposition $(I_{l-1}, B_l, \bar I_l)$, graph subspaces $\Gamma_l$, Theorem 4.3 ($\mathrm{Gr}^l \mathcal{F}^s \cong \bar I_l(\mathrm{Gr}^l \Omega^{m,s}_0)$), and Corollary 4.4 ($F^l \mathcal{F}^s = \bigoplus_{k=0}^l \Gamma_k$ and vanishing equivalence).
- `Papers/arxiv_2512_24931/Helmholtz.lean`: Corollary 5.1 (explicit $\bar I_l$, $\mathrm{im}(\bar I_l)$, and $\ker(\bar I_l)$ for $s = 2$ and all $l \ge 0$), full Helmholtz condition derivation $\delta_V \Delta = 0 \iff \forall |I| \le l,\; \partial^I_\beta \Delta_\alpha = (-1)^{|I|} E^I_\alpha(\Delta_\beta)$ (including graded projections $\mu_k$, $\mu_l$, and the $k = 0$ antisymmetry step), counterexamples to the two Section 5 display signs, and concrete variational/non-variational witnesses.
- `Papers/arxiv_2512_24931/OrderOne.lean`: Proposition 5.2 (`filt.tex:644`, jet order $l = 1$ and arbitrary vertical degree $s' = s + 1 \ge 1$), cyclic-sum characterizations of $\mathrm{im}(\bar I_1)$ and $\ker(\bar I_1)$, specializations $s = 1, 2, 3$, and non-degenerate witnesses.
- `Papers/arxiv_2512_24931.lean`: umbrella module re-exporting all five paper modules.

## Paper-to-Lean Claim Map

| Paper Reference (`filt.tex`) | Lean Declaration (`Papers.arxiv_2512_24931.*`) | Module |
|---|---|---|
| Section 2 (`filt.tex:265–318`), $F^l \Omega^{n,s}, {}'F^l \Omega^{n,s}, \Omega^{n,s}_0, \mathrm{Gr}^l$ | `filtTopVertForm`, `descFiltTopVertForm`, `topVertFormZero`, `filtTopVertFormZero`, `GrTopVertForm`, `GrTopVertFormZero`, `filtTopVertForm_eq_span`, `filtTopVertFormZeroSplitGrEquiv` | `Defs.lean`, `Filtration.lean` |
| Proposition 3.1 (`filt.tex:387–431`), Part 1 | `prop_IbarI_part1`, `map_interiorEuler_filtTopVertFormZero_le` | `Filtration.lean` |
| Proposition 3.1 (`filt.tex:387–431`), Part 2 | `gradedInteriorEuler`, `gradedInteriorEuler_mk`, `gradedInteriorEuler_idem`, `gradedInteriorEulerAlg_mul_prod` | `Filtration.lean` |
| Section 3 (`filt.tex:367,433–440`), $\mathcal{F}^1 = \Omega^{n,1}_0$ & non-$\mathcal{R}^\infty$-linearity of $I$ | `functionalForms_one_eq_topVertFormZero`, `exists_interiorEuler_not_ringLinear` | `Filtration.lean` |
| Lemma 4.1 (`filt.tex:458–482`) | `grFunctionalFormsToGrTopVertFormZero`, `lem_GrF` | `FunctionalGraded.lean` |
| Lemma 4.2 (`filt.tex:484–494`) | `lem_FI`, `mem_filtFunctionalForms_iff_exists_interiorEuler` | `FunctionalGraded.lean` |
| Theorem 4.3 (`filt.tex:501–545`) | `interiorEulerFilt_block_form`, `offDiagBlock_sub_graded`, `offDiagBlock_graded`, `sup_prevFiltFunctionalForms_graphSubspace`, `thm_GrF_equiv`, `thm_GrF_range_eq` | `FunctionalGraded.lean` |
| Corollary 4.4 (`filt.tex:547–567`) | `cor_GrF_iSup`, `cor_GrF_iSupIndep`, `cor_GrF_unique_decomp`, `cor_GrF_eq_zero_iff` | `FunctionalGraded.lean` |
| Corollary 5.1 (`filt.tex:587–603`) | `cor_s2_apply`, `cor_s2_range`, `cor_s2_ker` | `Helmholtz.lean` |
| Section 5 (`filt.tex:605–637`), Helmholtz conditions | `variationalDeriv_sourceForm_eq_higherEuler`, `variationalDeriv_sourceForm_projHomog`, `variationalDeriv_sourceForm_projHomog_top`, `variationalDeriv_sourceForm_eq_zero_iff_helmholtz`, `helmholtz_of_eulerLagrange`, `witness_helmholtz_variational_and_nonvariational` | `Helmholtz.lean` |
| Proposition 5.2 (`filt.tex:644–687`), $l = 1$, arbitrary $s \ge 1$ | `prop_l1_gradedInteriorEuler_apply`, `prop_l1_range`, `prop_l1_ker` | `OrderOne.lean` |
| Section 5 (`filt.tex:689–698`), $s = 1, 2, 3$ specializations | `prop_l1_s1_eq_zero`, `prop_l1_s2_range_ker`, `prop_l1_s3_explicit`, `exists_nonzero_range_and_ker_l1_s3` | `OrderOne.lean` |

## Formalization Notes

Two minor sign slips in intermediate Section 5 displays of `filt.tex` (`arXiv:2512.24931v1`) are repaired cleanly without affecting the Helmholtz conditions (`filt.tex:636`) or any numbered theorem:

1. **Overall minus sign in $\delta_V \Delta$ and $\mu_k$ (`filt.tex:613–615, 627–628, 630–632`, `arXiv:2512.24931v1`):** For $\Delta = \theta^\alpha \wedge \Delta_\alpha$, the graded Leibniz rule for the left vertical differential gives $d_V(\theta^\alpha \wedge \Delta_\alpha) = -\theta^\alpha \wedge d_V \Delta_\alpha$, introducing an overall factor of $-\frac{1}{2}$ rather than $+\frac{1}{2}$ in $\delta_V \Delta = I(d_V \Delta)$ and in each homogeneous component $\mu_k$. The literal $+\frac{1}{2}$ display is refuted under standard Lean axioms by `Papers.arxiv_2512_24931.counterexample_filt_tex_627_sign` (using $\Delta = u_x \theta^0$ on $J^\infty(\mathbb{R}, \mathbb{R})$), while the repaired formulas are proved in `Papers.arxiv_2512_24931.variationalDeriv_sourceForm_eq_higherEuler` and `Papers.arxiv_2512_24931.variationalDeriv_sourceForm_projHomog`.
2. **Relative sign in the top graded component $\mu_l$ (`filt.tex:620–621`, `arXiv:2512.24931v1`):** At the maximal jet order $k = l$, where $E^I_\alpha(\Delta_\beta) = \partial^I_\alpha \Delta_\beta$, the coefficient in `filt.tex:627–628, 636` and Corollary 5.1 (`filt.tex:590`) is $\partial^I_\beta \Delta_\alpha - (-1)^l \partial^I_\alpha \Delta_\beta = \partial^I_\beta \Delta_\alpha + (-1)^{l+1} \partial^I_\alpha \Delta_\beta$, whereas the intermediate display at `filt.tex:620–621` prints $+(-1)^l \partial^I_\alpha \Delta_\beta$. The literal $+(-1)^l$ display is refuted under standard Lean axioms by `Papers.arxiv_2512_24931.counterexample_filt_tex_620_sign` (on $J^\infty(\mathbb{R}, \mathbb{R}^2)$ with $l = 1$ and the variational source form $\Delta = (u^1_x, -u^0_x)$ of $\lambda = u^0 u^1_x$, for which $\delta_V \Delta = 0$ and hence $\mu_1 = 0$, yet the literal `filt.tex:620–621` expression is nonzero), and the repaired top-order formula is proved in `Papers.arxiv_2512_24931.variationalDeriv_sourceForm_projHomog_top`.
