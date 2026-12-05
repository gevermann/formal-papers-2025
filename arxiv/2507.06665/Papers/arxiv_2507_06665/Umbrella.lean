module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nomvelo Karabo Sibisi, "Distributions based
   on Stable Mixtures and Gamma-Stable Convolutions", arXiv:2507.06665,
   https://arxiv.org/abs/2507.06665. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_06665.GammaBetaPrelim
public import Papers.arxiv_2507_06665.StablePollard
public import Papers.arxiv_2507_06665.StableMixtures
public import Papers.arxiv_2507_06665.GammaStableConv
public import Papers.arxiv_2507_06665.MixtureSeries
public import Papers.arxiv_2507_06665.LinnikLaws
public import Papers.arxiv_2507_06665.MittagLefflerLaws
public import Papers.arxiv_2507_06665.LampertiLaws
public import Papers.arxiv_2507_06665.GeneralisedMittagLeffler

/-!
# Distributions based on Stable Mixtures and Gamma-Stable Convolutions (`arXiv:2507.06665v1`)

Root umbrella module re-exporting all formalization modules for Nomvelo Karabo Sibisi,
*"Distributions based on Stable Mixtures and Gamma-Stable Convolutions"*, `arXiv:2507.06665`
(`v1`, 2025-07-09), proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`) strictly inside `namespace Papers.arxiv_2507_06665`.

## Modules

- `Papers.arxiv_2507_06665.GammaBetaPrelim`: Gamma power kernels, shifted power kernels,
  and Beta product-of-random-variables density identities (Sections 2.1–2.2).
- `Papers.arxiv_2507_06665.StablePollard`: Prabhakar series and Laplace transforms
  (Appendix A) and one-sided $\alpha$-stable densities and Pollard representations (Section 2.3).
- `Papers.arxiv_2507_06665.StableMixtures`: Positive stable scale mixtures, product law
  $S_{\alpha; z} U^{1 / \alpha}$, Laplace transform (Theorem 1), and Pollard moment series
  (Corollary 1.1).
- `Papers.arxiv_2507_06665.GammaStableConv`: Gamma-stable (power-stable) convolutions,
  Riemann–Liouville fractional integrals, Laplace derivative identity, and scale-kernel
  representations (Section 2.5 and Theorem 2).
- `Papers.arxiv_2507_06665.MixtureSeries`: Real-analyticity on $(0, \infty)$ of stable
  mixtures, Gamma-ratio Pollard moment-series trichotomy, and closed-form Lamperti formulas.
- `Papers.arxiv_2507_06665.LinnikLaws`: Generalised positive Linnik laws (Proposition 1,
  Remark 1) and power-Linnik convolutions with Prabhakar Laplace transforms (Lemma 1, Remark 2).
- `Papers.arxiv_2507_06665.MittagLefflerLaws`: One- and two-parameter Mittag-Leffler laws
  $\mathrm{ML}(\alpha)$ and $\mathrm{ML}(\alpha, \theta)$, Beta-product recursion
  (Propositions 2–3), and the time-homogeneous Mittag-Leffler Markov chain (Lemma 2).
- `Papers.arxiv_2507_06665.LampertiLaws`: Mittag-Leffler scale mixtures (Proposition 4),
  polynomially-tilted stable and Lamperti-type laws (Section 6.1), and Bondesson's Thorin
  density and Stieltjes transform (Remark 3).
- `Papers.arxiv_2507_06665.GeneralisedMittagLeffler`: Four-parameter Mittag-Leffler
  distributions $\mathrm{ML}(\alpha, \theta \mid \beta, \gamma)$, Beta-product and scale-mixture
  representations (Propositions 5–6), and generalized Lamperti-type densities (Proposition 7).
-/

namespace Papers.arxiv_2507_06665

end Papers.arxiv_2507_06665
