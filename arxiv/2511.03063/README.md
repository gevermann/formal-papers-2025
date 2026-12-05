# A Tsallis-Entropy Lens on Genetic Variation (`arXiv:2511.03063v1`)

Lean 4 formalization of the mathematical definitions, identities, bounds, canonical reductions, and regional attribution theorems in *A Tsallis-Entropy Lens on Genetic Variation* (`arXiv:2511.03063v1`). All theorems are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

Formalization notes for Margarita Geleta, Daniel Mas Montserrat, and Alexander G. Ioannidis, *A Tsallis-Entropy Lens on Genetic Variation* (`arXiv:2511.03063v1`).

None.

## Source & Attribution

- **Title**: *A Tsallis-Entropy Lens on Genetic Variation*
- **Author(s)**: Margarita Geleta, Daniel Mas Montserrat, Alexander G. Ioannidis
- **Copyright**: Copyright © 2026 Margarita Geleta, Daniel Mas Montserrat, Alexander G. Ioannidis (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2511.03063 (`arXiv:2511.03063v1`); DOI: https://doi.org/10.1109/ICASSP55912.2026.11461540; M. Geleta, D. M. Montserrat and A. G. Ioannidis, "A Tsallis-Entropy Lens on Genetic Variation," ICASSP 2026 - 2026 IEEE International Conference on Acoustics, Speech and Signal Processing (ICASSP), Barcelona, Spain, 2026, pp. 7447-7451
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Mathematical Content

This formalization covers the mathematical theory in Sections 2 and 3 of `arXiv:2511.03063v1` (empirical data analyses of Oceanian/Southeast Asian haplotype panels and genealogical simulations in Section 4 are outside the scope of theorem formalization):

- **Biallelic Diversity Measures** (`Papers.arxiv_2511_03063.BinaryEntropy`): expected heterozygosity $H_e(p) = 2p(1 - p) = 1 - p^2 - (1 - p)^2$, natural-base biallelic Shannon entropy $H(\mathrm{Bern}(p))$, binary Tsallis $q$-entropy $S_q(\mathrm{Bern}(p))$, the l'Hôpital limit $\lim_{q \to 1} S_q(\mathrm{Bern}(p)) = H(\mathrm{Bern}(p))$, the quadratic identity $S_2(\mathrm{Bern}(p)) = H_e(p)$, non-negativity, boundary vanishing, and strict concavity on $[0, 1]$ for all $q > 0$.
- **Tsallis $q$-Entropy F-Statistic & Bounds** (`Papers.arxiv_2511_03063.TsallisFStat`): pooled allele frequency $\bar{p}$, weighted allele-frequency variance $\mathrm{Var}_w(p)$, Wright's heterozygosity partition $H_T - H_S = 2\,\mathrm{Var}_w(p)$ and fixation index $F_{\mathrm{ST}}$, per-locus totals $S_q^{\mathrm{total}}$ and $S_q^{\mathrm{within}}$, absolute $q$-differentiation $\Delta_q$, relative statistic $F_q$, genome-wide micro-averaged $F_q$, Jensen–Tsallis non-negativity $\Delta_q \ge 0$, $[0, 1]$ bounds $0 \le F_q \le 1$, equality rigidity characterizations, and the $q = 2$ reduction $F_2 = F_{\mathrm{ST}}$.
- **Shannon Differentiation & Mutual Information at $q = 1$** (`Papers.arxiv_2511_03063.ShannonMutualInfo`): construction of the joint allele–population probability distribution and measure $\rho_\ell$ on `Fin 2 × ι`, marginal identifications, and proofs that $\Delta_1(\ell) = I(X_\ell; Y) = H(X_\ell) - H(X_\ell \mid Y)$ equals both mutual information and weighted Jensen–Shannon divergence, so $F_1(\ell) = I(X_\ell; Y) / H(X_\ell)$.
- **One-vs-Rest (OVR) and Leave-One-Out (LOO) Attribution** (`Papers.arxiv_2511_03063.OvrAndLoo`): equal-weight One-vs-Rest $F_q^{\mathrm{OVR}}$ ($[0, 1]$ bounds, zero-differentiation iff condition, $q = 2$ identity $\Delta_2^{\mathrm{OVR}} = \frac{1}{2}(p_A - p_B)^2$, and $q = 1$ reduction $\Delta_1^{\mathrm{OVR}} = D_{\mathrm{JS}}(\mathrm{Bern}(p_A) \parallel \mathrm{Bern}(p_B))$), regional $F_q^{(\mathcal{R})}$, Leave-One-Out influence $\Delta F_q(c) = F_q^{(\mathcal{R})} - F_q^{(\mathcal{R} \setminus \{c\})}$ ($[-1, 1]$ bounds, homogenizer theorem $\Delta F_q(c) \le 0$ when $c$ matches the complement mean, structure-driver theorem $\Delta F_q(c) > 0$ when $\mathcal{R} \setminus \{c\}$ is homogeneous and $c$ differs), and concrete 3-population, 2-locus panel instantiations.

## Module Map

- `Papers/arxiv_2511_03063.lean` — Root umbrella importing all paper modules.
- `Papers/arxiv_2511_03063/BinaryEntropy.lean` — Biallelic heterozygosity, Shannon entropy, Tsallis $q$-entropy, l'Hôpital limit at $q = 1$, and concavity on $[0, 1]$.
- `Papers/arxiv_2511_03063/TsallisFStat.lean` — Multi-population Tsallis $q$-entropy F-statistics, Jensen–Tsallis bounds, rigidity, and $q = 2$ reduction to Wright's $F_{\mathrm{ST}}$.
- `Papers/arxiv_2511_03063/ShannonMutualInfo.lean` — Joint allele–population distribution and $q = 1$ reduction to mutual information and weighted Jensen–Shannon divergence.
- `Papers/arxiv_2511_03063/OvrAndLoo.lean` — One-vs-Rest $F_q^{\mathrm{OVR}}$, Leave-One-Out influence $\Delta F_q(c)$, and concrete panel witnesses.
- `## Formalization Notes` — Formalization notes and source discrepancies.
