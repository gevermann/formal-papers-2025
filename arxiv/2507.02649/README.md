# Restricted Quasiconvexity Isometry Property for Symmetric $\alpha$-Stable Random Matrices

Lean 4 formalization of Sunder Ram Krishnan, *Restricted Quasiconvexity Isometry Property for Symmetric $\alpha$-Stable Random Matrices* (`arXiv:2507.02649`, `sample.tex`), verified completely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

These notes record two discrepancies identified when formalizing Sunder Ram Krishnan, *Restricted Quasiconvexity Isometry Property for Symmetric $\alpha$-Stable Random Matrices* (`arXiv:2507.02649`, `sample.tex`).

### 1. Omitted Concentration Sample-Size Threshold $M > M_0$ in Theorem 3.1

- **Location**: `sample.tex`, Theorem 3.1 (`RQIP Theorem`, lines 433–439).
- **Note**: Lemma 2.2 (Concentration of Empirical Fractional Moments, lines 228–235) establishes the empirical fractional moment tail bound $\mathbb{P}\left(\left|\frac{1}{M}\sum_{i=1}^M Y_i - \mathbb{E}[Y_i]\right| > \varepsilon\right) \le C_{\mathrm{con}} M^{-c_{\mathrm{con}}}$ for $M > M_0(\varepsilon, \alpha, p, \gamma)$. In the proof of Theorem 3.1 (lines 444, 462, and 481), the argument explicitly invokes Lemma 2.2 with $M > M_0(\frac{\delta}{3} C_{\alpha,p}\gamma^p, \alpha, p, \gamma)$, assuming in line 462 that the displayed sample-complexity inequality automatically forces $M \gg M_0$. However, in Lemma 2.2 the constants $(C_{\mathrm{con}}, c_{\mathrm{con}})$ are independent of $\varepsilon$ (and hence of $\delta$); for any valid Lemma 2.2 witness pair $(C_{\mathrm{con}}, c_{\mathrm{con}})$ with sufficiently small $C_{\mathrm{con}} > 0$ (achieved by choosing $M_0$ correspondingly large), the threshold
  $$M \ge \left(\frac{2 C_{\mathrm{con}}}{\eta} C_{\mathrm{net}}^k \left(\frac{3 (2k)^{1 - p/\alpha}}{\delta}\right)^{k/p} \left(\frac{eN}{k}\right)^k\right)^{1/c_{\mathrm{con}}}$$
  admits $M = 1$, for which a $1 \times 1$ $S\alpha S(1)$ matrix fails $(\delta, 1)$-RQIP with probability strictly greater than $\eta$.
- **Counterexample and formalization**:
  - `Papers.arxiv_2507_02649.rqip_threshold_omitted_counterexample` (`Papers/arxiv-2507.02649/MainTheorem.lean`) constructs an explicit witness at $(\alpha, \gamma, p, \delta, k, N) = (1/2, 1, 1/4, 1/2, 1, 1)$ with valid Lemma 2.2 constants $(C_{\mathrm{con}}, c_{\mathrm{con}})$ where $M = 1$ satisfies `rqipSampleThreshold` while failing $(1/2, 1)$-RQIP with probability strictly exceeding $\eta$.
  - `Papers.arxiv_2507_02649.rqip_theorem_explicit` and `Papers.arxiv_2507_02649.rqip_theorem` include the explicit hypothesis $M > M_0(\frac{\delta}{6} C_{\alpha,p}\gamma^p, \alpha, p, \gamma)$ from Lemma 2.2, under which Theorem 3.1 holds unconditionally.

### 2. Quantifier-Swap Step and $\ell_p$/$\ell_\alpha$ Support Factor in Step 3 of Theorem 3.1

- **Location**: `sample.tex`, Proof of Theorem 3.1, Step 3 (lines 481–496).
- **Note**: Given an arbitrary $k$-sparse unit vector $x \in \mathbb{B}_{\alpha,k}^N(1)$ and a net approximation $x_0 \in \mathcal{N}$ with $\|x - x_0\|_\alpha \le \varepsilon$, Step 3 sets $z = x - x_0$ and applies Lemma 2.2 to the single $x$-dependent vector $z$ (lines 481–486), obtaining an event of probability $1 - \eta_2$ for that fixed $z$, and then concludes (lines 494–496) that the resulting bound holds simultaneously for all $k$-sparse $x$ on a single event of probability at least $1 - (\eta_1 + \eta_2)$. Because $z = x - x_0$ varies over infinitely many directions as $x$ varies over $\mathbb{B}_{\alpha,k}^N(1)$, a union bound cannot be taken directly over all $z = x - x_0$.
- **Formalization**: Using subadditivity $|a + b|^p \le |a|^p + |b|^p$ for $0 < p < 1$ together with Hölder's inequality on the $2k$-sparse support of $z = x - x_0$ (which yields $\|z\|_p^p \le (2k)^{1 - p/\alpha} \|z\|_\alpha^p \le (2k)^{1 - p/\alpha} \varepsilon^p$ for $0 < p < \alpha$), we bound $\frac{1}{M}\|\Omega z\|_p^p$ uniformly over all $z$ with $\|z\|_\alpha \le \varepsilon$ by $(2k)^{1 - p/\alpha} \varepsilon^p \max_{1 \le j \le N} \frac{1}{M}\|\Omega e_j\|_p^p$ (`Papers.arxiv_2507_02649.isRQIPFor_of_net_and_axes`). Setting $\varepsilon = (\delta / (3 (2k)^{1 - p/\alpha}))^{1/p}$ and taking a union bound over $\mathcal{N} \cup \{e_1, \dots, e_N\}$ uses at most $|\mathcal{N}| + N \le 2 C_{\mathrm{net}}^k (3 (2k)^{1 - p/\alpha} / \delta)^{k/p} (eN/k)^k$ concentration events, yielding the repaired sample-complexity threshold `rqipSampleThreshold`.

## Source & Attribution

- **Title**: *Restricted Quasiconvexity Isometry Property for Symmetric $\alpha$-Stable Random Matrices*
- **Author(s)**: Sunder Ram Krishnan
- **Copyright**: Copyright © 2025 Sunder Ram Krishnan (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2507.02649v1 (`arXiv:2507.02649v1`; arXiv math.PR, 2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Mathematical Summary

Every definition, lemma, proposition, theorem, and proof step in `sample.tex` is formalized in `namespace Papers.arxiv_2507_02649` under standard Lean axioms:

- **Section 2 — Preliminaries**:
  - $\ell_\alpha$ quasi-norm $\|x\|_\alpha = \left(\sum_{j=1}^N |x_j|^\alpha\right)^{1/\alpha}$ for $0 < \alpha < 1$, homogeneity, coordinate domination, and the quasi-triangle inequality $\|x + y\|_\alpha \le 2^{1/\alpha - 1}(\|x\|_\alpha + \|y\|_\alpha)$.
  - Definition 2.1 (`IsRQIPFor` and `IsRQIP`): $(\delta, k)$-Restricted Quasiconvexity Isometry Property with canonical $S\alpha S(1)$ fractional moment constant $C_{\alpha,p} = \mathbb{E}[|Z|^p]$, reduction to the sparse $\ell_\alpha$ unit sphere $\mathbb{B}_{\alpha,k}^N(1)$, and non-vacuity witnesses.
  - Linear-combination stability law: for independent $\omega_1, \dots, \omega_N \sim S\alpha S(\gamma)$ and fixed $x \in \mathbb{R}^N$, $\sum_{j=1}^N \omega_j x_j \sim S\alpha S(\gamma \|x\|_\alpha)$ with $p$-th absolute moment $C_{\alpha,p}(\gamma \|x\|_\alpha)^p$ for $0 < p < \alpha$.
  - Lemma 2.2 (`concentration_empirical_frac_moment_explicit` and `concentration_empirical_frac_moment`): truncation concentration inequality for empirical fractional $p$-moments of i.i.d. $S\alpha S(\gamma)$ variables via Hoeffding's inequality on bounded truncations $Y_i^{\le T}$ and Markov's inequality with power-law tail integration on tail truncations $Y_i^{> T}$.
  - Lemma 2.3 (`exists_lpBall_net` and `exists_sparseLpBall_net`): volumetric packing and greedy maximal $\epsilon$-separated net bound $\left(C_{\mathrm{net}}(\alpha)/\epsilon\right)^k \binom{N}{k}$ for the sparse $\ell_\alpha$ unit ball $\mathbb{B}_{\alpha,k}^N$, where $C_{\mathrm{net}}(\alpha) = 2(2^{1/\alpha - 1})^2 + 2^{1/\alpha - 1}$.
- **Section 3 — RQIP Theorem**:
  - Binomial estimate $\binom{N}{k} \le (eN/k)^k$ (`choose_le_exp_mul_div_pow`), deterministic $\epsilon$-net and coordinate-axis perturbation argument (`isRQIPFor_of_net_and_axes`), sample complexity bound Theorem 3.1 (`rqip_theorem_explicit` and `rqip_theorem`, paired with the concentration threshold $M > M_0$ from Lemma 2.2), and a witness (`rqip_threshold_omitted_counterexample`) showing the necessity of the $M > M_0$ hypothesis; see `## Formalization Notes`.

## Module Map

| Module | Contents |
|:--- |:--- |
| `Papers/arxiv-2507.02649.lean` | Top-level export module for `Papers.arxiv_2507_02649` |
| `Papers/arxiv-2507.02649/Basic.lean` | $\ell_\alpha$ quasi-norm, quasi-triangle inequality, sparse $\ell_\alpha$ ball/sphere, $S\alpha S(1)$ moment constant $C_{\alpha,p}$, Definition 2.1 (`IsRQIPFor`, `IsRQIP`), sphere equivalence, and non-vacuity witnesses |
| `Papers/arxiv-2507.02649/Concentration.lean` | Linear combination stability law, row independence, power-law tail decay, truncated moment decay, Hoeffding/Markov bounds, and Lemma 2.2 |
| `Papers/arxiv-2507.02649/Covering.lean` | Volumetric packing bound on $\mathbb{B}_\alpha^k$ and combinatorial union over $\binom{N}{k}$ supports for Lemma 2.3 |
| `Papers/arxiv-2507.02649/MainTheorem.lean` | Binomial bound $\binom{N}{k} \le (eN/k)^k$, deterministic net-and-axes perturbation bound, Theorem 3.1, and omitted-threshold witness |
| `## Formalization Notes` | Formalization notes and statement discrepancies in `arXiv:2507.02649` |
