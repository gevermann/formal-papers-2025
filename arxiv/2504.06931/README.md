# Centered Takagi–van der Waerden Functions and Their Lipschitz Derivatives

Lean 4 formalization of Oleksandr V. Maslyuchenko and Ziemowit M. Wójcicki, *Centered Takagi--van der Waerden functions and their Lipschitz derivatives* (`arXiv:2504.06931v1`), verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

The notes below record mathematical discrepancies identified in the compiled LaTeX source `centeredTW.tex` (`arXiv:2504.06931v1`) during formalization, together with compiling Lean counterexamples and amended statements inside `namespace Papers.arxiv_2504_06931`.

---

### 1. Punctured Lower-Limit Comparison for $\mathrm{lip}\, f(x)$ (Section 2, lines 405–407)

- **Source location**: `centeredTW.tex`, Section 2, lines 405–407 (`arXiv:2504.06931v1`).
- **Note**: For a general metric space $X$, a function $f \colon X \to \mathbb{R}$, and a point $x \in X$, the source displays the unscaled inequality
  $$\liminf_{u \to x} \frac{|f(u) - f(x)|}{d(u, x)} \le \mathrm{lip}\, f(x).$$
  Because $\mathrm{lip}\, f(x) = \liminf_{r \to 0^+} \frac{1}{r} \sup_{u \in B(x, r)} |f(u) - f(x)|$ normalizes by the ball radius $r$ rather than $d(u, x)$, the supremum over $u \in B(x, r)$ scales down by the pointwise hermeticity $H(X, x) = \liminf_{r \to 0^+} \frac{1}{r} \sup_{u \in B(x, r)} d(u, x) \in [0, 1]$. Consequently, the unscaled inequality holds when $H(X, x) = 1$ (in particular, in every nontrivial real normed space), whereas for general metric spaces—even compact, perfect, hermetic subspaces of $\mathbb{R}$—the sharp lower bound carries the factor $H(X, x)$:
  $$H(X, x) \cdot \liminf_{u \to x} \frac{|f(u) - f(x)|}{d(u, x)} \le \mathrm{lip}\, f(x).$$
- **Lean counterexample**: In [`Hermeticity.lean`](Papers/arxiv_2504_06931/Hermeticity.lean), `ShellSpace` denotes the compact, perfect, hermetic subspace
  $$X = \{0\} \cup \bigcup_{n=0}^{\infty} \left[\frac{1}{3^{n+1}}, \frac{2}{3^{n+1}}\right] \subseteq \mathbb{R}$$
  (`isCompact_shellSet`, `derivedSet_shellSpace_eq_univ`, `isHermetic_shellSpace`, with $H(X) \ge 1/3$). For the continuous inclusion $f(u) = u$ at $x = 0$, every $u \in X \setminus \{0\}$ has $|f(u) - f(0)| / |u - 0| = 1$, so the punctured lower limit equals $1$ (`liminf_punctured_shellInclusion_shellZero`), while at scales $r = 3^{-(n+1)}$ we have $\mathrm{Lip}^r f(0) \le 2/3$, giving $\mathrm{lip}\, f(0) \le 2/3 < 1$ (`littleLipDeriv_shellInclusion_shellZero_le`, `not_liminf_punctured_le_littleLipDeriv_shellInclusion`).
- **Formalized statement**: `ofReal_hermeticityAt_mul_liminf_punctured_le_littleLipDeriv` proves the sharp scaled inequality on arbitrary metric spaces, and `liminf_punctured_le_littleLipDeriv_of_normedSpace` recovers the unscaled inequality on every nontrivial real normed space. This Section 2 remark is illustrative only and does not affect the proofs of Theorems 4.1, 4.2, 5.4, or 5.5.

---

### 2. Rescaled Separation Step in the Proof of Theorem 5.4 (Section 5, lines 868–900)

- **Source location**: `centeredTW.tex`, Section 5, proof of Theorem 5.4, lines 868–900 (`arXiv:2504.06931v1`).
- **Note**: Given a hermetic metric space $X$ and $a > b > 1 + 8 / H(X)$, the proof selects $\alpha > 0$ such that
  $$\frac{1}{b - 1} + \frac{2b}{\alpha(a - b)} < \frac{H(X)}{8},$$
  sets $\varepsilon_n = \alpha / a^n$, and applies Lemma 5.3 to $E = S_n$ inside $Y = G_n = B(A, c / a^n)$ at scale $\varepsilon = \varepsilon_n$ to obtain $u \in \overline{B}(x, \varepsilon_n) \subseteq G_n$ satisfying $|d(u, S_n) - d(x, S_n)| \ge \lambda \varepsilon_n / 8$. However, by definition (line 500), $S_n$ is maximal $(1 / a^n)$-separated in $G_n$ rather than maximal $(\alpha / a^n)$-separated. Since $S_n$ is $(1 / a^n)$-dense in $G_n$, every $u, x \in G_n$ satisfies $0 \le d(u, S_n), d(x, S_n) < 1 / a^n$, so $|d(u, S_n) - d(x, S_n)| < 1 / a^n$. Whenever $\alpha > 8 / \lambda$ (which occurs whenever $a - b$ is small), we have $1 / a^n < \lambda \varepsilon_n / 8$, so no $u \in G_n$ can satisfy the displayed inequality.
- **Lean counterexample**: In [`HermeticProblem.lean`](Papers/arxiv_2504_06931/HermeticProblem.lean), `not_exists_mem_twOpenBall_abs_infDist_sub_ge_of_gt_eight_div` proves that for any metric space $X$, any $(1 / a^n)$-separated maximal sequence $S_n$ in $G_n = B(A, c / a^n)$, any $x \in G_n$, and any $\alpha > 8 / \lambda$ ($\lambda > 0$), no $u \in G_n$ satisfies $\lambda (\alpha / a^n) / 8 \le |d(u, S_n) - d(x, S_n)|$; `not_exists_mem_twOpenBall_abs_infDist_sub_ge_real_zero` instantiates this obstruction concretely on $X = \mathbb{R}$, $A = [0, 1]$, $n = 0$, $x = 0$, $\lambda = 1/2$, and $\alpha = 17 > 16$.
- **Formalized statement**: Restricting Theorem 5.4 to the $\alpha = 1$ parameter regime
  $$\frac{1}{b - 1} + \frac{2b}{a - b} < \frac{H(X)}{8}$$
  aligns $\varepsilon_n = 1 / a^n$ with the separation scale of $S_n$, and `exists_pos_forall_isCenteredTW_littleLipInfSet_eq` proves that for every $c \ge 2$ (in particular, $c = 2 > 0$) and every centered Takagi–van der Waerden function $f$ of type $(a, b, c)$ centered at $A$, $\ell^\infty(f) = L^\infty(f) = \mathbb{L}^\infty(f) = A$. Moreover, Theorem 5.5 (`isClosed_and_subset_derivedSet_iff_exists_littleLipInfSet_localLipInfSet_bigLipInfSet`) holds unconditionally as stated by choosing $b = 1 + 16 / H(X)$ and $a = b + 64b / H(X)$, which satisfy $\frac{1}{b - 1} + \frac{2b}{a - b} = \frac{3 H(X)}{32} < \frac{H(X)}{8}$.

## Source & Attribution

- **Title**: *Centered Takagi--van der Waerden functions and their Lipschitz derivatives*
- **Author(s)**: Oleksandr V. Maslyuchenko, Ziemowit M. Wójcicki
- **Copyright**: Copyright © 2025 Oleksandr V. Maslyuchenko, Ziemowit M. Wójcicki (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2504.06931 (`arXiv:2504.06931v1`); arXiv math.FA (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Formalization Summary

This formalization covers all compiled definitions, remarks, propositions, and theorems in Sections 2–5 of `centeredTW.tex` (`arXiv:2504.06931v1`) under standard Lean axioms:

- **Section 2 (`Preliminaries.lean`)**: Formalizes the scale-$r$ Lipschitz slope $\mathrm{Lip}^r f(x)$, global and restricted Lipschitz seminorms, big, little, and local Lipschitz derivatives ($\mathrm{Lip}\, f$, $\mathrm{lip}\, f$, $\mathbb{L}\mathrm{ip}\, f$), punctured upper-limit equivalence, vanishing at isolated points, the infinity sets $L^\infty(f)$, $\ell^\infty(f)$, and $\mathbb{L}^\infty(f)$, sensitivity of $\ell^\infty(f)$ under passage to the topologically equivalent cubic metric $|x^3 - y^3|$ on $\mathbb{R}$, and Proposition 2.1 (closedness of $\mathbb{L}^\infty(f)$, $G_\delta$ classification of $L^\infty(f)$, and $F_{\sigma\delta}$ classification of $\ell^\infty(f)$ for continuous $f$).
- **Section 3 (`CenteredTW.lean`)**: Formalizes $\varepsilon$-dense, $\varepsilon$-separated, and maximal $\varepsilon$-separated subsets (in $X$ and relative to $G \subseteq X$), Remark 3.1, Zorn extension from any $\varepsilon$-separated seed (Proposition 3.2), equivalence of maximality and $\varepsilon$-density (Proposition 3.3), recursive construction of monotone centered Takagi–van der Waerden sequences and functions of type $(a, b, c)$, and Proposition 3.4 (continuity, uniform bounds, exterior vanishing of remainders, and partial-sum Lipschitz estimates).
- **Section 4 (`BigLocalProblem.lean`)**: Formalizes exterior finiteness of $\mathbb{L}\mathrm{ip}\, f$, Theorem 4.1 ($L^\infty(f) = \mathbb{L}^\infty(f) = A$ for monotone centered Takagi–van der Waerden functions with $a > b > 2$ and $c \ge 1$), and Theorem 4.2 (characterization of subsets $A \subseteq X$ with $L^\infty(f) = \mathbb{L}^\infty(f) = A$ as closed subsets without isolated points).
- **Section 5 (`Hermeticity.lean`, `HermeticProblem.lean`)**: Formalizes pointwise and global hermeticity $H(X, x)$ and $H(X)$, hermeticity of real normed vector spaces and open subspaces (Remark 5.1), canonical choice-free radius of hermeticity (Proposition 5.2), maximal separation oscillation (Lemma 5.3), the sharp $H(X, x)$-scaled punctured lower-limit comparison for $\mathrm{lip}\, f(x)$ with its compact perfect hermetic counterexample (`ShellSpace`), Theorem 5.4 in the aligned $\alpha = 1$ parameter regime $1 / (b - 1) + 2b / (a - b) < H(X) / 8$ (see `## Formalization Notes`), Theorem 5.5 (unconditional characterization of closed subsets without isolated points in hermetic metric spaces as sets of the form $\ell^\infty(f) = \mathbb{L}^\infty(f) = L^\infty(f)$), and specializations to real normed vector spaces.

## File Map

| Module | Source Section | Key Declarations |
|:--- |:--- |:--- |
| [`Preliminaries.lean`](Papers/arxiv_2504_06931/Preliminaries.lean) | Section 2 | `lipAtScale`, `bigLipDeriv`, `littleLipDeriv`, `localLipDeriv`, `bigLipInfSet`, `littleLipInfSet`, `localLipInfSet`, `CubicReal`, `isClosed_localLipInfSet_and_isGδ_and_isFσδ` |
| [`CenteredTW.lean`](Papers/arxiv_2504_06931/CenteredTW.lean) | Section 3 | `IsEpsDense`, `IsMaxEpsSeparated`, `IsMaxEpsSeparatedIn`, `exists_isMaxEpsSeparatedIn_superset`, `isMaxEpsSeparated_iff_isEpsDense`, `IsCenteredTW`, `IsMonotoneCenteredTW`, `exists_isMonotoneCenteredTW`, `isCenteredTWSeq_continuous_bounds_and_lipschitz` |
| [`BigLocalProblem.lean`](Papers/arxiv_2504_06931/BigLocalProblem.lean) | Section 4 | `localLipInfSet_subset_of_isCenteredTW`, `bigLipInfSet_eq_and_localLipInfSet_eq_of_isMonotoneCenteredTW`, `isClosed_and_subset_derivedSet_iff_exists_localLipInfSet_bigLipInfSet` |
| [`Hermeticity.lean`](Papers/arxiv_2504_06931/Hermeticity.lean) | Section 5 (Part 1) | `hermeticityAt`, `hermeticity`, `IsHermetic`, `isHermetic_of_normedSpace`, `IsHermetic.isOpen_subtype`, `hermeticRadius`, `exists_mem_closedBall_abs_infDist_sub_ge_in`, `ofReal_hermeticityAt_mul_liminf_punctured_le_littleLipDeriv`, `ShellSpace` |
| [`HermeticProblem.lean`](Papers/arxiv_2504_06931/HermeticProblem.lean) | Section 5 (Part 2) | `subset_littleLipInfSet_of_isCenteredTW_of_lt_hermeticity`, `exists_pos_forall_isCenteredTW_littleLipInfSet_eq`, `isClosed_and_subset_derivedSet_iff_exists_littleLipInfSet_localLipInfSet_bigLipInfSet`, `isClosed_iff_exists_littleLipInfSet_eq_of_normedSpace`, `exists_centeredTW_littleLipInfSet_unitInterval` |
| [`Papers/arxiv_2504_06931.lean`](Papers/arxiv_2504_06931/) | All sections | Root export umbrella re-exporting all five modules |
