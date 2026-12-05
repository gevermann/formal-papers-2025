# $J$-Class Weighted Translations on Locally Compact Groups

Lean 4 formalization of *"$J$-class weighted translations on locally compact groups"*
(`arXiv:2506.04730v2`, compiled source `jvectoronLCG-77-arxiv.tex`),
verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero
`sorry`s.

## Formalization Notes

The notes below document mathematical conventions and proof details for A. R. Imanzadeh Fard,
M. R. Azimi, and I. Akbarbaglu, *"$J$-class weighted translations on locally compact groups"*,
`arXiv:2506.04730v2` (`jvectoronLCG-77-arxiv.tex`).

### 1. Weight Boundedness ($\omega \in L^\infty(G)$) and Historical Context from v1 Example 2.7

- **Compiled location**: Section 1 (`jvectoronLCG-77-arxiv.tex`).
- **Note**: In `arXiv:2506.04730v2`, Section 1 assumes $\omega \in L^\infty(G)$ when defining the
  weighted translation operator $T_{a,\omega} : L^p(G) \to L^p(G)$ ($1 \le p < \infty$) by
  $(T_{a,\omega} f)(x) = \omega(x) f(x a^{-1})$. In Lean (`weightedTranslation` in
  `WeightedTranslation.lean`), we encode this upper-boundedness pointwise via
  `hω_bdd : BddAbove (Set.range ω)`, which is sufficient for $T_{a,\omega}$ to define a bounded
  linear operator on $L^p(G, \mu)$ for all $1 \le p < \infty$.
- **Historical context (`v1` Example 2.7, removed in `v2`)**: In `arXiv:2506.04730v1`, Section 1
  omitted $\omega \in L^\infty(G)$ and included an Example 2.7 on $G = (\mathbb{R}^+, \times)$
  with right Haar measure $dx / x$, $a = 1/2$, and $\omega(x) = \exp(x)$. Because $\exp$ is
  unbounded above, $T_{1/2, \exp}$ does not map $L^p(\mathbb{R}^+, dx / x)$ into itself (as
  witnessed by $f(x) = \exp(-x / 2) \mathbf{1}_{(1, \infty)}(x)$). Although `v2` removed
  Example 2.7, `Papers/arxiv-2506.04730/Examples.lean` retains both the formalized counterexample
  `Papers.arxiv_2506_04730.example27_unbounded_exp_not_memLp` and the bounded-weight
  realization `Papers.arxiv_2506_04730.example27Repaired_extendedLimitSet_zero_eq_univ_and_not_isHypercyclic`
  with $\omega(x) = 1 + x / (1 + x)$ as historical context.

### 2. Proof Notes for Theorems 2.1 and 2.4

- **Theorem 2.1 (`jvectoronLCG-77-arxiv.tex`, Section 2)**: The proof begins by picking a nonzero
  $J$-vector $f \in L^p(G)$; in general, a $J$-class operator may have $0$ as its only $J$-vector
  ($J_{T_{a,\omega}}(0) = L^p(G)$). In `Papers.arxiv_2506_04730.isJClass_weightedTranslation_necessity`
  (`AperiodicCriteria.lean`), the statement holds unconditionally for all $J$-class operators by
  handling $f = 0$ (`step_of_isJVector_zero`) and $f \ne 0$ (`step_of_isJVector_ne_zero`) separately.
- **Theorem 2.4 (`jvectoronLCG-77-arxiv.tex`, Section 2)**: In `v2`, Theorem 2.4 assumes
  $1/\omega \in L^\infty(G)$ so that the global inverse-shift operator
  $S_{a,\omega}(h)(x) = h(xa)/\omega(xa)$ is bounded on $L^p(G)$ in the reverse implication
  $\text{(ii)} \Rightarrow \text{(i)}$. The Lean formalization
  (`Papers.arxiv_2506_04730.extendedLimitSet_zero_eq_univ_iff_of_isOfFinOrder` in
  `TorsionCriteria.lean`) proves the equivalence without requiring any global positive lower bound
  on $\omega$, by constructing the approximating vectors directly on the compact subset
  $E \subseteq F$ where $\omega_\gamma(x)^q \ge 2$ almost everywhere.

## Source & Attribution

- **Title**: *$J$-class weighted translations on locally compact groups*
- **Author(s)**: A. R. Imanzadeh Fard, M. R. Azimi, I. Akbarbaglu
- **Copyright**: Copyright © 2025 A. R. Imanzadeh Fard, M. R. Azimi, I. Akbarbaglu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2506.04730 (`arXiv:2506.04730v2`); arXiv math.FA (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

This formalization covers all definitions, theorems, corollaries, remarks, examples, and figure-based
constructions in Sections 1–3 of `arXiv:2506.04730v2`:

1. **General $J$-sets and $J$-class operators**: point limit sets $L_T(x)$, extended limit sets
   $J_T(x)$, $J$-vectors ($J_T(x) = X$), and $J$-class continuous linear operators on topological
   modules and normed spaces, including neighborhood characterizations on first-countable spaces,
   closedness, forward $T$-invariance, the implication from hypercyclicity to $J$-class, and the
   collapse $J_T(x) = L_T(x)$ for power-bounded operators.
2. **Weighted translations on $L^p(G, \lambda)$ ($1 \le p < \infty$)**: elements passing through
   compact subsets, forward and inverse backward weight products $\omega_m(x)$ and
   $\tilde{\omega}_m(x)$, the bounded linear weighted translation operator
   $T_{a,\omega} f(x) = \omega(x) f(x a^{-1})$ on $L^p(G, \lambda)$ (with pointwise
   upper-boundedness of $\omega$; see `## Formalization Notes`), iterate formulas, right-Haar inner
   regularity, and compactly supported simple-function density in $L^p(G, \lambda)$.
3. **Necessary and sufficient $J$-class criteria**:
   - Necessary exhaustion condition when $a$ passes through compact subsets (Theorem 2.1) and
     forward weight decay on level sets of nonzero $J$-vectors (Remark 2.2).
   - Sufficient condition for $\chi_K$ to be a $J$-vector and $T_{a,\omega}$ to be $J$-class
     (Theorem 2.3).
   - Equivalent criteria for $J_{T_{a,\omega}}(0) = L^p(G)$ and $0 \in J_{T_{a,\omega}}(0)^\circ$
     for torsion elements (Theorem 2.4 and Corollary 2.5) and for elements passing through compact
     subsets (Theorem 2.6 and Theorem 2.8).
4. **Concrete realizations**:
   - Example 2.9 on $(\mathbb{R}, +)$ with piecewise weight $w$, showing
     $J_{T_{a,w}}(0) = L^p(\mathbb{R})$ while $T_{a,w}$ is not hypercyclic.
   - Example 2.10 and Figure 1 (`a.eps`) on $(\mathbb{R}, +)$, proving that
     $\chi_{[0, 1/4]}$ is a nonzero $J$-vector for the $2$-periodic sawtooth weighted translation
     $T_{2,\omega}$ while $T_{2,\omega}$ is not hypercyclic.
   - Non-separable realization on $\mathrm{Multiplicative}\,(\mathbb{R} \to_0 \mathbb{Z})$
     (Remark 2.7 and Section 3) and finite-order realization on $\mathbb{Z}/2\mathbb{Z}$
     (Section 3).
   - Historical `v1` Example 2.7 counterexample on $(\mathbb{R}^+, \times)$ with Haar measure
     $dx / x$ (showing $\omega(x) = \exp(x)$ does not preserve $L^p(\mathbb{R}^+, dx / x)$) and
     bounded-weight realization with $\omega(x) = 1 + x / (1 + x)$ (see `## Formalization Notes`).

## Module Map

| Module | Contents |
|:--- |:--- |
| `PaperLib.Dynamics.LinearDynamics.Chaos.JClass` | General $L_T(x)$, $J_T(x)$, `Dynamics.IsJVector`, `Dynamics.IsJClass`, neighborhood characterizations, closedness, invariance, hypercyclicity vs. power-boundedness |
| `Papers.arxiv_2506_04730.WeightedTranslation` | `PassesThroughCompacts`, `forwardWeightProd`, `invBackwardWeightProd`, `weightedTranslation`, iterate formulas, right-Haar inner regularity, compact simple-function density |
| `Papers.arxiv_2506_04730.AperiodicCriteria` | Theorem 2.1 (`isJClass_weightedTranslation_necessity`) and Remark 2.2 (`forwardWeightProd_essSup_tendsto_zero_of_isJVector`) |
| `Papers.arxiv_2506_04730.AperiodicSufficiency` | Theorem 2.3 (`isJVector_indicator_of_weight_conditions`, `isJClass_of_weight_conditions`), Theorem 2.6 (`extendedLimitSet_zero_eq_univ_iff_of_passesThroughCompacts`), Theorem 2.8 (`zero_mem_interior_extendedLimitSet_zero_iff`) |
| `Papers.arxiv_2506_04730.TorsionCriteria` | Theorem 2.4 (`extendedLimitSet_zero_eq_univ_iff_of_isOfFinOrder`) and Corollary 2.5 (`zero_mem_interior_extendedLimitSet_zero_iff_of_isOfFinOrder`) |
| `Papers.arxiv_2506_04730.Examples` | Example 2.9, historical `v1` Example 2.7 counterexample & bounded repair, non-separable $L^p$ realization (Remark 2.7), and $\mathbb{Z}/2\mathbb{Z}$ torsion realization (Section 3) |
| `Papers.arxiv_2506_04730.ExamplesSawtooth` | Example 2.10 and Figure 1 (`sawtoothWeight`, `example28_isJVector_indicator`, `example28_not_isHypercyclic`) |
| `Papers.arxiv_2506_04730` | Top-level re-export module for all paper declarations |
