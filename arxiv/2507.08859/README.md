# Formalization of `arXiv:2507.08859v1`

## Source & Attribution

- **Title**: *A Mixed Problem for the Wave Equation in a Curvilinear Half-Strip with Discontinuous Initial Data*
- **Author(s)**: Viktor I. Korzyuk, Jan V. Rudzko, Vladislav V. Kolyachko
- **Copyright**: Copyright © 2025 Viktor I. Korzyuk, Jan V. Rudzko, Vladislav V. Kolyachko (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2507.08859 (`arXiv:2507.08859v1`); DOI: https://doi.org/10.29235/1561-2430-2025-61-3-183-194; Proceedings of the National Academy of Sciences of Belarus. Physics and Mathematics Series, 2025, vol. 61, no. 3, pp. 183-194
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Overview

This directory formalizes the entire mathematical development of Korzyuk, Rudzko, and Kolyachko (`arXiv:2507.08859v1`, compiled source `KRK_preprint_vesti.tex`) for the one-dimensional inhomogeneous wave equation

$$\partial_t^2 u(t, x) - a^2 \partial_x^2 u(t, x) = f(t, x)$$

in the planar curvilinear half-strip $Q = \{(t, x) \in \mathbb{R}^2 : 0 < t \wedge \gamma(t) < x < l\}$ subject to initial conditions $u(0, x) = \varphi(x)$, $\partial_t u(0, x) = \psi(x)$ on $[0, l]$ with a jump discontinuity in the initial velocity $\psi$ at $x = l$, a Dirichlet condition $u(t, \gamma(t)) = \mu_1(t)$ on the moving left boundary $x = \gamma(t)$ ($|\gamma'(t)| < a$, $\gamma(0) = 0$), and a second-order dynamic boundary condition $(\partial_t^2 + b \partial_x) u(t, l) = \mu_2(t)$ on the fixed right boundary $x = l$.

## Module Map

- [`Papers/arxiv_2507_08859.lean`](Papers/arxiv_2507_08859/): Root umbrella module re-exporting all 13 submodules.
- [`CurvilinearDomain.lean`](Papers/arxiv_2507_08859/CurvilinearDomain.lean): Planar half-strip $Q$ (`openStrip`) and $\overline{Q}$ (`closedStrip`), standing hypotheses (`IsCurvilinearHalfStrip`), Assertions 1–5, characteristic boundary maps $\gamma_\pm(t) = \gamma(t) \pm at$, their $C^2$ inverses $\Phi_+$ and $\Phi_-$, and characteristic epigraph characterizations.
- [`WaveParticular.lean`](Papers/arxiv_2507_08859/WaveParticular.lean): Wave operator $\square_a u = \partial_t^2 u - a^2 \partial_x^2 u$, d'Alembert representation and uniqueness up to constant shift on open rectangles, restricted derivatives on $\overline{Q}$, and the first-order right-boundary ODE solver `boundaryOdeSol`.
- [`DuhamelExtension.lean`](Papers/arxiv_2507_08859/DuhamelExtension.lean): Two-dimensional Duhamel integral `waveDuhamel`, Hestenes $C^1$ extension from $\overline{Q}$ to $\mathbb{R}^2$, and the $C^2(\overline{Q})$ inhomogeneous particular solution $w$ (`curvilinearParticularSol`) satisfying $\square_a w = f$ and $w(0, x) = \partial_t w(0, x) = 0$.
- [`PiecewiseGluing.lean`](Papers/arxiv_2507_08859/PiecewiseGluing.lean): Recursive sequence gluing (`glueRightSeq`, `glueLeftSeq`) and sharp $C^0$ and $C^2$ matching criteria across adjacent knot intervals.
- [`CharacteristicReflections.lean`](Papers/arxiv_2507_08859/CharacteristicReflections.lean): Characteristic reflection sequences $r_i$ and $l_i$, knots (`knotG`, `knotP`), characteristic intervals (`charIntervalG`, `charIntervalP`), boundary reflection mappings, and the tridiagonal characteristic cell decomposition (`partCell`, `interiorCell`, `closedCell`).
- [`CharacteristicCells.lean`](Papers/arxiv_2507_08859/CharacteristicCells.lean): Topological closures and `UniqueDiffOn` regularity for all tridiagonal closed characteristic cells $\overline{Q}_{i,j}$.
- [`CellDAlembert.lean`](Papers/arxiv_2507_08859/CellDAlembert.lean): Closed-cell $C^2$ d'Alembert decomposition (`exists_dAlembert_on_closedCell`) on every closed characteristic cell.
- [`DiscontinuousPieces.lean`](Papers/arxiv_2507_08859/DiscontinuousPieces.lean): Recursive jump-carrying profile pieces $g_*^{(i)}$ and $p_*^{(j)}$ (Eqs. (35)–(37)), invariance under the auxiliary constant $C_*$, and global $C(\overline{Q})$ continuity of the discontinuous part $u_2$ (`discontinuousPart`).
- [`DiscontinuousPart.lean`](Papers/arxiv_2507_08859/DiscontinuousPart.lean): Cell-wise $C^2(\overline{Q}_{i,j})$ regularity of $u_2$, homogeneous wave equation on $Q \setminus \Gamma$, homogeneous initial/boundary conditions, conjugation jumps (Eqs. (31)–(33)), characteristic jump propagation, and uniqueness (`eq_discontinuousPart_of_isDiscontinuousSol`).
- [`AuxiliaryPieces.lean`](Papers/arxiv_2507_08859/AuxiliaryPieces.lean): Smoothness conditions (Eq. (23), `SmoothDataHyp`), corner compatibility conditions (Eqs. (25)–(28), `MatchingConds`), recursive smooth profile pieces $g^{(i)}$ and $p^{(j)}$, and invariance under the integration constant $C_1$ (Assertion 7, `auxSol_eq_zero_C1`).
- [`AuxiliaryJumps.lean`](Papers/arxiv_2507_08859/AuxiliaryJumps.lean): Global $C^2$ gluing of the auxiliary characteristic profiles $g$ and $p$ across all reflection knots (Assertion 6, `contDiffOn_two_auxProfiles_iff`).
- [`AuxiliaryProblem.lean`](Papers/arxiv_2507_08859/AuxiliaryProblem.lean): Existence, uniqueness, and necessity/sufficiency of the compatibility conditions for the $C^2(\overline{Q})$ auxiliary problem with $v = 0$ (Theorem 1, `existsUnique_classicalAuxSol_iff`), plus counterexamples to the unadjusted printed equations (26) and (28).
- [`MainResults.lean`](Papers/arxiv_2507_08859/MainResults.lean): Characteristic jump locus $\Gamma$ (`charSetΓ`), classical discontinuous solutions (Definition 1, `IsClassicalSol`), existence and parametric representation via jump constants $C^{(i)}$ (Theorem 2, `exists_classicalSol_iff`), non-uniqueness and uniqueness remarks (Remarks 1–2), physically correct longitudinal-impact jump constants (Eq. (44), `physicalJumpConst`), uniqueness of the physically correct solution (Theorem 3, `theorem3_physicallyCorrect`, `theorem3_unique`), and the formal refutation and odd-reflection repair of Assertion 8 (`printed_assertion_8_counterexample`, `assertion_8_repaired`).

## Source-to-Lean Theorem Index

| Paper Reference (`arXiv:2507.08859v1`) | Lean 4 Declaration (`Papers.arxiv_2507_08859`) |
| :--- | :--- |
| Section 1, $Q$ and $\overline{Q}$ | `openStrip`, `closedStrip`, `IsCurvilinearHalfStrip` |
| Section 2, Assertions 1–5 | `assertion_1_x_add_at_nonneg`, `assertion_2_existsUnique_gammaPlus`, `assertion_3_existsUnique_gammaMinus`, `assertion_4_existsUnique_charPlus_inter`, `assertion_5_existsUnique_charMinus_inter` |
| Section 2, Eqs. (6)–(7) | `gammaPlus`, `gammaMinus`, `phiPlus`, `phiMinus`, `derivWithin_phiPlus`, `derivWithin_derivWithin_phiPlus`, `derivWithin_phiMinus`, `derivWithin_derivWithin_phiMinus` |
| Section 3, Eqs. (23), (25)–(28) | `SmoothDataHyp`, `MatchingConds` |
| Section 3, Assertion 6 | `contDiffOn_two_auxProfiles_iff` |
| Section 3, Assertion 7 | `auxSol_eq_zero_C1` |
| Section 3, Theorem 1 | `auxSol_isClassicalAuxSol`, `unique_classicalAuxSol`, `existsUnique_classicalAuxSol_iff` |
| Section 4, Eqs. (31)–(33), (35)–(37) | `discontinuousPart`, `isDiscontinuousSol_discontinuousPart`, `eq_discontinuousPart_of_isDiscontinuousSol` |
| Section 4, Definition 1 | `IsClassicalSol` |
| Section 4, Theorem 2 | `classicalSol`, `classicalSol_isClassicalSol`, `classicalSol_eqOn_of_isClassicalSol`, `exists_classicalSol_iff` |
| Section 4, Remarks 1 & 2 | `remark1_even_pos_counterexample`, `remark2_unique_of_even_C` |
| Section 5, Eq. (44) & Theorem 3 | `physicalJumpConst`, `IsPhysicallyCorrectSol`, `theorem3_physicallyCorrect`, `theorem3_unique`, `theorem3_char_jumps` |
| Section 5, Assertion 8 | `assertion_8_repaired`, `printed_assertion_8_counterexample` |

## Scope & Notes

- Every mathematical definition, assertion, theorem, remark, and counterexample in Sections 1–5 of `arXiv:2507.08859v1` is formalized and proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
- Five minor typographical/index discrepancies in the source preprint are documented with formal counterexamples and sharp repairs in [Formalization Notes](#formalization-notes).

## Formalization Notes

During the formalization of Viktor I. Korzyuk, Jan V. Rudzko, and Vladislav V. Kolyachko, *"A Mixed Problem for the Wave Equation in a Curvilinear Half-Strip with Discontinuous Initial Data"* (`arXiv:2507.08859v1`, `KRK_preprint_vesti.tex`), five mathematical discrepancies were identified in the compiled text. Each item below cites its exact location in `arXiv:2507.08859v1`, explains the mathematical obstruction, and links to the formal counterexample and repaired statement in `namespace Papers.arxiv_2507_08859`.

### 1. Domain of $\Phi_-$ in Eq. (6) and Initial Boundary Point $\gamma(0) = 0$ (Section 1, Eq. (4); Section 2, Eq. (6), pp. 1–2)

- **Printed statement**: Section 1 states $\gamma(t) < l$ for $t \in [0, \infty)$ without explicitly listing $\gamma(0) = 0$ in Eq. (4), even though the initial segment at $t = 0$ is $[0, l]$ in Eq. (2) and the first characteristic reflection starts at $(r_0, \gamma(r_0)) = (0, 0)$ in Section 3 (p. 3, line 179). In Section 2, Eq. (6) (p. 2, line 147) writes the domain of $\Phi_-$ as $t \in [0, \infty)$.
- **Mathematical analysis**: Under $\gamma(0) = 0$ and $-a < \gamma'(t) < a$, the function $\gamma_-(t) = \gamma(t) - at$ satisfies $\gamma_-(0) = 0$ and $\gamma_-'(t) < 0$, so $\gamma_-$ maps $[0, \infty)$ bijectively onto $(-\infty, 0]$ (as stated in Assertion 3 and used in Eq. (15) where $\Phi_-$ is evaluated at $\gamma(t) - at \le 0$). Consequently, its inverse $\Phi_-$ has domain $(-\infty, 0]$ rather than $[0, \infty)$.
- **Formalization**: `IsCurvilinearHalfStrip` in [`CurvilinearDomain.lean`](Papers/arxiv_2507_08859/CurvilinearDomain.lean) includes `γ 0 = 0`, and `phiMinus` is formalized and differentiated on `Set.Iic 0` (`image_gammaMinus_Ici`, `assertion_3_existsUnique_gammaMinus`, `derivWithin_phiMinus`, `contDiffOn_two_phiMinus`).

### 2. Sign of $\gamma'(0)\varphi'(0)$ in the First-Order Compatibility Condition Eq. (26) (Section 3, Eq. (26), p. 4, line 267)

- **Printed statement**: Eq. (26) prints $+\gamma'(0)\varphi'(0)$ in the first-order compatibility condition along $x = \gamma(t)$ at $t = 0$:
  $$\mu_1'(0) - \psi(0) + \gamma'(0)\varphi'(0) = 0$$
  (formalized verbatim as `PrintedMatchingCond26` in [`AuxiliaryPieces.lean`](Papers/arxiv_2507_08859/AuxiliaryPieces.lean)).
- **Mathematical analysis**: Differentiating the boundary identity $u(t, \gamma(t)) = \mu_1(t)$ once at $t = 0$ using the chain rule gives $u_t(0, 0) + \gamma'(0) u_x(0, 0) = \psi(0) + \gamma'(0)\varphi'(0) = \mu_1'(0)$, so the true condition is $\mu_1'(0) - \psi(0) - \gamma'(0)\varphi'(0) = 0$ (as correctly printed in the formula for $\delta_1$ in Eq. (22), line 243).
- **Counterexample & repair**: [`AuxiliaryProblem.lean`](Papers/arxiv_2507_08859/AuxiliaryProblem.lean) proves `printed_matching_26_counterexample`, exhibiting smooth data ($a = l = b = 1$, $\gamma(t) = -t/2$, $\varphi(x) = x$, $\psi \equiv 0$, $\mu_1(t) = -t/2$, $\mu_2 \equiv 1$, $f \equiv 0$) and the genuine $C^2(\overline{Q})$ stationary solution $u(t, x) = x$, which satisfies `IsClassicalAuxSol` and `MatchingConds` while violating `PrintedMatchingCond26` ($-1 \ne 0$). The second conjunct of `MatchingConds` in [`AuxiliaryPieces.lean`](Papers/arxiv_2507_08859/AuxiliaryPieces.lean) uses the corrected sign `- derivWithin γ (Ici 0) 0 * derivWithin φ (Icc 0 l) 0`, under which Theorem 1 (`existsUnique_classicalAuxSol_iff`) holds as an equivalence.

### 3. Evaluation Point in the Right-Boundary Compatibility Condition Eq. (28) and $\rho_2$ in Eq. (22) (Section 3, Eqs. (22) and (28), p. 4, lines 247 and 269)

- **Printed statement**: Eq. (28) prints $b\varphi'(0)$ instead of $b\varphi'(l)$ in the compatibility condition at the right boundary $x = l$:
  $$\mu_2(0) - f(0, l) - b\varphi'(0) - a^2\varphi''(l) = 0$$
  (formalized verbatim as `PrintedMatchingCond28` in [`AuxiliaryPieces.lean`](Papers/arxiv_2507_08859/AuxiliaryPieces.lean), mirroring the same typo in Eq. (22) for $\rho_2$).
- **Mathematical analysis**: Evaluating the right-boundary condition $(\partial_t^2 + b\partial_x) u(t, l) = \mu_2(t)$ (Eq. (3), line 108) at $t = 0$ and substituting $\partial_t^2 u(0, l) = a^2 \partial_x^2 u(0, l) + f(0, l) = a^2\varphi''(l) + f(0, l)$ and $\partial_x u(0, l) = \varphi'(l)$ yields
  $$\mu_2(0) - f(0, l) - b\varphi'(l) - a^2\varphi''(l) = 0,$$
  so the derivative $\varphi'$ is evaluated at $x = l$ rather than $x = 0$.
- **Counterexample & repair**: [`AuxiliaryProblem.lean`](Papers/arxiv_2507_08859/AuxiliaryProblem.lean) proves `printed_matching_28_counterexample`, exhibiting smooth data ($a = l = b = 1$, $\gamma \equiv 0$, $\varphi(x) = x - x^2/2$, $\psi \equiv 0$, $\mu_1 \equiv 0$, $\mu_2 \equiv 0$, $f \equiv 1$) and the genuine $C^2(\overline{Q})$ stationary solution $u(t, x) = x - x^2/2$, which satisfies `IsClassicalAuxSol` and `MatchingConds` while violating `PrintedMatchingCond28` ($-1 \ne 0$). The fourth conjunct of `MatchingConds` in [`AuxiliaryPieces.lean`](Papers/arxiv_2507_08859/AuxiliaryPieces.lean) evaluates $\varphi'$ at $x = l$ (`b * derivWithin φ (Icc 0 l) l`), yielding Theorem 1 (`existsUnique_classicalAuxSol_iff`).

### 4. Index Range in Remarks 1 and 2 ($i \in \mathrm{Even}[\mathbb{N}]$ vs. $i \in \mathrm{Even}[\mathbb{N} \cup \{0\}]$) (Section 4, Remarks 1–2, p. 7, lines 387–394)

- **Printed statement**: Remarks 1 and 2 state that prescribing the jump constants $C^{(i)}$ for $i \in \mathrm{Even}[\mathbb{N}]$ (in Russian notation $\mathbb{N} = \{1, 2, 3, \dots\}$, hence positive even indices $i = 2, 4, 6, \dots$) uniquely determines a classical solution in the sense of Definition 1.
- **Mathematical analysis**: In the recursive construction (Eqs. (35)–(37)), $C^{(0)}$ governs the jump along the primary characteristic $\Gamma_0$ ($x - at = 0$, corresponding to $i = 0$) and propagates into all subsequent odd- and even-indexed characteristics. Prescribing $C^{(i)}$ only for positive even integers $i > 0$ leaves $C^{(0)}$ free, producing a one-parameter family of distinct classical solutions.
- **Counterexample & repair**: [`MainResults.lean`](Papers/arxiv_2507_08859/MainResults.lean) proves `remark1_even_pos_counterexample` (constructing two distinct classical solutions for the same data with $C^{(i)} = 0$ for all positive even $i > 0$ and $C^{(0)} = 0$ vs. $C^{(0)} = 1$) and `remark2_unique_of_even_C` (uniqueness when $C^{(i)}$ is prescribed for all even $i \in \mathbb{N}_0$, including $i = 0$).

### 5. Parity of Reflection Indices in Assertion 8 ($j \in \mathrm{Even}[\mathbb{N}]$ vs. $j \in \mathrm{Odd}[\mathbb{N}]$) (Section 5, Assertion 8, p. 9, lines 466–469)

- **Printed statement**: Assertion 8 assumes $D\gamma(r_j) = 0$ for all $j \in \mathrm{Even}[\mathbb{N}]$ (positive even reflection indices $r_2, r_4, \dots$) and concludes that one may set $C^{(j)} = v$ to obtain a physically correct solution in Theorem 2.
- **Mathematical analysis**: By Eq. (33) and Eq. (44) (`physicalJumpConst`), the odd-indexed characteristic velocity jumps along $x + at = l + a l_{2k+1}$ vanish ($C^{(2k+1)} = 0$ for all $k \in \mathbb{N}_0$), while the even-indexed jump constants are
  $$C^{(0)} = v, \qquad C^{(2k)} = v \prod_{m=0}^{k-1} \frac{a + \gamma'(r_{2m+1})}{a - \gamma'(r_{2m+1})} \quad (k \ge 1).$$
  This product depends exclusively on the boundary derivatives $\gamma'(r_{2m+1})$ at the **odd-indexed** reflection times $r_1, r_3, r_5, \dots$ (where the impact wave originating from $(0, l)$ reflects off the moving left boundary $x = \gamma(t)$), and does not involve the even-indexed reflection times $r_2, r_4, \dots$. Consequently, $D\gamma(r_j) = 0$ for even $j \in \mathbb{N}$ does not force $C^{(2k)} = v$ (in particular, $C^{(2)} = v \frac{a + \gamma'(r_1)}{a - \gamma'(r_1)} \ne v$ whenever $v \ne 0$ and $\gamma'(r_1) \ne 0$). Conversely, requiring $D\gamma(r_{2m+1}) = 0$ for all $m \in \mathbb{N}_0$ makes every reflection factor equal to $1$, yielding $C^{(2k)} = v$ for all $k \in \mathbb{N}_0$ (with vanishing odd-indexed jumps).
- **Counterexample & repair**: [`MainResults.lean`](Papers/arxiv_2507_08859/MainResults.lean) proves `printed_assertion_8_counterexample` (exhibiting the smooth curvilinear boundary $\gamma(t) = \frac{1}{10}\sin^2(\frac{\pi t}{2})\sin(\pi t)$ with $a = l = 1$, which satisfies $D\gamma(r_j) = 0$ for all positive even $j \in \mathbb{N}$ yet has $D\gamma(r_1) \ne 0$ and hence `physicalJumpConst a l γ v 2 ≠ v`, refuting the printed Assertion 8) and `assertion_8_repaired` (proving that under the repaired hypothesis $D\gamma(r_{2m+1}) = 0$ for all $m \in \mathbb{N}_0$, the constant even-index jump sequence $C^{(2k)} = v$ with vanishing odd-index jumps yields a physically correct solution in Theorem 2).

### Additional Minor Typographical Notes

Several routine index and notational slips appear in intermediate formulas of `KRK_preprint_vesti.tex` without affecting the mathematical statements or formalized proofs:
- **Eqs. (16)–(18)**: The interval subscript $i - 1, i$ appears in place of $j - 1, j$, and the particular solution $w$ is momentarily printed as $v$ in Eqs. (17)–(18).
- **Eqs. (37) and (42)**: Inside the inner exponential factor, the index $l_{i-1}$ is printed in place of $l_{j-1}$; in addition, Eq. (42) retains $\mu_2(\frac{\xi - l}{a})$ even though the discontinuous part $u_2$ satisfies the homogeneous boundary condition $\mu_2 \equiv 0$.
- **Proofs of Theorems 2 and 3**: Immediately after Eq. (42) (around lines 419–422), the jump formulas print $\tilde{p}_*^{(j-1)}(l + a l_j - 0)$ instead of $\tilde{p}_*^{(j)}(l + a l_j - 0)$ and $a D\tilde{p}_*^{(j)}(l + a l_j + 0)$ instead of $a D\tilde{p}_*^{(j)}(l + a l_j - 0)$; after Eq. (43), $(u_2)^+$ is printed twice instead of $(u_2)^+$ and $(u_2)^-$; and in Section 5 (around lines 446–460), the proof of Theorem 3 cites Eqs. (30)–(32) instead of (31)–(33), writes $x = \gamma_-(r_{i+1}) - at$ instead of $x = \gamma_-(r_{i+1}) + at$, and lists $x = l + a l_2 - at$ instead of $x = l + a l_3 - at$ among the shock-free characteristics.
