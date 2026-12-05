# Constructing Skew Bracoids via Abelian Maps, and Solutions to the Yang--Baxter Equation (`arXiv:2501.17624`)

This directory contains a complete Lean 4 formalization of:

> Alan Koch and Paul J. Truman, *Constructing skew bracoids via abelian maps, and solutions to the Yang--Baxter equation*, `arXiv:2501.17624` (published in *Journal of Algebra*, 2025-12-01, DOI: `10.1016/j.jalgebra.2025.07.013`).

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) only, with zero `sorry`s and no additional axioms or external postulates.

## Scope & Summary of Formalized Results

Every theorem, proposition, lemma, corollary, remark, and concrete example in the compiled source text of `arXiv:2501.17624` (Sections 1–5) is formalized directly on canonical group, skew left brace (`SkewLeftBrace`, `SkewLeftBrace.Opposite`, `BiSkewBrace`), abelian map (`Group.AbelianMap`, `Group.AbelianMap.BiSkew`, `Group.AbelianMap.BraceBlock`), skew bracoid (`SkewBracoid`, `SkewBracoid.StrongLeftIdealQuotient`, `SkewBracoid.ContainsBrace`), and set-theoretic Yang--Baxter solution (`YangBaxter.IsYBESolution`, `YangBaxter.IsRightNondegenerateYBESolution`, `YangBaxter.IsLeftNondegenerateYBESolution`) carriers.

Five small discrepancies / boundary conditions in the source text were identified during formalization; each is documented with a compiling Lean counterexample and an amended statement in `## Formalization Notes`:

1. **Theorems A(3) and B(3)**: the triple $(G, \cdot, \circ')$ (with opposite circle multiplication) is not in general a skew left brace (`dot_circleOpp_not_brace_s4`); the four genuine braces associated to $\psi \in \mathrm{Ab}(G)$ are $(G, \cdot, \circ)$, $(G, \cdot', \circ)$, $(G, \circ, \cdot)$, and $(G, \circ', \cdot)$, and Theorem A(3) / B(3) hold for all four.
2. **Proposition 3.1 (`proppy`)**: $\mathrm{fix}(\psi)$ is a strong left ideal of $(G, \circ_n, \cdot)$ for all $n \ge 1$ (`isStrongLeftIdeal_iter_fixedSubgroup`), while at $n = 0$ on $D_4$ (`d4AbelianMap`), $\mathrm{fix}(\psi) = \langle rs \rangle$ is not normal in $D_4$ (`proppy_counterexample_zero_d4`). Corollary 3.3 holds for all $n \ge 0$ directly on $\phi^n(G)$.
3. **Example 4.6 (`permy`)**: $\lambda(G) \not\le Z(\mathrm{Perm}(G))$ requires $|G| \ge 3$ (`leftReg_not_le_center`); for $|G| \le 2$ (e.g. $G = C_2$), $\mathrm{Perm}(G)$ is abelian (`leftReg_le_center_zmod2`).
4. **Example 4.8 (`possiblyabridgetoofar`)**: the equivalence $[G, \phi(G_0)] \le G_0 \iff \alpha_0(G_0) \le Z(G_1)$ requires $n \ge 2$ (`cyclicProd_commutatorPhiLe_zero_iff`) and uses the shift formula $\psi((g_i))_i = \alpha_{i-1}(g_{i-1})$; at $n = 1$, $G_0 = G$ so the commutator condition holds trivially (`cyclicProd_counterexample_one`).
5. **Example 5.3 ($C_8 \times S_4$)**: because $C_8$ is abelian, the $\beta$-factors in Proposition `YBE2` cancel for every $\sigma, \tau \in S_4$, giving $g^{i+j}$ uniformly (`c8S4Ybe2Map_apply`) rather than shifting to $g^{i+j+4}$ when $\tau \notin A_4$; the piecewise shift map does not satisfy the Yang--Baxter equation (`c8S4_piecewise_counterexample`).

## Section-to-Module Mapping

| Paper Section | Content | Lean Module | Key Declarations |
| --- | --- | --- | --- |
| Setup (§§1–4) | Skew bracoids (`SkewBracoid`, `StrongLeftIdealQuotient`, `ContainsBrace`), condition $C_1 : [G, \phi(H)] \le H$, subgroup transfers, subbrace constructors | [`Defs.lean`](Papers/arxiv_2501_17624/Defs.lean) | `SkewBracoid`, `SkewBracoid.StrongLeftIdealQuotient`, `SkewBracoid.ContainsBrace`, `commutatorPhiLe`, `subbraceSwapOfCommutatorPhiLe`, `subbraceDotOfNormal` |
| Section 2 | Proposition `bigCirc`, Corollary `bigCirccor`, Remarks `cosetshmoset` & `whocares`, Examples `norm`, `fix`, $\widehat{H}$, $D_4$, $C_{pq} \rtimes (C_2 \times C_2)$ | [`Section2.lean`](Papers/arxiv_2501_17624/Section2.lean) | `bigCirc_tfae`, `bigCircBracoid`, `bigCircOppBracoid`, `circle_coset_eq_dot_coset`, `phiRangeBracoid`, `phiRangeAddEquiv_smul`, `normal_fixedSubgroup_iff_le_center`, `centerPullbackSubgroup`, `d4AbelianMap`, `phi_image_ker_sup_eq_ker`, `semidirectAbelianMap`, `semidirectAbelianMap_three_ideals_distinct` |
| Section 3 | Lemma `lemmy`, Proposition `proppy` ($n \ge 1$), Corollary 3.3, Example 3.4 ($D_4 \times D_4$), Proposition `YBE1`, Remark 3.6 | [`Section3.lean`](Papers/arxiv_2501_17624/Section3.lean) | `phi_iter_eq_iterate`, `isStrongLeftIdeal_iter_fixedSubgroup`, `proppy_counterexample_zero_d4`, `phiIterRangeBracoid`, `d4ProdAbelianMap`, `phiRangeContainsBrace`, `ybe1Map`, `isRightNondegenerateYBESolution_ybe1Map`, `isLeftNondegenerateYBESolution_ybe1Map_iff` |
| Section 4 | Proposition `bigDot`, Corollary `bigDotcor`, Example `gencase`, Remark 4.4, Proposition 4.5, Examples `permy`, `rep`, `possiblyabridgetoofar` | [`Section4.lean`](Papers/arxiv_2501_17624/Section4.lean) | `isStrongLeftIdeal_dot_of_normal`, `isIdeal_dot_iff_commutatorPhiLe`, `bigDotBracoid`, `prodAbelianMap`, `prodBracoid`, `prodQuotientAddEquiv_smul`, `prod_isIdeal_fst_iff`, `prodSndBracoid`, `prod_isIdeal_snd_iff`, `prodPhiMulEquivOfTrivBeta`, `prod_fixedSubgroup_le_center_circle`, `leftRegBracoid`, `repBracoid`, `cyclicProdAbelianMap`, `cyclicProd_commutatorPhiLe_zero_iff` |
| Section 5 | Proposition `YBE2`, Examples 5.2 & 5.3 ($C_8 \times S_4$), concluding abelian-group solutions $R, R'$ | [`Section5.lean`](Papers/arxiv_2501_17624/Section5.lean) | `prodBracoidContainsBrace`, `ybe2Map`, `isRightNondegenerateYBESolution_ybe2Map`, `isLeftNondegenerateYBESolution_ybe2Map_iff`, `repYbe2Map_apply`, `c8S4Ybe2Map_apply`, `c8S4_piecewise_counterexample`, `commYbeMap`, `commDualYbeMap`, `isRightNondegenerateYBESolution_commYbeMap`, `isRightNondegenerateYBESolution_commDualYbeMap` |
| Section 1 | Theorems A, B, and C; counterexample for $(G, \cdot, \circ')$; joint non-vacuity witnesses | [`MainTheorems.lean`](Papers/arxiv_2501_17624/MainTheorems.lean) | `theorem_A`, `theorem_B_part1`, `theorem_B_part2`, `theorem_B_part3`, `theorem_C`, `dot_circleOpp_not_brace_s4`, `nonvacuity_d4_theorems_AB`, `nonvacuity_theorem_C` |
| Umbrella | Re-exports all paper modules | [`../arxiv_2501_17624.lean`](Papers/arxiv_2501_17624/) | — |

Supporting domain-agnostic algebraic infrastructure developed alongside this formalization resides in:

- `PaperLib/Algebra/SkewBrace/Opposite.lean` (opposite skew left braces `SkewLeftBrace.Opposite` and bi-skew braces `BiSkewBrace` / `BiSkewBrace.Swap`)
- `PaperLib/Algebra/SkewBrace/AbelianMap.lean` (abelian maps `Group.AbelianMap`, Koch bi-skew braces `BiSkew`, and Koch brace blocks `BraceBlock`)

All paper-specific declarations are scoped inside `namespace Papers.arxiv_2501_17624`.

## Building

```bash
lake build
```

## Formalization Notes

The items below record mathematical discrepancies or omitted boundary hypotheses observed in the compiled LaTeX source (`Bracoids_and_Abelian_Maps.tex`, staged from `arXiv:2501.17624`, *Journal of Algebra* 2025-12-01, DOI `10.1016/j.jalgebra.2025.07.013`). Each entry includes a compiling Lean counterexample on genuine groups and the corresponding amended statement.

---

### 1. Theorems A(3) and B(3): $(G, \cdot, \circ')$ vs. the Four Genuine Braces

- **Source location**: Section 1, Theorem A item (3) (line 113) and Theorem B item (3) (line 124) of `Bracoids_and_Abelian_Maps.tex` (`arXiv:2501.17624`).
- **Note**: In the introduction (line 96), the paper notes that $\psi \in \mathrm{Ab}(G)$ yields four skew left braces: $(G, \cdot, \circ)$, $(G, \circ, \cdot)$, and their additive opposites $(G, \cdot', \circ)$ and $(G, \circ', \cdot)$. However, Theorem A(3) lists $(G, \cdot, \circ)$, $(G, \cdot, \circ')$, and $(G, \circ', \cdot)$ (omitting $(G, \cdot', \circ)$ and $(G, \circ, \cdot)$ while including $(G, \cdot, \circ')$), and Theorem B(3) similarly lists $(G/H, \cdot, \circ)$, $(G/H, \cdot, \circ')$, and $(G/H, \cdot', \circ)$. Reversing the multiplicative operation to $a \circ' b := b \circ a$ while keeping the original additive operation $\cdot$ does not in general satisfy the skew left brace axiom $g \circ' (h k) = (g \circ' h) g^{-1} (g \circ' k)$.
- **Counterexample**: `Papers.arxiv_2501_17624.dot_circleOpp_not_brace_s4` in [`MainTheorems.lean`](Papers/arxiv_2501_17624/MainTheorems.lean) exhibits the non-abelian group $G = S_4$ with $\psi(\sigma) = 1$ ($\sigma \in A_4$) and $\psi(\sigma) = (0\,1)$ ($\sigma \notin A_4$), together with $g = (0\,1\,2)$, $h = (0\,1)$, $k = (0\,1\,3)$, for which $(h k) \circ g \ne (h \circ g) g^{-1} (k \circ g)$.
- **Formalized statement**: Under $C_1 : [G, \phi(H)] \le H$ and $C_2 : H \trianglelefteq (G, \cdot)$, $H$ is a two-sided ideal of all four skew left braces $(G, \cdot, \circ)$, $(G, \cdot', \circ)$, $(G, \circ, \cdot)$, and $(G, \circ', \cdot)$ (`theorem_A`), and the corresponding four quotients $(G/H, \cdot, \circ)$, $(G/H, \cdot', \circ)$, $(G/H, \circ, \cdot)$, and $(G/H, \circ', \cdot)$ are skew left braces (`theorem_B_part3`).

---

### 2. Proposition 3.1: Requires $n \ge 1$

- **Source location**: Section 3, Proposition 3.1 (lines 280–282 and proof lines 304–307) of `Bracoids_and_Abelian_Maps.tex` (`arXiv:2501.17624`).
- **Note**: Proposition 3.1 states that $H = \mathrm{fix}(\psi)$ is a strong left ideal of $(G, \circ_n, \cdot)$ "for all $n \ge 0$", arguing from $\phi(H) = \{e\}$ that $\phi^n(H) = \{e\}$. For $n = 0$, however, $\psi_0 = 1$ and $\phi_0 = \phi^0 = \mathrm{id}_G$, so $\phi^0(H) = H$ rather than $\{e\}$, and $(G, \circ_0, \cdot) = (G, \cdot, \cdot)$ is the trivial brace whose strong left ideals are precisely the normal subgroups of $(G, \cdot)$. Whenever $\mathrm{fix}(\psi)$ is not central in $G$ (hence not normal in $G$ by Example 2.6), $\mathrm{fix}(\psi)$ is not a strong left ideal of $(G, \circ_0, \cdot)$.
- **Counterexample**: `Papers.arxiv_2501_17624.proppy_counterexample_zero_d4` in [`Section3.lean`](Papers/arxiv_2501_17624/Section3.lean) shows on the paper's own $D_4$ example (`d4AbelianMap` of Section 2) that $\mathrm{fix}(\psi) = \langle r s \rangle$ is not a strong left ideal of $(D_4, \circ_0, \cdot)$.
- **Formalized statement**: `Papers.arxiv_2501_17624.isStrongLeftIdeal_iter_fixedSubgroup` proves Proposition 3.1 for all $n \ge 1$. Note that Corollary 3.3 holds as stated for all $n \ge 0$ (`phiIterRangeBracoid`), since at $n = 0$ the bracoid $(G, \cdot, \phi^0(G), \cdot, \odot_0)$ is simply the trivial skew brace $(G, \cdot, G, \cdot, \cdot)$.

---

### 3. Example 4.6 (`permy`): Non-Centrality Requires $|G| \ge 3$

- **Source location**: Section 4, Example 4.6 (lines 465–468) of `Bracoids_and_Abelian_Maps.tex` (`arXiv:2501.17624`).
- **Note**: Example 4.6 specializes Example 4.3 ($G_{\mathrm{tot}} = A \times \mathrm{Perm}(A)$) to an arbitrary abelian group $A$ and its left regular representation $\alpha = \lambda : A \to \mathrm{Perm}(A)$ (with trivial $\beta$), stating that $\alpha(A)$ is non-central in $\mathrm{Perm}(A)$ for any abelian group $A$. When $|A| \le 2$, $\mathrm{Perm}(A)$ is abelian (trivial or of order $2$), so $\lambda(A) \le Z(\mathrm{Perm}(A))$ and $A \times \{1\}$ is in fact a two-sided ideal.
- **Counterexample**: `Papers.arxiv_2501_17624.leftReg_le_center_zmod2` in [`Section4.lean`](Papers/arxiv_2501_17624/Section4.lean) verifies that for $A = C_2$, $\lambda(C_2) \le Z(\mathrm{Perm}(C_2))$.
- **Formalized statement**: `Papers.arxiv_2501_17624.leftReg_not_le_center` proves $\lambda(A) \not\le Z(\mathrm{Perm}(A))$ whenever $A$ contains two distinct non-identity elements (i.e., $|A| \ge 3$).

---

### 4. Example 4.8 (`possiblyabridgetoofar`): Requires $n \ge 2$ (and Index Shift $\alpha_{i-1}(g_{i-1})$)

- **Source location**: Section 4, Example 4.8 (lines 477–487) of `Bracoids_and_Abelian_Maps.tex` (`arXiv:2501.17624`).
- **Note**: First, line 479 prints $\alpha_{i-1}(g_i)$ where the intended well-typed shift map is $\psi((g_i))_i = \alpha_{i-1}(g_{i-1})$ (using $\alpha_{i-1} : G_{i-1} \to G_i$, as used in the computation on lines 482–483, where $\alpha_0(h_0)$ also stands for $\alpha_0(h_0^{-1})$). Second, the equivalence $[G, \phi(G_0)] \le G_0 \iff \alpha_0(G_0) \le Z(G_1)$ requires $n \ge 2$: for $n = 1$, $G_0 = G_1 = \prod_{i \in \mathbb{Z}_1} G_i$, so $[G, \phi(G_0)] \le G_0$ holds automatically even when $\alpha_0(G_0) \not\le Z(G_0)$.
- **Counterexample**: `Papers.arxiv_2501_17624.cyclicProd_counterexample_one` in [`Section4.lean`](Papers/arxiv_2501_17624/Section4.lean) verifies at $n = 1$ with $G_0 = D_4$ and $\alpha_0 = \text{\texttt{d4AbelianMap}}$ that $[G, \phi(G_0)] \le G_0$ holds while $\alpha_0(G_0) \not\le Z(G_0)$.
- **Formalized statement**: `Papers.arxiv_2501_17624.cyclicProd_commutatorPhiLe_zero_iff` proves $[G, \phi(G_0)] \le G_0 \iff \alpha_0(G_0) \le Z(G_1)$ for all $n \ge 2$.

---

### 5. Example 5.3 ($C_8 \times S_4$): Cancellation of $\beta$-Factors in Proposition 5.1

- **Source location**: Section 5, Example 5.3 (lines 527–538) of `Bracoids_and_Abelian_Maps.tex` (`arXiv:2501.17624`).
- **Note**: In Proposition 5.1 (line 499), the first coordinate of $\rho_{(y_1, y_2)}(x_1, x_2)$ is $\beta(y_2) x_1 \beta(x_2^{-1}) y_1 \beta(x_2 y_2^{-1})$. Because the first factor $G_1 = C_8$ in Example 5.3 is abelian, these $\beta$-terms cancel identically for all $\sigma, \tau \in S_4$:
  $$\beta(\tau) g^i \beta(\sigma^{-1}) g^j \beta(\sigma \tau^{-1}) = \beta(\tau \sigma^{-1} \sigma \tau^{-1}) g^{i+j} = g^{i+j}.$$
  Line 536 of the source instead lists $g^{i+j+4}$ when $\tau \notin A_4$. That piecewise map does not agree with the solution produced by Proposition 5.1 and does not satisfy the set-theoretic Yang--Baxter equation.
- **Counterexample**: `Papers.arxiv_2501_17624.c8S4_piecewise_counterexample` in [`Section5.lean`](Papers/arxiv_2501_17624/Section5.lean) proves both that the piecewise formula differs from `ybe2Map c8S4Alpha c8S4Beta` and that it violates the Yang--Baxter braid relation at $x = (1, 1)$, $y = (1, (0\,1))$, $z = (1, (0\,1))$.
- **Formalized statement**: `Papers.arxiv_2501_17624.ybe2Right_fst_of_comm` and `Papers.arxiv_2501_17624.c8S4Ybe2Map_apply` prove that for any abelian $G_1$, the first coordinate of $\rho$ reduces to $x_1 y_1$, so on $C_8 \times S_4$ the Proposition 5.1 solution evaluates uniformly to
  $$R((g^i, \sigma), (g^j, \tau)) = \bigl((1, \pi^{-i} \tau \pi^i),\; (g^{i+j}, \pi^{-i} \tau^{-1} \pi^i \sigma \pi^{-i} \tau \pi^i)\bigr).$$
  (For $\beta$ to affect the Yang--Baxter solution nontrivially in Proposition 5.1, the first factor $G_1$ must be non-abelian.)

## Source & Attribution

- **Title**: Constructing skew bracoids via abelian maps, and solutions to the Yang--Baxter equation
- **Authors**: Alan Koch, Paul J. Truman
- **Copyright**: Copyright © 2025 Alan Koch and Paul J. Truman (retained under the Creative Commons Attribution 4.0 International license)
- **Source**: [https://arxiv.org/abs/2501.17624](https://arxiv.org/abs/2501.17624) (`arXiv:2501.17624`, staged source LaTeX; published in *Journal of Algebra*, 2025-12-01, DOI: [https://doi.org/10.1016/j.jalgebra.2025.07.013](https://doi.org/10.1016/j.jalgebra.2025.07.013))
- **License**: Creative Commons Attribution 4.0 International (CC BY 4.0) — [https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/) (legal code: [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Disclaimer of Warranties**: The source material and this adaptation are provided as-is without warranties of any kind (see Section 5 of CC BY 4.0).
- **Modification / Adaptation Notice**: The Lean 4 formalization modules (`Papers/arxiv_2501_17624.lean`, `Papers/arxiv_2501_17624/*.lean`) together with `README.md` constitute an AI-generated formalization adapted from the source preprint `arXiv:2501.17624`.
- **Non-Endorsement Notice**: Neither the original authors nor the licensor endorse this formalization or its presentation.
