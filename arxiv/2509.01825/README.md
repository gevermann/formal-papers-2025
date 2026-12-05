# Size of Bipartite Graphs with Given Diameter and Connectivity Constraints (`arXiv:2509.01825v1`)

## Formalization Notes

All citations below refer to the compiled LaTeX numbering of Sonwabile Mafunda, *Size of bipartite graphs with given diameter and connectivity constraints*, `arXiv:2509.01825v1` (`Size_of_Bipartite_Graphs_with_given_Diameter_and_Connectivity_Constraints.tex`).

1. **`Definition 3.1` & `Proposition 3.1` (Section 3, lines 193–210)**:
   - *Source statement*: Defines a graph $G$ of diameter $d$ to be diameter critical if $G + e$ has diameter $< d$ for every non-edge $e$, calls $G$ bipartite diameter critical if $G$ is bipartite and diameter critical, and asserts in `Proposition 3.1` that a bipartite graph $G$ is bipartite diameter critical if and only if $G = \overline{K}_{n_0} + \overline{K}_{n_1} + \cdots + \overline{K}_{n_d}$ with $n_0 = n_d = 1$.
   - *Discrepancy*:
     (a) Adding a non-edge between two vertices in the same bipartition class of $G(X)$ breaks bipartiteness while leaving the diameter unchanged. For $G((1, 2, 1)) \cong C_4$ (`d = 2`), adding the diagonal non-edge between the two middle-layer vertices creates a triangle (so the resulting graph is not bipartite) and leaves diameter $2 \not< 2$.
     (b) Even when criticality is restricted to non-edges $e$ for which $G + e$ remains bipartite (`IsBipartiteDiameterCritical`), at $d = 2$ the complete bipartite graph $K_{3,3}$ has diameter $2$ and admits no bipartite-preserving non-edges (so it is vacuously bipartite diameter critical), yet $K_{3,3}$ is not isomorphic to $\overline{K}_1 + \overline{K}_{n_1} + \overline{K}_1$.
   - *Formalization & counterexamples*: `erratum1_seqGraph_121_not_diameter_critical` and `erratum1_k33_bipartite_diameter_critical_not_seqGraph` in `Papers/arxiv_2509_01825/ErrataCounterexamples.lean`; sharp equivalence for $d \ge 3$ proved in `isBipartiteDiameterCritical_iff_exists_seqGraph` (`Papers/arxiv_2509_01825/CriticalAndConnectivity.lean`).

2. **`Proposition 4.1` & `Proposition 5.1` (Sections 4–5, lines 270–289 & 394–414)**:
   - *Source statement*: Asserts that for any $\kappa$-connected ($\kappa \ge 2$) or $\lambda$-edge-connected ($\lambda \ge 2$) bipartite graph $G$ of diameter $d \ge 3$ of maximum size, a peripheral vertex $v$ has distance degree sequence with $n_0 = n_d = 1$.
   - *Discrepancy*: A $\kappa$-connected and $\lambda$-edge-connected bipartite graph of diameter $d \ge 3$ can have $n_d \ge 2$ from a peripheral vertex. For $X = (1, 2, 2, 2)$ ($n = 7, d = 3$), $G(X)$ is $2$-vertex-connected and $2$-edge-connected, bipartite, of order $7$ and diameter $3$, with $n_3 = 2 \ne 1$. (The subsequent extremal proofs only require that *some* sequence achieving the upper bound satisfies $n_0 = n_d = 1$, which holds because $G(X_{n,d}^{\kappa})$ and $G(X_{n,d}^{\lambda})$ satisfy $n_0 = n_d = 1$.)
   - *Formalization & counterexample*: `erratum2_seqGraph_1222_last_layer_ne_one` in `Papers/arxiv_2509_01825/ErrataCounterexamples.lean`.

3. **`Lemma 4.2` & `Theorem 4.3` at $d = 4$ (Section 4, lines 308–348)**:
   - *Source statement*: States `Lemma 4.2` and `Theorem 4.3` for all $d \ge 4$ ($\kappa \ge 2$, $n \ge (d - 1)\kappa + 2$), asserting $m(G) \le m(G(X_{n,d}^{\kappa}))$.
   - *Discrepancy*: At $d = 4$, `Lemma 4.2` Claim 1 shifts mass from $n_1$ to $n_3 = n_{d-1}$, which does not strictly increase $f(X)$ when $d = 4$ because $n_0 = n_4 = 1$, so $f((1, n_1, n_2, n_3, 1)) = (n_1 + n_3)(n_2 + 1)$ depends only on $n_1 + n_3$. For $\kappa = 3$, $d = 4$, $n = 15$, the graph $G((1, 3, 6, 4, 1))$ is $3$-vertex-connected and bipartite of order $15$ and diameter $4$ with $49$ edges, exceeding $m(G(X_{15,4}^{3})) = m(G((1, 5, 5, 3, 1))) = 48$.
   - *Formalization & counterexample*: `erratum3_diam4_kappa3_exceeds_kappaExtremalSeq` in `Papers/arxiv_2509_01825/ErrataCounterexamples.lean`; sharp $d = 4$ bound `#G.edgeFinset ≤ (n - 1)^2 / 4` proved in `diam_four_vertex_connected_le` (`Papers/arxiv_2509_01825/VertexConnectivity.lean`), and `Lemma 4.2` / `Theorem 4.3` proved for $d \ge 5$ in `lemma3_6_not_beaten_eq_kappaExtremalSeq` and `theorem3_7_card_edgeFinset_le`.

4. **`Definition 5.1` & `Corollary 5.5`(d) for $\lambda = 2$, $d \ge 6$ (Section 5, lines 424–425 & 658–664)**:
   - *Source statement*:
     (a) Writes $2n - 3d - 4$ in place of $2n - 3d + 4$ in the expressions for $n_{d-2}$, $n_{d-1}$, and the closed-form edge count when $\lambda = 2$ and $d \ge 6$ is even ($n \ge 10$).
     (b) In `Corollary 5.5`(d) for $\lambda = 2$, states the two case branches according to whether $n$ is odd or even rather than whether $d$ is odd or even.
   - *Discrepancy*:
     (a) The sum of the alternating prefix $n_0 + \cdots + n_{d-3}$ for even $d = 2k + 6$ is $3k + 8 = \frac{3d - 4}{2}$, so $n_{d-2} + n_{d-1} = n - \frac{3d - 4}{2} = \frac{2n - 3d + 4}{2}$. At $d = 6, n = 12, \lambda = 2$, the literal formula with $2n - 3d - 4 = 2$ yields $8$ edges (and total order $8 \ne 12$), whereas $G(X_{12,6}^{2}) = G((1, 2, 1, 2, 3, 2, 1))$ is $2$-edge-connected and bipartite of order $12$ and diameter $6$ with $20$ edges.
     (b) Both `Definition 5.1` and `Lemma 5.2` (Claims 7–8) split the $\lambda = 2$ extremal sequence $X_{n,d}^{2}$ by the parity of $d$ ($d$ odd vs $d$ even), not the parity of $n$.
   - *Formalization & counterexample*: `erratum4_lam2_even_d6_n12` in `Papers/arxiv_2509_01825/ErrataCounterexamples.lean`; repaired in `lambdaExtremalSeq` (`Papers/arxiv_2509_01825/EdgeConnectivitySeq.lean`), `claim8_lam2_even` (`Papers/arxiv_2509_01825/EdgeConnectivityLemma.lean`), and `corollary4_8_bounds` / `corollary4_8_sharpness` (`Papers/arxiv_2509_01825/EdgeConnectivitySharpness.lean`, conditioning on `Odd d` vs `Even d`).

5. **`Definition 5.1`, `Lemma 5.2` Claim 9, & `Corollary 5.5`(d) for $\lambda = 4$, $d \ge 6$, $n \ge 2d + 8$ even (Section 5, lines 448, 552, 681)**:
   - *Source statement*: Writes $\frac{n - 2d - 20}{2}$ instead of $\frac{n - 2d - 4}{2}$ for $n_{d-3}$ in `Definition 5.1` and `Lemma 5.2` Claim 9, and writes $3(n - 6) - 2d + \frac{(n - 2d - 20)(n - 2d + 2)}{4}$ in `Corollary 5.5`(d), when $\lambda = 4$, $d \ge 6$, and $n \ge 2d + 8$ is even.
   - *Discrepancy*: Since $n_{d-3} + n_{d-2} = n - 2d - 1$ for $\lambda = 4$ and $n_{d-2} - n_{d-3} = 3$ when $n \ge 2d + 8$ is even, we have $n_{d-3} = \frac{n - 2d - 4}{2}$ and $n_{d-2} = \frac{n - 2d + 2}{2}$. At $d = 6, n = 20$, $n - 2d - 20 = -12 < 0$ and the `Corollary 5.5`(d) formula evaluates to $3(20 - 6) - 12 + (-12)(10)/4 = 0 \ne 56$, whereas $G(X_{20,6}^{4}) = G((1, 4, 3, 2, 5, 4, 1))$ is $4$-edge-connected and bipartite of order $20$ and diameter $6$ with $56$ edges.
   - *Formalization & counterexample*: `erratum5_lam4_even_d6_n20` in `Papers/arxiv_2509_01825/ErrataCounterexamples.lean`; repaired in `lambdaExtremalSeq` (`Papers/arxiv_2509_01825/EdgeConnectivitySeq.lean`) and `claim9_lam34` (`Papers/arxiv_2509_01825/EdgeConnectivityLemma.lean`).

6. **`Corollary 5.5`(d) for $\lambda = 4$, $n \ge 2d + 7$ odd (Section 5, line 678)**:
   - *Source statement*: States the bound $3(n - 1) - 2d + \frac{(n - 2d - 3)(n - 2d + 1)}{4}$ uniformly for all $d \ge 6$.
   - *Discrepancy*: At $d = 6$, layer $2$ is simultaneously layer $d - 4$, so $n_2 = 3$ is adjacent to $n_3 = n_{d-3} = \frac{n - 15}{2}$ (rather than $n_2 = 3$ being adjacent to $n_3 = 2$ as for $d \ge 7$), contributing an additional $\frac{n - 19}{2}$ edges. At $d = 6, n = 21, \lambda = 4$, the source formula gives $63$, whereas $G(X_{21,6}^{4}) = G((1, 4, 3, 3, 5, 4, 1))$ has $64$ edges.
   - *Formalization & counterexample*: `erratum6_lam4_odd_d6_n21` in `Papers/arxiv_2509_01825/ErrataCounterexamples.lean`; repaired in `seqF_lambdaExtremalSeq` (`Papers/arxiv_2509_01825/EdgeConnectivitySeq.lean`).

7. **`Corollary 5.5`(d) for $\lambda = 4$, $n = 2d + 6$ (Section 5, line 675)**:
   - *Source statement*: Gives $2(2d + 9)$ for $\lambda = 4$ and $n = 2d + 6$.
   - *Discrepancy*: Evaluating $f(X_{2d+6,d}^{4})$ for $X_{2d+6,d}^{4} = (1, 4, 3, 2, \dots, 2, 3, 4, 1)$ yields $2(2d + 10) = 4d + 20$. At $d = 6, n = 18$, the source formula gives $42$, whereas $G(X_{18,6}^{4}) = G((1, 4, 3, 2, 3, 4, 1))$ has $44$ edges.
   - *Formalization & counterexample*: `erratum7_lam4_d6_n18` in `Papers/arxiv_2509_01825/ErrataCounterexamples.lean`; repaired in `seqF_lambdaExtremalSeq` (`Papers/arxiv_2509_01825/EdgeConnectivitySeq.lean`).

8. **`Theorem 5.4`(b)–(c) for $d = 4$ (odd $n \ge 4\lambda + 2$) and $d = 5$ sharpness admissibility (Section 5, lines 601–606)**:
   - *Source statement*:
     (a) Writes $\overline{K}_1 + \overline{K}_{\lambda} + \overline{K}_{(n-3)/2} + \overline{K}_{(n-\lambda-1)/2} + \overline{K}_1$ in `Theorem 5.4`(b) for odd $n \ge 4\lambda + 2$ at $d = 4$.
     (b) States sharpness of `Theorem 5.4`(c) at $d = 5$ for $\overline{K}_1 + \overline{K}_{\lambda} + \overline{K}_{\lfloor (n - 2(\lambda + 1))/2 \rfloor} + \overline{K}_{\lceil (n - 2(\lambda + 1))/2 \rceil} + \overline{K}_{\lambda} + \overline{K}_1$ without an explicit lower bound on $n$ in the theorem statement (while the proof notes $n > 4\lambda$ for $\lambda = 2$).
   - *Discrepancy*:
     (a) At $d = 4$, the fourth part should be $\frac{n - 2\lambda - 1}{2}$ so that the layer sizes sum to $1 + \lambda + \frac{n - 3}{2} + \frac{n - 2\lambda - 1}{2} + 1 = n$. When $\lambda = 3$ and $n = 15$, $(n - \lambda - 1) = 11$ is odd (so $(n - \lambda - 1)/2$ is not an integer, and $1 + 3 + 6 + 5 + 1 = 16 \ne 15$), whereas $G((1, 3, 6, 4, 1))$ is $3$-edge-connected and bipartite of order $15$, diameter $4$, and size $49$.
     (b) At $d = 5$, for the extremal sequential sum graph to be $\lambda$-edge-connected (condition `(B4)` across the middle cut), the parameters must satisfy $\lambda \le \lfloor \frac{n - 2\lambda - 2}{2} \rfloor \cdot \lfloor \frac{n - 2\lambda - 1}{2} \rfloor$. For example, at $d = 5, \lambda = 2, n = 8$, the sequence $(1, 2, 1, 1, 2, 1)$ has middle cut size $1 \cdot 1 = 1 < 2$, so it is not $2$-edge-connected.
   - *Formalization & counterexample*: `erratum8_diam4_lam3_n15_odd` in `Papers/arxiv_2509_01825/ErrataCounterexamples.lean`; repaired in `theorem4_5_small_diam_le` (`Papers/arxiv_2509_01825/EdgeConnectivityBounds.lean`), and sharpness with the explicit $d = 5$ admissibility bound `lam ≤ ((n - 2 * lam - 2) / 2) * ((n - 2 * lam - 1) / 2)` proved in `theorem4_5_small_diam_sharpness` (`Papers/arxiv_2509_01825/EdgeConnectivitySharpness.lean`).

9. **`Corollary 5.5`(c) for $d = 5$, $\lambda \in \{2, 3, 4\}$ (Section 5, lines 644–655)**:
   - *Source statement*: Writes $\frac{(n + 2)^2}{4}$ (even $n$) and $\frac{(n + 7)(n - 3)}{4} + 6$ (odd $n$) for $\lambda = 2$, with shifts $-3$ for $\lambda = 3$ and $-8$ for $\lambda = 4$.
   - *Discrepancy*: Evaluating `Theorem 5.4`(c) yields $\frac{(n - 2)^2}{4}$ (even $n$) and $\frac{(n - 1)(n - 3)}{4}$ (odd $n$) for $\lambda = 2$, shifted by $-3$ for $\lambda = 3$ and by $-8$ for $\lambda = 4$. At $d = 5, \lambda = 2$, $G((1, 2, 2, 2, 2, 1))$ ($n = 10$) has $16 < 36$ edges and $G((1, 2, 1, 2, 2, 1))$ ($n = 9$) has $12 < 30$ edges.
   - *Formalization & counterexample*: `erratum9_diam5_lam2_n10_n9` in `Papers/arxiv_2509_01825/ErrataCounterexamples.lean`; repaired in `corollary4_8_bounds` (`Papers/arxiv_2509_01825/EdgeConnectivitySharpness.lean`).

10. **`Lemma 5.2` Claims 3–4 (`n_i = 1` for $\lambda \in \{3, 4\}$, $d \ge 9$) (Section 5, lines 484–500)**:
    - *Source statement*: Asserts in `Lemma 5.2` Claim 4 that every non-beaten `(B1)`–`(B6)` sequence for $\lambda \in \{3, 4\}$ satisfies $n_i \ge 2$ for all $1 \le i \le d - 1$ (ruling out interior distance layers of size $1$).
    - *Discrepancy*: Unlike $\kappa$-vertex-connectivity, $\lambda$-edge-connectivity ($\lambda \in \{3, 4\}$) permits an interior distance layer of size $1$ (a cut-vertex) flanked by layers of size $\ge \lambda$. In Claim 3 (line 485), the simultaneous shift $(n_{i+1} - 1, n_{i+2} - 1, n_{i+3} + 1, n_{i+4} + 1)$ changes $f(X)$ by $\lambda - n_{i+1} \le 0$, and in Claim 4 Case 4.2.1 ($j = 6$, lines 493–495) the proof obtains $n_2 = \lambda - 1$ without deriving a contradiction. At $\lambda = 3$, $d = 9$, $n = 26$, the sequence $X = (1, 3, 2, 4, 5, 3, 1, 3, 3, 1)$ has interior layer $X_6 = 1$, satisfies `(B1)`–`(B6)` as a strict local maximum under single-unit shifts, and realizes a $3$-edge-connected bipartite graph $G(X)$ of order $26$ and diameter $9$ with $70$ edges (while $m(G(X_{26,9}^{3})) = 74$).
    - *Formalization & counterexample*: `erratum10_lam3_d9_n26_interior_one` in `Papers/arxiv_2509_01825/ErrataCounterexamples.lean`; `Lemma 5.2`, `Theorem 5.3`, and `Corollary 5.5`(d) are formalized with `G.IsVertexConnected 2` when $d \ge 6$ and $\lambda \in \{3, 4\}$ (and unconditionally for $\lambda = 2$ in `theorem4_7_card_edgeFinset_le_lam2`).

11. **`Lemma 5.2` Claim 9, `Theorem 5.3`, & `Corollary 5.5`(d) for $(d, \lambda) = (6, 4)$ and $n \ge 2d + 8 = 20$ (Section 5, lines 536–586 & 658–685)**:
    - *Source statement*: Asserts in `Lemma 5.2` Claim 9 that when $\lambda = 4$, $d \ge 6$, and $n \ge 2d + 8$, shifting a unit from $n_{d-2}$ to $n_{d-3}$ whenever $n_{d-2} - n_{d-3} \ge 4$ strictly increases $f(X)$, and concludes in `Theorem 5.3` and `Corollary 5.5`(d) that $m(G) \le m(G(X_{n,6}^{4}))$ for every $4$-edge-connected bipartite graph $G$ of order $n \ge 20$ and diameter $6$.
    - *Discrepancy*: The Claim 9 calculation assumes $n_{d-4} = 2$ (which holds for $d \ge 7$, where $d - 4 \ge 3$). At $d = 6$, layer $d - 4$ is layer $2$, where $n_2 = \lambda - 1 = 3 \ne 2$, so shifting a unit from $n_4$ to $n_3$ changes $f(X)$ by $(n_2 - \lambda) + (n_4 - n_3 - 1) = (n_4 - n_3) - 2$. At $(n, d, \lambda) = (20, 6, 4)$, the sequence $X = (1, 4, 3, 3, 4, 4, 1)$ satisfies `(B1)`–`(B6)` and realizes a $4$-edge-connected bipartite graph $G(X)$ of order $20$ and diameter $6$ with $57$ edges, strictly exceeding $m(G(X_{20,6}^{4})) = m(G((1, 4, 3, 2, 5, 4, 1))) = 56$.
    - *Formalization & counterexample*: `erratum11_lam4_d6_n20_exceeds_lambdaExtremalSeq` in `Papers/arxiv_2509_01825/ErrataCounterexamples.lean`; repaired in `lemma4_6_not_beaten_eq_lambdaExtremalSeq`, `theorem4_7_card_edgeFinset_le`, and `corollary4_8_bounds` under `lam = 4 → 7 ≤ d ∨ n ≤ 2 * d + 7`.

## Source & Attribution

- **Title**: *Size of bipartite graphs with given diameter and connectivity constraints*
- **Author(s)**: Sonwabile Mafunda
- **Copyright**: Copyright © 2025 Sonwabile Mafunda (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2509.01825 (`arXiv:2509.01825v1`); arXiv math.CO (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This formalization covers all original definitions, propositions, lemmas, theorems, and corollaries in Sections 3–5 of Sonwabile Mafunda, *Size of bipartite graphs with given diameter and connectivity constraints* (`arXiv:2509.01825v1`) (Theorems 1.1–1.4 in Section 1 are cited prior-work results and are intentionally omitted), stated on canonical `SimpleGraph` carriers (`SimpleGraph.IsBipartite`, `SimpleGraph.diam`, `SimpleGraph.dist`, `SimpleGraph.IsVertexConnected`, `SimpleGraph.IsEdgeConnected`, `#G.edgeFinset`) and proved completely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) inside `namespace Papers.arxiv_2509_01825`.

Where statements in `arXiv:2509.01825v1` require boundary restrictions or formula corrections (for example, `Proposition 3.1` at `d ≥ 3`, `Lemma 4.2` / `Theorem 4.3` at `d = 4`, `Theorem 5.4`(b) at `d = 4` for odd `n` and `Theorem 5.4`(c) sharpness admissibility at `d = 5`, closed-form expressions and parity conditions in `Definition 5.1`, `Lemma 5.2` Claim 9, and `Corollary 5.5`(c)–(d), `G.IsVertexConnected 2` in `Theorem 5.3` / `Corollary 5.5`(d) when `d ≥ 6` and `\lambda \in \{3, 4\}`, and `(d, \lambda) ≠ (6, 4)` when `n ≥ 20`), both the sharp amended statements and compiling counterexamples to the original formulations are formalized.

## Module Structure

| Module | Paper Section | Contents |
| --- | --- | --- |
| `Papers/arxiv_2509_01825/SequentialSum.lean` | Sections 2–3 | Sequence potential `(f, g)`, lexicographic dominance `SeqBeats`, sequential sum graph `SeqGraph X`, bipartiteness, order, size, distance, diameter, and vertex/edge connectivity of `G(X)` |
| `Papers/arxiv_2509_01825/BipartiteBounds.lean` | Section 3 | Distance layers `distLayer`, distance degree sequence `distDegreeSeq`, parity of adjacent distances (`Proposition 3.2`), upper bound `m(G) ≤ f(X(u))` and equality characterization (`Proposition 3.3`) |
| `Papers/arxiv_2509_01825/CriticalAndConnectivity.lean` | Sections 3–5 | Bipartite diameter criticality (`Proposition 3.1`), sequence predicates `VertexConnLayerSeq` (`(A1)`–`(A5)`, `Proposition 4.1`) and `EdgeConnLayerSeq` (`(B1)`–`(B6)`, `Proposition 5.1`), single-unit shift operation `shiftOne` |
| `Papers/arxiv_2509_01825/VertexConnectivity.lean` | Section 4 | Extremal sequences `X_{n,d}^{\kappa}` (`Definition 4.1`), uniqueness under `SeqBeats` (`Lemma 4.2`), sharp size bounds and sharpness witnesses for `κ`-connected bipartite graphs (`Theorem 4.4` for `d = 3`, amended bound for `d = 4`, `Theorem 4.3` for `d ≥ 5`, `Corollary 4.5`) |
| `Papers/arxiv_2509_01825/EdgeConnectivitySeq.lean` | Section 5 | Extremal sequences `X_{n,d}^{\lambda}` (`Definition 5.1`) for `d ≥ 6`, `\lambda \in \{2, 3, 4\}`, verification of `(B1)`–`(B6)`, exact size `f(X_{n,d}^{\lambda})`, and realization by `G(X_{n,d}^{\lambda})` |
| `Papers/arxiv_2509_01825/EdgeConnectivityClaims.lean` | Section 5 | Positivity and `shiftOne` preservation for `(B1)`–`(B6)` and interior-layer lower bounds, `Lemma 5.2` Claims 1–2 |
| `Papers/arxiv_2509_01825/EdgeConnectivityClaims3.lean` | Section 5 | `Lemma 5.2` Claim 3 (`\lambda \in \{3, 4\}`, repaired without interior layers of size `1`) |
| `Papers/arxiv_2509_01825/EdgeConnectivityClaims5.lean` | Section 5 | `Lemma 5.2` Claim 5 (`(n_0, n_1, n_2) = (1, \lambda, \lambda - 1)`) |
| `Papers/arxiv_2509_01825/EdgeConnectivityClaims6.lean` | Section 5 | `Lemma 5.2` Claim 6 boundary peak eliminations (`r = d - 1` and `n_{d-2} = 4`, `\lambda = 4`, `d ≥ 7`) |
| `Papers/arxiv_2509_01825/EdgeConnectivityClaims6Aux.lean` | Section 5 | `Lemma 5.2` Claim 6 tail-equality and plateau shift reductions (`\lambda = 4`, `d ≥ 7`) |
| `Papers/arxiv_2509_01825/EdgeConnectivityClaims6Sharp.lean` | Section 5 | `Lemma 5.2` Claim 6 sharp interior-peak shift inequalities (`\lambda = 4`, `d ≥ 7`) |
| `Papers/arxiv_2509_01825/EdgeConnectivityClaims6Peak.lean` | Section 5 | `Lemma 5.2` Claim 6 layer-3 reduction `n_3 = 2` (`\lambda = 4`, `d ≥ 7`) |
| `Papers/arxiv_2509_01825/EdgeConnectivityLemma.lean` | Section 5 | `Lemma 5.2` Claims 6–9, uniqueness `X = X_{n,d}^{\lambda}` (`Lemma 5.2`), and `f(X) ≤ f(X_{n,d}^{\lambda})` |
| `Papers/arxiv_2509_01825/EdgeConnectivityBounds.lean` | Section 5 | Parameter admissibility from `(B1)`–`(B6)`, `Theorem 5.3` (`d ≥ 6`), and `Theorem 5.4` upper bounds (`d \in \{3, 4, 5\}`) |
| `Papers/arxiv_2509_01825/EdgeConnectivitySharpness.lean` | Section 5 | Sharpness realizations for `Theorem 5.4` (`d \in \{3, 4, 5\}`) and closed-form `Corollary 5.5` bounds and sharpness (`d ≥ 3`) |
| `Papers/arxiv_2509_01825/ErrataCounterexamples.lean` | Sections 3–5 | Compiling `SimpleGraph` counterexamples for all eleven formalization notes |
| `Papers/arxiv_2509_01825.lean` | All | Root re-export module |

## Main Formalized Results

- **Distance Layers & Sequential Sum Bounds (Section 3)**:
  - `bipartite_adj_dist_eq_sub_or_add_one` (`Proposition 3.2`): adjacent vertices in a bipartite graph have distances differing by `±1` from any root vertex.
  - `card_edgeFinset_le_seqF_distDegreeSeq` & `iso_seqGraph_of_card_edgeFinset_eq_seqF` (`Proposition 3.3`): `#G.edgeFinset ≤ seqF (distDegreeSeq G u)` with equality if and only if `G ≃g SeqGraph (distDegreeSeq G u)`.
  - `isBipartiteDiameterCritical_iff_exists_seqGraph` (`Proposition 3.1`, repaired for `3 ≤ G.diam`): a connected bipartite graph of diameter `d ≥ 3` is bipartite diameter critical if and only if `G ≃g SeqGraph X` for some positive sequence `X` with `X 0 = X d = 1`.
- **Vertex Connectivity Bounds (Section 4)**:
  - `lemma3_6_not_beaten_eq_kappaExtremalSeq` (`Lemma 4.2`, `d ≥ 5`): any `VertexConnLayerSeq` (`(A1)`–`(A5)`) sequence not beaten under `SeqBeats` equals `kappaExtremalSeq n d kappa`.
  - `theorem3_5_diam_three_le` (`Theorem 4.4`, `d = 3`), `diam_four_vertex_connected_le` and `diam_four_vertex_connected_sharpness` (repaired `d = 4` bound `#G.edgeFinset ≤ (n - 1)^2 / 4`), `theorem3_7_card_edgeFinset_le` (`Theorem 4.3`, `d ≥ 5`), and `corollary3_8_bounds` / `corollary3_8_sharpness` (`Corollary 4.5`).
- **Edge Connectivity Bounds (Section 5)**:
  - `lemma4_6_not_beaten_eq_lambdaExtremalSeq` (`Lemma 5.2`, `d ≥ 6`, `\lambda \in \{2, 3, 4\}`): any `EdgeConnLayerSeq` (`(B1)`–`(B6)`) sequence not beaten under `SeqBeats` (with no interior layer of size `1` when `\lambda \in \{3, 4\}`) equals `lambdaExtremalSeq n d lam`.
  - `theorem4_7_card_edgeFinset_le` (`Theorem 5.3`, `d ≥ 6`), `theorem4_7_card_edgeFinset_le_lam2` (unconditional for `\lambda = 2`), `theorem4_5_small_diam_le` & `theorem4_5_small_diam_sharpness` (`Theorem 5.4`, `d \in \{3, 4, 5\}`), and closed-form `corollary4_8_bounds` & `corollary4_8_sharpness` (`Corollary 5.5`, `d ≥ 3`).
