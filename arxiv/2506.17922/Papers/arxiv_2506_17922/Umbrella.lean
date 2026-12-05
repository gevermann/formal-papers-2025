module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aleams Barra, "A Unified Approach to Total
   Vertex Irregularity Strength", arXiv:2506.17922, https://arxiv.org/abs/2506.17922. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_17922.Defs
public import Papers.arxiv_2506_17922.CyclesAndPaths
public import Papers.arxiv_2506_17922.PrismsAndWheels
public import Papers.arxiv_2506_17922.Helms
public import Papers.arxiv_2506_17922.CompleteAndFriendship
public import Papers.arxiv_2506_17922.TwoRegularCycles
public import Papers.arxiv_2506_17922.TwoRegular

/-!
# Total Vertex Irregularity Strength via $\{1, s\}$-Edge Labelings (`arXiv:2506.17922`)

Umbrella module re-exporting the complete formalization of Aleams Barra, *A Unified Approach to
Total Vertex Irregularity Strength* (`arXiv:2506.17922`), formalized in Lean 4 with standard Lean
axioms.

## Formalized Modules

- `Papers.arxiv_2506_17922.Defs`: total labelings, edge-induced vertex sums $\omega_E(v)$,
  vertex weights $\mathrm{wt}(v)$, $k$-irregular total labelings, total vertex irregularity
  strength $\mathrm{tvs}(G)$, $\{1, s\}$-edge labelings, partitioned bucket-extension builders,
  the Bača–Jendrol'–Miller–Ryan lower bound $\mathrm{tvs}(G) \ge \lceil (|V| + \delta) /
  (\Delta + 1) \rceil$, wheel degree helpers, and the helm ($H_n$) graph carrier.
- `Papers.arxiv_2506_17922.CyclesAndPaths`: cyclic $\{1, s\}$-segment edge labeling and
  three-bucket API, $\mathrm{tvs}(C_n) = \lceil (n + 2) / 3 \rceil$, $\mathrm{tvs}(P_n) =
  \lceil (n + 1) / 3 \rceil$ ($n = 1$ and $n \ge 3$), and the $P_2$ counterexample.
- `Papers.arxiv_2506_17922.PrismsAndWheels`: $\mathrm{tvs}(D_n) = \lceil n / 2 \rceil + 1$
  (on canonical `SimpleGraph.prismGraph`) and $\mathrm{tvs}(W_n) = \lceil (n + 3) / 4 \rceil$
  ($n \ge 3$, on canonical `SimpleGraph.wheelGraph`).
- `Papers.arxiv_2506_17922.Helms`: $\mathrm{tvs}(H_n) = \lceil (n + 1) / 2 \rceil$ ($n \ge 3$).
- `Papers.arxiv_2506_17922.CompleteAndFriendship`: $\mathrm{tvs}(F_n) = \lceil (2n + 2) / 3
  \rceil$ ($n \ge 2$, plus $n = 0, 1$), $\mathrm{tvs}(K_n) = 2$ ($n \ge 3$, plus $n = 2$ and the
  even-$n$ proof-threshold counterexample), and $\mathrm{tvs}(K_{n,n}) = 3$ ($n \ge 3$, plus
  $n = 1, 2$).
- `Papers.arxiv_2506_17922.TwoRegularCycles` & `Papers.arxiv_2506_17922.TwoRegular`: sorted
  cycle decomposition of finite simple $2$-regular graphs, glued disjoint-union $\{1, s\}$-edge
  labelings, and the main theorem $\mathrm{tvs}(G) = \lceil (|V(G)| + 2) / 3 \rceil$ for every
  finite simple $2$-regular graph $G$.
-/

@[expose] public section

namespace Papers.arxiv_2506_17922

end Papers.arxiv_2506_17922
