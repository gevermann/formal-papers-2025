# Variable Stepsize Relocated Fixed-Point Iterations and Resolvent Splitting

## Formalization Notes

The following six mathematical statement discrepancies were identified while formalizing the compiled source `R1-arxiv.tex` (`arXiv:2507.07428v3`). Each entry has a compiling Lean 4 counterexample on genuine Hilbert-space carriers satisfying all standing assumptions of the paper and an adjusted formulation in [`ErrataCounterexamples.lean`](Papers/arxiv_2507_07428/ErrataCounterexamples.lean). All theorems are proved under standard Lean axioms with zero `sorry`s.

1. **Fact 3.7 and Definition 3.8 (Section 3.3) — Omitted weak sequential closedness hypothesis**:
   - *Statement discrepancy*: Fact 3.7 states *"Let $D \subseteq X$ be a nonempty sequentially closed set, and let $T : D \to X$ be a nonexpansive operator. Then $\operatorname{Id} - T$ is demiclosed"*, omitting the qualifier *"weakly"* before *"sequentially closed"*. Likewise, Definition 3.8 writes *"nonempty sequentially closed set"* while Remark 3.10 equates its singleton-parameter specialization with standard demiclosedness from Definition 2.1.
   - *Counterexample*: On $H = \ell^2(\mathbb{N})$ (`lp (fun _ : ℕ ↦ ℝ) 2`), the unit sphere $D = \{x \in H \mid \|x\| = 1\}$ is nonempty and norm-sequentially closed and $T = \operatorname{id}$ is $1$-Lipschitz on $D$, yet the standard basis $(e_n)$ in $D$ converges weakly to $0 \notin D$ while $(\operatorname{Id} - \operatorname{id})(e_n) = 0 \to 0$, falsifying weak-strong graph closure into $D$ (`erratum_fact37_demiclosed_sphere`, which also confirms that `IsParametricallyDemiclosed D {0} (fun x _ ↦ x)` holds without `IsWeaklySeqClosed D`).
   - *Adjusted formulation*: Assuming weak sequential closedness (`IsWeaklySeqClosed D`) yields demiclosedness of $\operatorname{Id} - T$ on $D$ (`isDemiclosed_sub_of_lipschitzOnWith`, `isSetDemiclosed_sub_of_lipschitzOnWith`) and singleton-parameter equivalence (`isParametricallyDemiclosed_singleton_iff`) in [`ParametricDemiclosed.lean`](Papers/arxiv_2507_07428/ParametricDemiclosed.lean).

2. **Proposition 4.8 (Section 4.2) — Index $n = 0$ in $z_n = J_{\gamma_{n-1} A} w_{n-1}$**:
   - *Statement discrepancy*: Proposition 4.8 states $(\forall n \in \mathbb{N})\; z_n = J_{\gamma_{n-1} A} w_{n-1}$, which is ill-indexed at $n = 0$ and disagrees with Algorithm 1's initialization $z_0 = J_{\gamma_0 A} x_0$ (even if $0 - 1$ is clamped to $0$).
   - *Counterexample*: For $A = \operatorname{Id}$ and $B = N_{\{0\}}$ on $\mathbb{R}$ ($0 \in \operatorname{zer}(A + B)$), constant stepsize $\gamma_n \equiv 1$, and $x_0 = 1$, Algorithm 1 gives $z_0 = 1/2$ and $w_0 = 1/2$, whereas $J_{\gamma_0 A}(w_0) = 1/4 \neq 1/2$ (`erratum_prop47_dr_reformulation_zero`).
   - *Adjusted formulation*: Writing $(\forall n \in \mathbb{N})\; z_n = J_{\gamma_n A} x_n$ (which coincides with $J_{\gamma_{n-1} A} w_{n-1}$ for all $n \ge 1$) yields the exact equivalence `isRelocatedDRSeq_iff` in [`DouglasRachford.lean`](Papers/arxiv_2507_07428/DouglasRachford.lean).

3. **Section 5.1 graph Laplacian — Diagonal entries of $L$**:
   - *Statement discrepancy*: Defining $L_{ii} := d_i$ (the degree of vertex $i$ in the full graph $G = (\mathcal{N}, \mathcal{E})$) rather than the degree $d'_i$ in the spanning subgraph $G' = (\mathcal{N}, \mathcal{E}')$ conflicts with $L = S S^*$ and $\ker(S^*) = \operatorname{span}\{\mathbf{1}\}$ whenever $\mathcal{E} \neq \mathcal{E}'$.
   - *Counterexample*: On the 3-vertex Malitsky--Tam graph `mtGraphDRSetting` ($N = 3$, $\mathcal{E}' = \{(0,1), (1,2)\}$, $\mathcal{E} = \mathcal{E}' \cup \{(0,2)\}$), vertex `0` has $d_0 = 2$ and $d'_0 = 1$, so `(printedGraphDR_L' G *ᵥ 1) 0 = 1 ≠ 0` and no matrix $Z$ can satisfy $Z Z^{\mathsf{T}} = L$ with $Z^{\mathsf{T}} \mathbf{1} = 0$ (`erratum2_graphDR_laplacian_and_degree`).
   - *Adjusted formulation*: Using the spanning-subgraph degree $d'_i$ on the diagonal (`graphDR_L'`) matches the Laplacian of `G'`, yielding $L' = Z Z^{\mathsf{T}}$ and $Z^{\mathsf{T}} \mathbf{1} = 0$ (`isLaplacianFactor_mtIncidenceMatrix` in [`MalitskyTamOp.lean`](Papers/arxiv_2507_07428/MalitskyTamOp.lean)).

4. **Fact 5.1(i) (Section 5.1) — Degree of vertex $1$**:
   - *Statement discrepancy*: Fact 5.1(i) states $d_1 = 1$ for any connected directed graph $G = (\mathcal{N}, \mathcal{E})$ satisfying $(i, j) \in \mathcal{E} \implies i < j$.
   - *Counterexample*: On the 3-vertex Malitsky--Tam graph `mtGraphDRSetting` ($N = 3$, $\mathcal{E} = \{(0,1), (0,2), (1,2)\}$), all hypotheses of Section 5.1 hold, yet vertex `0` (vertex $1$ in 1-based indexing) has out-edges to both `1` and `2`, giving $d_1 = 2 \neq 1$ (`erratum2_graphDR_laplacian_and_degree`).
   - *Adjusted formulation*: Replacing $d_1 = 1$ with the true identities $d_1^+ = 0$ (`inDeg 0 = 0`), $d_N^- = 0$ (`outDeg (N - 1) = 0`), and $d_i \ge 1$ for all vertices (`GraphDRSetting.graphDR_degree_facts` in [`GraphDROperator.lean`](Papers/arxiv_2507_07428/GraphDROperator.lean)).

5. **Section 5.2 Malitsky--Tam graph and change of variables — $N = 2$ degrees and rescaling**:
   - *Statement discrepancy*: Section 5.2 states for $N \ge 2$ that $(\forall i = 1, \dots, N)\; d_i = 2$, $d_N^+ = 2$, and the uniform rescaling $\gamma \gets \gamma/2$, $\theta \gets \theta/2$, $\mathbf{x} \gets \frac{1}{2}\mathbf{x}$ maps the graph-based DR operator to the Malitsky--Tam operator `mtOp`.
   - *Counterexample*: At $N = 2$, $\mathcal{E} = \{(0, 1)\}$ has a single edge, so `deg 0 = deg 1 = 1 ≠ 2`, `inDeg 1 = 1 ≠ 2`, and `graphDR_op = mtOp` holds unscaled (`3/4`), whereas the factor-2 rescaled formulas disagree (`2/3`, `5/12`, and `5/6` vs `3/4` on $A_0 = \operatorname{Id}$, $A_1 = N_{\{0\}}$, $\theta = 1/2$, $\gamma = 1$, $x = (1)$) (`erratum_mtTwo_degree_and_scaling`).
   - *Adjusted formulation*: Separating $N = 2$ (`mtGraphDRSetting_two_deg`, `graphDR_op_mtGraphDRSetting_eq_of_two`) from $N \ge 3$ (`mtGraphDRSetting_three_le_deg`, `graphDR_op_mtGraphDRSetting_eq_of_three_le` in [`MalitskyTamOp.lean`](Papers/arxiv_2507_07428/MalitskyTamOp.lean)) preserves both cases and downstream convergence in [`MalitskyTam.lean`](Papers/arxiv_2507_07428/MalitskyTam.lean). (A minor typographical extra closing parenthesis in the displayed formula for the graph-induced relocator $Q_{\delta \gets \gamma}$ in Section 5.2 is formalized with balanced parentheses in `mtQ`.)

6. **Algorithm 2 initialization (Section 5.2) — Stepsize index at $n = 0$**:
   - *Statement discrepancy*: Algorithm 2 initializes $z_0^1 = J_{\gamma_1 A_1}(x_0^1)$ using $\gamma_1$ rather than $\gamma_0$, which disagrees with Proposition 5.6 at $n = 0$.
   - *Counterexample*: With $N = 3$, $A_i = \operatorname{Id}$ on $\mathbb{R}$, $\theta = 1/2$, $\gamma_0 = 1$, $\gamma_n = 2$ for $n \ge 1$, and $\mathbf{x}_0 = (1, 0)$, the printed initialization yields $z_0^1 = J_{2 \operatorname{Id}}(1) = 1/3 \neq 1/2 = J_{\gamma_0 A_1}(x_0^1)$, falsifying Proposition 5.6 (`erratum3a_printedInit_violates_reformulation`).
   - *Adjusted formulation*: Initializing $z_0^1 = J_{\gamma_0 A_1}(x_0^1)$ (`IsMalitskyTamSeq`) restores the equivalence in `isMalitskyTamSeq_iff` ([`MalitskyTam.lean`](Papers/arxiv_2507_07428/MalitskyTam.lean)).

*Historical note on earlier preprint versions*: `arXiv:2507.07428v3` (`R1-arxiv.tex`) already uses the correct $2 P_{\overline{\operatorname{dom} A}} x - x$ reflection at $\gamma = 0$ in Corollary 3.6, cites Algorithm 1 in Proposition 4.8, and loops over $i = 2, \dots, N - 1$ in Algorithm 2. [`ErrataCounterexamples.lean`](Papers/arxiv_2507_07428/ErrataCounterexamples.lean) retains two supplementary sensitivity checks (`erratum1_printedExtDrOp_discontinuous` and `erratum3b_truncatedLoop_diverges`) originally written against an earlier draft, verifying that replacing $P_{\overline{\operatorname{dom} A}}$ with $P_{\overline{\operatorname{dom} B}}$ at $\gamma = 0$ breaks joint continuity in Corollary 3.6 and that truncating Algorithm 2's coordinate loop to $N - 2$ admits divergent iterates for $N = 3$.

## Source & Attribution

- **Title**: *Relocated Fixed-Point Iterations with Applications to Variable Stepsize Resolvent Splitting*
- **Author(s)**: Felipe Atenas, Heinz H. Bauschke, Minh N. Dao, Matthew K. Tam
- **Copyright**: Copyright © 2025 Felipe Atenas, Heinz H. Bauschke, Minh N. Dao, Matthew K. Tam (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2507.07428v3 (`arXiv:2507.07428v3`); arXiv math.OC (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Source coverage**: Covers all formalizable compiled mathematical content in `R1-arxiv.tex` (`arXiv:2507.07428v3`), spanning Sections 1–5 (with Section 6 consisting of concluding remarks), proved under standard Lean axioms with zero `sorry`s.
- **Adjusted source statements**: Six mathematical statement discrepancies in `arXiv:2507.07428v3` are documented with compiling Lean counterexamples and adjusted formulations in [`ErrataCounterexamples.lean`](Papers/arxiv_2507_07428/ErrataCounterexamples.lean) and `## Formalization Notes` above.

## Module Map

All paper-specific declarations live inside `namespace Papers.arxiv_2507_07428` and are exported through [`Papers/arxiv_2507_07428.lean`](Papers/arxiv_2507_07428/):

| Paper Section / Topic | Source Statements (`arXiv:2507.07428v3`) | Lean Module |
|---|---|---|
| Sec. 2 (Preliminaries: demiclosedness, averaged maps, resolvents, Robbins--Siegmund, Opial sequences) | Def. 2.1, Facts 2.2–2.5, Fact 2.7, Def. 2.8, Fact 2.9 | [`Preliminaries.lean`](Papers/arxiv_2507_07428/Preliminaries.lean) |
| Sec. 1 & 3.1–3.2 (Resolvent relocator, extended resolvent, DR bijection, joint continuity) | Sec. 1 DR operator & fixed-point set, Lem. 3.1, Prop. 3.2, Rem. 3.3, Prop. 3.4, Thm. 3.5, Cor. 3.6 | [`Resolvents.lean`](Papers/arxiv_2507_07428/Resolvents.lean) |
| Sec. 3.3 (Parametric demiclosedness principle) | Fact 3.7, Def. 3.8, Thm. 3.9, Rem. 3.10 | [`ParametricDemiclosed.lean`](Papers/arxiv_2507_07428/ParametricDemiclosed.lean) |
| Sec. 4.1 (Relocated fixed-point iterations, abstract convergence, Zarantonello counterexample) | Def. 4.1, Rem. 4.2, Rem. 4.3, Assump. 4.4, Thm. 4.5, Rem. 4.6 | [`RelocatedIteration.lean`](Papers/arxiv_2507_07428/RelocatedIteration.lean) |
| Sec. 1, 2 & 4.2 (Relocated Douglas--Rachford splitting, stepsize conditions, convergence, remarks) | Alg. 1, Fact 2.6, Lem. 4.7, Prop. 4.8, Lem. 4.9, Rem. 4.10, Cor. 4.11, Rem. 4.12, Rem. 4.13 | [`DouglasRachford.lean`](Papers/arxiv_2507_07428/DouglasRachford.lean) |
| Sec. 5.1 (Graph-based DR setting, matrices, block operator `A_γ`, warped resolvent, Fact 5.1) | Sec. 5.1 graph setting & operators, Fact 5.1 | [`GraphDROperator.lean`](Papers/arxiv_2507_07428/GraphDROperator.lean) |
| Sec. 5.1 (Graph-based DR fixed-point relocator, Lipschitz bound, weak convergence) | Lem. 5.2, Prop. 5.3, Cor. 5.4 | [`GraphDR.lean`](Papers/arxiv_2507_07428/GraphDR.lean) |
| Sec. 5.2 (Malitsky--Tam path incidence matrix, operator `mtOp`, correspondence with graph-DR) | Sec. 5.2 incidence matrix, change of variables, `mtOp` | [`MalitskyTamOp.lean`](Papers/arxiv_2507_07428/MalitskyTamOp.lean) |
| Sec. 5.2 (Frugal Malitsky--Tam relocator, Algorithm 2, reformulation, convergence) | Prop. 5.5, Alg. 2, Prop. 5.6, Cor. 5.7 | [`MalitskyTam.lean`](Papers/arxiv_2507_07428/MalitskyTam.lean) |
| Formalization notes counterexamples and sensitivity checks | Fact 3.7, Prop. 4.8, Sec. 5.1 Laplacian, Fact 5.1(i), Sec. 5.2 (`N = 2`), Alg. 2 initialization | [`ErrataCounterexamples.lean`](Papers/arxiv_2507_07428/ErrataCounterexamples.lean) |

General reusable prerequisites promoted to `PaperLib`:
- [`PaperLib/LinearAlgebra/Matrix/LaplacianFactor.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/LinearAlgebra/Matrix/LaplacianFactor.lean): injective Laplacian factorizations $L = Z Z^{\mathsf{T}}$, Kronecker lifting `kronIdCLM`, consensus projections, and Moore--Penrose pseudoinverses.
- [`PaperLib/Optimization/MonotoneOperator/SumRule.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Optimization/MonotoneOperator/SumRule.lean): Rockafellar's full-domain sum rule for maximally monotone operators, convexity of $\overline{\operatorname{dom}(A)}$, and strong convergence $J_{\gamma A} x \to P_{\overline{\operatorname{dom}(A)}} x$ as $\gamma \to 0^+$.
