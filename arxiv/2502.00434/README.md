# Compilation and Fast Model Counting beyond CNF

Lean 4 (`v4.36.0`) formalization of Alexis de Colnet, Stefan Szeider, and Tianwei Zhang,
*"Compilation and Fast Model Counting beyond CNF"* (`arXiv:2502.00434`,
DOI `10.24963/ijcai.2024/367`).

All declarations live in `namespace Papers.arxiv_2502_00434`, exported via
[arxiv-2502.00434.lean](Papers/arxiv_2502_00434/), and are proved completely (`0` `sorry`,
`0` `admit`, `0` `native_decide`) under standard Lean axioms.

## Source & Attribution

- **Title**: *Compilation and Fast Model Counting beyond CNF*
- **Author(s)**: Alexis de Colnet, Stefan Szeider, Tianwei Zhang
- **Copyright**: Copyright © 2025 Alexis de Colnet, Stefan Szeider, Tianwei Zhang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2502.00434 (`arXiv:2502.00434`); DOI: https://doi.org/10.24963/ijcai.2024/367; Published (cs.CC, DOI 10.24963/ijcai.2024/367)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Upstream Reuse

Every compiled definition, lemma, proposition, theorem, and corollary in
`main.tex` (`arXiv:2502.00434`) is formalized under standard Lean
axioms, including full self-contained proofs of the external results cited or sketched in the paper:

- Graph treewidth, tree attachment, and rooted trees: `PaperLib.Combinatorics.GraphMinor.Treewidth`,
  `PaperLib.Combinatorics.GraphMinor.TreeAttachment`, and
  `PaperLib.Combinatorics.SimpleGraph.RootedTree` (`SimpleGraph.IsTreeDecomposition`,
  `SimpleGraph.HasTreewidthLe`, `SimpleGraph.attachTree`), with Kloks's nice tree decomposition
  theorem proved in [NiceTreeDecomp.lean](Papers/arxiv_2502_00434/NiceTreeDecomp.lean).
- Expander graph families (used for the exponential OBDD/d-SDNNF lower bound):
  `CslibFrontier.Foundations.Combinatorics.Expander.Existence` and
  `CslibFrontier.Foundations.Combinatorics.Expander.SimpleGraph` (`Cslib.RotationMap.expander`,
  `Cslib.RotationMap.le_edgeExpansion_expander`,
  `Cslib.RotationMap.edgeExpansion_mul_card_div_three_le_card_interedges`).
- Subset zeta/Möbius inversion: `CslibFrontier.Foundations.BooleanAnalysis.SubsetZeta` and
  `CslibFrontier.Foundations.BooleanAnalysis.CoveringProduct` (`Cslib.BitString.subsetZeta`,
  `Cslib.BitString.subsetMobius`, `Cslib.BitString.subsetMobius_subsetZeta`,
  `Cslib.BitString.subsetZeta_subsetMobius`).
- Rooted tree acyclicity helpers: `TauCeti.Combinatorics.SimpleGraph.Acyclic`.
- Cooley–Tukey and Bluestein FFT, Oberst finite abelian group convolution, Yates DP, CNF-to-d-SDNNF
  FPT compilation (Bova–Capelli–Mengel–Slivovsky), and adversarial rectangle-cover lower bounds are
  all proved directly under standard Lean axioms.

## Module Organization

| Module | Contents |
| :--- | :--- |
| [NiceTreeDecomp.lean](Papers/arxiv_2502_00434/NiceTreeDecomp.lean) | Nice tree decompositions, below-bag separators, and Kloks's theorem |
| [Foundations.lean](Papers/arxiv_2502_00434/Foundations.lean) | Constraint systems, incidence/dual graphs, `tw_i ≤ tw_d + 1`, CNF formulas, vtrees |
| [Circuits.lean](Papers/arxiv_2502_00434/Circuits.lean) | NNF/DNNF/d-DNNF/SDNNF/d-SDNNF circuits, complete OBDDs, width and slimness |
| [SlimBase.lean](Papers/arxiv_2502_00434/SlimBase.lean) | Vtree balanced cuts, OBDD slices, generic ranked-DAG compiler `DagSpec` |
| [SlimHierarchy.lean](Papers/arxiv_2502_00434/SlimHierarchy.lean) | Complete OBDD to complete d-SDNNF (`O(h^3)` general, `O(h)` right-linear) |
| [SDNNFToOBDD.lean](Papers/arxiv_2502_00434/SDNNFToOBDD.lean) | Complete SDNNF to complete OBDD (`2^(2^h)`) |
| [RankLowerBounds.lean](Papers/arxiv_2502_00434/RankLowerBounds.lean) | Monotone 2-DNF SDNNF upper bound and GF(2) disjointness-matrix rank lower bounds |
| [SlimSeparation.lean](Papers/arxiv_2502_00434/SlimSeparation.lean) | Expander-based `O(n)`-slim SDNNF vs `2^(Ω(n))/n` OBDD/d-SDNNF separation |
| [STS.lean](Papers/arxiv_2502_00434/STS.lean) | STS/CSTS definitions, commutativity congruence, monoid structure, example CSTSs |
| [CSTS.lean](Papers/arxiv_2502_00434/CSTS.lean) | Layered OBDD symmetrization, modulo periodicity, OBDD-to-CSTS simulation |
| [TseitinEncoding.lean](Papers/arxiv_2502_00434/TseitinEncoding.lean) | Tseitin CNF encoding, unique auxiliary extension, existential forgetting |
| [TseitinForgetting.lean](Papers/arxiv_2502_00434/TseitinForgetting.lean) | Linear-time d-SDNNF trimming, `lemma:forget_Tseitin_variables`, `lemma:mergeTD` |
| [VtreeExtractCore.lean](Papers/arxiv_2502_00434/VtreeExtractCore.lean) | Binary rooted tree decomposition setup and vtree extraction core |
| [VtreeExtraction.lean](Papers/arxiv_2502_00434/VtreeExtraction.lean) | `lemma:stepOne` vtree extraction with same-tree width-1 decompositions |
| [TseitinCompilation.lean](Papers/arxiv_2502_00434/TseitinCompilation.lean) | `lemma:stepThree` and combined `O(k · h)`-treewidth Tseitin CNF encoding |
| [GateSeq.lean](Papers/arxiv_2502_00434/GateSeq.lean) | Multi-output d-SDNNF gate-sequence combinators for bottom-up compilation |
| [CNFFPTCompile.lean](Papers/arxiv_2502_00434/CNFFPTCompile.lean) | `theorem:cnf_fpt_compile` (Bova–Capelli–Mengel–Slivovsky CNF-to-d-SDNNF DP) |
| [FPTCompilation.lean](Papers/arxiv_2502_00434/FPTCompilation.lean) | `theorem:main_fpt_compile` and `theorem:intro_thm` (bounded-residual compilation) |
| [CliqueSystems.lean](Papers/arxiv_2502_00434/CliqueSystems.lean) | Hard `k`-clique systems `F_{G,k}`, OBDD width bounds, incidence treewidth |
| [AdversarialGame.lean](Papers/arxiv_2502_00434/AdversarialGame.lean) | Rectangles, adversarial game cover number `R_a(f)`, linear DNNF/SDNNF bounds |
| [LowerBounds.lean](Papers/arxiv_2502_00434/LowerBounds.lean) | Balanced vtree cuts, rectangle-ratio calculus, `(n/k)^Ω(k)` d-SDNNF lower bound |
| [ModelCounting.lean](Papers/arxiv_2502_00434/ModelCounting.lean) | Nice-TD dynamic programming setup `N(t, α, s̄)` and node recurrences |
| [FastTransforms.lean](Papers/arxiv_2502_00434/FastTransforms.lean) | Group convolution, multi-dimensional DFT, Oberst theorem, Cooley–Tukey & Bluestein FFT |
| [SubsetTransforms.lean](Papers/arxiv_2502_00434/SubsetTransforms.lean) | Subset zeta/Möbius transforms, union product, and `O(n · 2^n)` Yates DP |
| [FastModelCounting.lean](Papers/arxiv_2502_00434/FastModelCounting.lean) | Brute-force `O(w^(2k) |G_F|)` and one-sided `O((2w)^k k log w |G_F|)` counting |
| [ModuloModelCounting.lean](Papers/arxiv_2502_00434/ModuloModelCounting.lean) | Mixed clause+modulo `O(w^k k log w |G_F|)` and clause+XOR `O(2^k k |G_F|)` counting |

## Theorem Correspondence

| Source item (`main.tex`) | Lean declaration(s) in `Papers.arxiv_2502_00434` |
| :--- | :--- |
| Theorem (`theorem:intro_thm`, L148) | `intro_fpt_compile`, `HasBoundedResiduals.hasCompleteOBDDWidthLe` |
| Theorem (Section 1, L171) | `dynamic_brute_force_model_counting` |
| Theorem (`theorem:cnf_fpt_compile`, L251) | `cnf_fpt_compile` |
| Definitions: $h$-slim OBDD/SDNNF (L270, L283) | `IsSlimForCompleteOBDD`, `IsSlimForCompleteSDNNF` |
| Lemma (`lemma:slimOBDDgiveNiceSDNNF`, L292) & Claim (`claim:split_OBDD`, L426) | `CompleteOBDD.toCompleteSDNNF`, `IsSlimForCompleteOBDD.isSlimForCompleteSDNNF`, `CompleteOBDD.toCompleteSDNNF_of_rightLinear` |
| Lemma (Section 3.1, L446) | `NNFCircuit.toCompleteOBDD_of_rightLinear`, `IsSlimForCompleteSDNNF.isSlimForCompleteOBDD` |
| Lemma (`lemma:slimSDNNF_do_not_give_slimOBDD`, L460) | `exists_slimSDNNF_exp_obdd_and_dSDNNF_lowerBound` |
| Theorem (`theorem:main_fpt_compile`, L476) | `main_fpt_compile` |
| Definition: STS/CSTS & Lemma (L484, L490) | `STS`, `STS.IsCommutative`, `STS.IsCommutative.delta_append_eq`, `exists_noncomm_sts_delta_append_ne` |
| Definition: describes / state size (L499) | `STS.Describes`, `STS.DescribesModFlip`, `HasStateSizeLe` |
| Lemma (`lemma:commutative`, L552) | `LayeredOBDD.exists_commutative_of_isSymmetric` |
| Lemma (`moduloPattern`, L560) | `LayeredOBDD.exists_moduloPattern`, `LayeredOBDD.exists_moduloPattern_pos` |
| Lemma (`OBDDtoSTS`, L570) | `exists_csts_of_isSymmetric_obdd`, `exists_csts_modFlip_of_isLiteralSymmetric_obdd`, `exists_symmetric_obdd_width_one_no_one_state_csts` |
| Lemma (`lemma:forget_Tseitin_variables`, L680) | `forget_tseitin_variables`, `untrimmed_existForget_not_det` |
| Lemma (`lemma:stepOne`, L698) | `exists_vtrees_and_td_of_td` |
| Lemma (`lemma:mergeTD`, L732) | `mergeTD` |
| Lemma (`lemma:stepThree`, L752) | `tseitinCNF_td_of_vtree_td`, `exists_tseitinCNF_encoding_treewidth` |
| Theorem (`theorem:lowerBound`, L945) | `cliqueSystem_dsdnnf_lower_bound` |
| Lemma (`lemma:models_are_ordered_k_cliques`, L987) | `cliqueAssignment_satisfies`, `satisfies_cliqueSystem_iff` |
| Lemma (`lemma:chi_uv_are_slim_for_complete_OBDD`, L998) | `hasCompleteOBDDWidthLe_chiEdge`, `hasCompleteOBDDWidthLe_chiEdge_five` |
| Lemma (`lemma:chi_i_are_slim_for_complete_OBDD`, L1005) | `hasCompleteOBDDWidthLe_chiVertex` |
| Lemma (`lemma:tw_at_most_k`, L1012) | `incidenceTreewidth_cliqueSystem_le`, `incidenceTreewidth_cliqueSystem_fin2_one` |
| Definitions: Rectangle, Rectangle Cover (L1024, L1028) | `IsRectangle`, `IsRectangleCover` |
| Theorem (`theorem:adversarialLowerBound`, L1040) | `adversarialCoverNum_le_numGates_add_one`, `adversarialCoverNum_le_three_mul_numGates_add_one`, `exists_completeDSDNNF_lt_two_pow_adversarial` |
| Lemma (`lemma:goodCut`, L1046) | `Vtree.exists_goodCut`, `Vtree.not_exists_goodCut_card_one` |
| Lemma (`lemma:models_of_rectanlge`, L1055) | `orderedClique_range_eq_of_mem_rectangle`, `card_filter_rectangle_le` |
| Lemma (`lemma:calculus`, L1086) | `calculus_rectangle_ratio` |
| Theorem (`dynamic-brute-force-time`, L1113) | `dynamic_brute_force_model_counting` |
| Definition (`N-def`, L1123) | `dpSet`, `dpCount`, `dpCount_root_eq_modelCount` |
| Lemmas (`join-lemma`, `introduceLemma`, `forgetLemma`, `leaf-lemma`, L1136–1227) | `dpCount_join`, `dpCount_introduce_var`, `dpCount_introduce_con`, `dpCount_forget_var`, `dpCount_forget_con`, `dpCount_leaf` |
| Theorem (`theorem:one-sided`, L1252) | `one_sided_model_counting` |
| Theorem (`theorem:modulo`, L1257) | `modulo_model_counting` |
| Theorem (`polynomial-multiplication`, L1265) | `tensorConv_fft_theorem` |
| Definition & Theorem (`union-product`, L1298, L1302) | `zetaTransform`, `moebiusTransform`, `unionProduct`, `fast_union_product_theorem`, `paperMoebiusFormula_counterexample` |
| Definition & Theorem (`convolution-theorem`, L1307, L1311) | `groupConv`, `oberst_convolution_theorem` |
| Lemma (`group-lemma`, L1316) | `modCSTSFamilyAddEquiv` |
| Corollary (Section 5.2, L1346) | `clause_xor_model_counting` |

## Formalization Notes

The following compiled statement discrepancies in `main.tex`
(`arXiv:2502.00434`) were identified during formalization; each is accompanied by a compiling
counterexample and a sharp repair proved under standard Lean axioms:

1. **STS concatenation congruence requires commutativity (Section 3.2, `main.tex:490–492`)**:
   The unnumbered lemma states $\delta(l_1) = \delta(l_1') \land \delta(l_2) = \delta(l_2') \implies
   \delta(l_1 l_2) = \delta(l_1' l_2')$ for an arbitrary STS, though its proof uses commutativity.
   `exists_noncomm_sts_delta_append_ne` constructs a 3-state non-commutative STS where the
   conclusion fails; `STS.IsCommutative.delta_append_eq` proves the statement for commutative STSs.

2. **OBDD-to-CSTS state-size bound requires $w \ge 2$ (`OBDDtoSTS`, `main.tex:570–573`)**:
   At width $w = 1$, $\lfloor (w + 1)^2 / 4 \rfloor = 1$, which cannot describe a non-constant
   symmetric function such as $f(x_0) = x_0$
   (`exists_symmetric_obdd_width_one_no_one_state_csts`). The repaired theorems
   `exists_csts_of_isSymmetric_obdd` and `exists_csts_modFlip_of_isLiteralSymmetric_obdd` assume
   $2 \le w$.

3. **Tseitin encoding output clause and minor typo (Section 4.1, `main.tex:665, 671`)**:
   Line 665 defines $H^{\text{Tseitin}}_D$ as the conjunction of gate equivalences without the
   output unit clause $z_{\text{output}}$; without that unit clause every input assignment extends
   to a satisfying assignment (`tseitinEquivOnly_always_satisfiable`). Line 671 also writes $g$
   for $z_g$ in $(\bar z_{g_2} \lor z_g)$. `tseitinCNF` includes the unit clause $\{z_{\text{output}}\}$.

4. **Existential forgetting of Tseitin variables requires trimming dead branches
   (`lemma:forget_Tseitin_variables`, `main.tex:680–682`)**:
   Directly replacing $Z$-literals by $1$ can break determinism at dead unsatisfiable or
   unreachable $\lor$-gates (`untrimmed_existForget_not_det`). Composing with the linear-time
   trimming pass `NNFCircuit.trim` removes dead branches while preserving `(τ, lam)` and size
   (`forget_tseitin_variables`).

5. **Clique-system incidence treewidth requires $k \ge 2$ (`lemma:tw_at_most_k`,
   `main.tex:1012–1016`)**:
   Combining dual treewidth $\le k$ with $\mathrm{tw}_i \le \mathrm{tw}_d + 1$ gives $\le k + 1$,
   and for $k = 1$ the incidence graph of $F_{K_2, 1}$ contains a $4$-cycle and has treewidth
   $2 > 1$ (`incidenceTreewidth_cliqueSystem_fin2_one`). For all $k \ge 2$, a direct bag
   construction proves $\mathrm{tw}_i(F_{G, k}) \le k$ (`incidenceTreewidth_cliqueSystem_le`).
   In `lemma:chi_uv_are_slim_for_complete_OBDD` (`main.tex:1002`), the intermediate constraint
   $\sum_{i \in [k]} x_i[uv] = 1$ requires OBDD width $3$ for $k \ge 3$ rather than $2$, while the
   lemma's stated upper bound of $8$ holds directly (in fact width $5$,
   `hasCompleteOBDDWidthLe_chiEdge_five`).

6. **Adversarial rectangle-cover lower bound is linear, not exponential, in $R_a(f)$
   (`theorem:adversarialLowerBound`, `main.tex:1040–1042`)**:
   Line 1041 prints $|D| \ge 2^{R_a(f)}$ for complete DNNFs computing $f$. On $F_{K_{150}, 3}$,
   `adversarialCoverNum_cliqueSystem_ge` gives $R_a \ge 50$, while compiling its
   $150 \cdot 149 \cdot 148$ models over a right-linear vtree yields a complete d-SDNNF of size
   $< 2^{50} \le 2^{R_a}$ (`exists_completeDSDNNF_lt_two_pow_adversarial`). The sharp linear
   bounds $R_a(f) \le |D| + 1$ for complete SDNNFs (`adversarialCoverNum_le_numGates_add_one`) and
   $R_a(f) \le 3 |D| + 1$ for general SDNNFs (`adversarialCoverNum_le_three_mul_numGates_add_one`)
   suffice for the $(n/k)^{\Omega(k)}$ lower bound in `theorem:lowerBound`
   (`cliqueSystem_dsdnnf_lower_bound`).

7. **Balanced vtree cut requires $k \ge 2$ (`lemma:goodCut`, `main.tex:1046–1048`)**:
   For $|Y| = 1$, no subset satisfies $1/3 \le |X_i \cap Y| \le 2/3$
   (`Vtree.not_exists_goodCut_card_one`). `Vtree.exists_goodCut` establishes the bound for all
   $k \ge 2$.

8. **Subset Möbius transform exponent sign (Section 5.2, `main.tex:1299`)**:
   Line 1299 prints $(-1)^{|Y \cap X|}$ instead of $(-1)^{|X \setminus Y|}$.
   `paperMoebiusFormula_counterexample` verifies on `Fin 1` that the literal formula evaluates to
   $-1$ on the singleton indicator at $\{0\}$, whereas `unionProduct` and the standard Möbius
   transform `moebiusTransform` both evaluate to $1$.

9. **Section 5 treewidth bag-size convention and Oberst operation count
   (`main.tex:1113–1349`, `main.tex:1312`)**:
   Under the standard treewidth convention $|b(t)| \le k + 1$, explicit Section 5 operation bounds
   are stated in terms of $k + 1$ (matching $O(w^{2k})$, $O((2w)^k k \log w)$, $O(w^k k \log w)$,
   and $O(2^k k)$ for fixed $w \ge 2$). In `convolution-theorem` (`main.tex:1312`), the exact
   axis-by-axis DFT counts are $|G| \sum_i (N_i - 1)$ additions and $|G| \sum_i N_i$
   multiplications (`oberstDftAdds_eq`, `oberstDftMuls_eq`).
