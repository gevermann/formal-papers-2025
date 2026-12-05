# On the sensitivity of CDAWG-grammars (`arXiv:2503.02415`)

Lean 4 (`v4.36.0`) formalization of Hiroto Fujimaru and Shunsuke Inenaga,
*On the sensitivity of CDAWG-grammars* (`arXiv:2503.02415`).

Every compiled definition, fact, example, equation, lemma, and theorem of the paper is proved
unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) inside
`namespace Papers.arxiv_2503_02415`, including the main theorem showing that any single-character
edit operation (insertion, deletion, or substitution preserving the unique end-marker `$`)
increases the CDAWG-grammar size by at most $4 e(T) + 4$. Four localized source-statement
discrepancies encountered in the preprint (`main.tex` lines 536–540, 708, 867, and 936) are
documented collegially in `## Formalization Notes` below, each accompanied by a public compiling
counterexample and its sharp repair.

## Source & Attribution

- **Title**: *On the sensitivity of CDAWG-grammars*
- **Author(s)**: Hiroto Fujimaru, Shunsuke Inenaga
- **Copyright**: Copyright © 2025 Hiroto Fujimaru, Shunsuke Inenaga (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2503.02415 (`arXiv:2503.02415`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Upstream Carriers Reused

- **Context-free grammars (`Mathlib.Computability.ContextFreeGrammar`)**: `cdawgGrammar` is
  constructed directly as a `ContextFreeGrammar α` whose language is proved to be the singleton
  `{T}` (`cdawgGrammar_language`) and whose total RHS length satisfies `Fact 2` (`fact_Gsize`).
- **Unit edit distance (`Cslib.Algorithms.Lean.EditDistance`)**: `SingleEdit.editDist_unit_eq_one`
  and `SingleEdit.exists_of_editDist_eq_one` establish an exact bidirectional correspondence between
  end-marker-preserving `SingleEdit` operations and
  `Cslib.Algorithms.Lean.EditDistance.editDist Cslib.Algorithms.Lean.EditDistance.Costs.unit T T' = 1`,
  used to state the main sensitivity bound directly in terms of Levenshtein unit edit distance
  (`cdawgGrammar_sensitivity_of_editDist_eq_one`).

## Module Structure

- `Papers/arxiv_2503_02415.lean` — package umbrella re-exporting all 11 submodules.
- `Papers/arxiv_2503_02415/Defs.lean` — string positions (`begPos`, `endPos`), left/right
  maximality, `rexp`/`lexp`, `SingleEdit`, and partitions (`N`, `Q`, `N1`, `N2`, `N3`, `N3A`,
  `N3B`, `Q1`).
- `Papers/arxiv_2503_02415/CDAWG.lean` — `HasUniqueEndMarker`, Fact 1 (`fact_outdegree`),
  `cdawgSize`, suffix-link length (`slinkLen`), and unique in-edge interval covering.
- `Papers/arxiv_2503_02415/CDAWGGrammar.lean` — `cdawgGrammar`, `grammarSize`, Fact 2
  (`fact_Gsize`), language correctness (`cdawgGrammar_language`), Equation (1)
  (`grammarSize_sub_eq`), and Example 1 (`example_size_diff`).
- `Papers/arxiv_2503_02415/Periodicity.lean` — strong Fine–Wilf periodicity (`fine_wilf`), crossing
  3-occurrence bounds, `outDeg = 2` on `N3B`, `rightNodes`, and canonical edit normalization
  (`SingleEdit.exists_canonical`).
- `Papers/arxiv_2503_02415/EdgeSensitivity.lean` — Sections 2.1–2.2 (`U_star`, Lemmas 1–6,
  repaired no-double-shadow lemma, refined deleted-edge tracking) and public witness
  `literal_S_xL_counterexample`.
- `Papers/arxiv_2503_02415/InDegreeOne.lean` — suffix link (`slink`), unique parent (`parentOf`),
  Section 3.1 node partition (`V1`, `V2`, `V2a`, `V2b`, `V2c`), Lemma 8 (`lem_x_inedge`), `zLast`
  walk, and repaired Lemma 9 (`lem_position_of_z`).
- `Papers/arxiv_2503_02415/InDegreeOneCase2c.lean` — Cases 2(c)(I)/(II) (`V2c_I`, `V2c_II`, `Vy`,
  `Xy`, `Sy`, `Vz`, `Vz2`, `Vz1`, `Vz0`), Lemmas 10–15 (`lem_zl_injective`, repaired
  `lem_P_q_repaired`, `lem_injective_y`, `lem_size_VY`, `lem_size_N2`, `lem_arb_vone`), and public
  witnesses `literal_lem_position_of_z_counterexample` and `literal_lem_P_q_counterexample`.
- `Papers/arxiv_2503_02415/N3BSetup.lean`, `N3BLemmas.lean`, `N3B.lean` — complete self-contained
  proof of Section 2.3 (`|N₃B| ≤ |R_nodes| ≤ |MR(T)|`) and Lemma 7 (`lem_dt3`).
- `Papers/arxiv_2503_02415/GrammarSensitivity.lean` — Section 2.4 repaired Theorem 1
  (`lem_arb_edges`, `lem_arb_edges_refined`), public witness `literal_theorem1_counterexample`,
  Section 3.2 Equation (2) (`eqn_arb`), Lemma 16 (`lem_value_MT`), bidirectional `Cslib`
  `EditDistance` equivalence (`editDist_unit_eq_one`, `exists_of_editDist_eq_one`), Main Theorems
  (`cdawgGrammar_sensitivity_le`, `cdawgGrammar_sensitivity_of_editDist_eq_one`), and
  unconditional non-degenerate witness `main_theorem_nondegenerate_witness`.

## Source-to-Lean Fidelity Mapping

All declarations live in `namespace Papers.arxiv_2503_02415`.

| Paper item (`main.tex`) | Lean declaration(s) | Status |
| :--- | :--- | :--- |
| Sec. 1.1–1.2 Definitions (`BegPos`, `EndPos`, `LeftM`, `RightM`, `M`, `MR`, `rexp`, `lexp`, `CDAWG`, `e(T)`, `d_T`, `v^(1)`) (`main.tex:200-354`) | `begPos`, `endPos`, `LeftMax`, `RightMax`, `Maximal`, `MaximalRepeat`, `rexp`, `lexp`, `outDeg`, `cdawgEdges`, `cdawgSize`, `inDeg`, `inDegOneSet`, `inDegOneCount` (`Defs.lean`, `CDAWG.lean`) | Faithful |
| Fact 1 (`fact:outdegree`, `main.tex:311-314`) | `fact_outdegree` (`CDAWG.lean`) | Faithful |
| Sec. 1.3 CDAWG-grammar (`G_CDAWG`, `g(T)`) (`main.tex:355-401`) | `cdawgGrammar`, `grammarSize`, `cdawgGrammar_language` (`CDAWGGrammar.lean`) | Faithful |
| Fact 2 (`fact:Gsize`, `main.tex:402-405`) | `fact_Gsize` (`CDAWGGrammar.lean`) | Faithful |
| Equation (1) (`eqn:grammar_size`, `main.tex:447-450`) | `grammarSize_sub_eq` (`CDAWGGrammar.lean`) | Faithful |
| Example 1 (`ex:size_diff`, `main.tex:459-467`) | `example_size_diff` (`CDAWGGrammar.lean`) | Faithful |
| Sec. 2 Partitions (`N`, `Q`, `N_1`, `N_2`, `N_3`, `N_3A`, `N_3B`, `Q_1`) (`main.tex:495-535`) | `SingleEdit.N`, `Q`, `N1`, `N2`, `N3`, `N3A`, `N3B`, `Q1`, `union_N13A_N2Q_N3B`, `cdawgSize_edited_eq_sum_parts` (`Defs.lean`, `EdgeSensitivity.lean`) | Faithful |
| Lemma 1 (no double shadowing, `main.tex:586-590`) | `SingleEdit.lem_no_double_shadow_repaired` (`EdgeSensitivity.lean`); Note #1 witness `literal_S_xL_counterexample` | Repaired (Note #1) |
| Lemma 2 (`lem:N1edge`, `main.tex:600-604`) | `SingleEdit.U_star`, `U_star_mem_maximalSet`, `U_star_injOn`, `outDeg_le_outDeg_U_star_add_two` (`EdgeSensitivity.lean`) | Repaired (Note #1) |
| Lemma 3 (`lem:dt1`, `main.tex:632-635`) | `SingleEdit.lem_dt1` (`EdgeSensitivity.lean`) | Faithful |
| Lemma 4 (`\mathcal{J}(T) ≤ |N_2| + e(T)`, `main.tex:652-654`) | `SingleEdit.lem_uc_le`, `SingleEdit.lem_uc_refined` (`EdgeSensitivity.lean`) | Generalizes (retains deleted-edge term) |
| Lemma 5 (`lem:size_L`, `main.tex:665-675`) | `SingleEdit.lem_size_L`, `SingleEdit.card_N2_add_card_Q1_le` (`EdgeSensitivity.lean`) | Faithful |
| Lemma 6 (`lem:dt2`, `main.tex:685-688`) | `SingleEdit.lem_dt2`, `SingleEdit.lem_dt2_refined` (`EdgeSensitivity.lean`) | Generalizes (full `N₂ ∪ Q` + deleted-edge term) |
| Lemma 7 (`lem:dt3`, `main.tex:695-698`) | `SingleEdit.card_N3B_le_card_rightNodes`, `SingleEdit.card_N3B_le_card_maximalRepeat`, `SingleEdit.lem_dt3` (`N3BSetup.lean`, `N3BLemmas.lean`, `N3B.lean`) | Faithful (self-contained proof) |
| Theorem 1 (`lem:arb_edges`, `main.tex:706-709`) | `SingleEdit.lem_arb_edges`, `SingleEdit.lem_arb_edges_refined` (`GrammarSensitivity.lean`); Note #2 witness `literal_theorem1_counterexample` | Repaired (Note #2) |
| Sec. 3.1 Partition (`V_1`, `V_2`, `V_2a`, `V_2b`, `V_2c`) (`main.tex:724-791`) | `SingleEdit.V1`, `V2`, `V2a`, `V2b`, `V2c`, `inDegOneSet_orig_card_eq`, `card_V2_eq_sum`, `card_V1_V2a_V2b_le_sum_deleted_outDeg` (`InDegreeOne.lean`) | Faithful |
| Lemma 8 (`lem:x_inedge`, `main.tex:792-795`) | `lem_x_inedge` (`InDegreeOne.lean`) | Faithful |
| Lemma 9 (`lem:position_of_z`, `main.tex:865-872`) | `SingleEdit.lem_position_of_z`, `SingleEdit.zLast_spec` (`InDegreeOne.lean`); Note #3 witness `literal_lem_position_of_z_counterexample` | Repaired (Note #3) |
| Lemma 10 (`lem:\zl_injective`, `main.tex:910-913`) | `SingleEdit.lem_zl_injective` (`InDegreeOneCase2c.lean`) | Faithful |
| Lemma 11 (`lem:P_q`, `main.tex:934-937`) | `SingleEdit.lem_P_q_repaired` (`InDegreeOneCase2c.lean`); Note #4 witness `literal_lem_P_q_counterexample` | Repaired (Note #4) |
| Lemma 12 (`lem:injective_y`, `main.tex:963-966`) | `SingleEdit.lem_injective_y` (`InDegreeOneCase2c.lean`) | Faithful |
| Lemma 13 (`lem:size_VY`, `main.tex:993-996`) | `SingleEdit.lem_size_VY` (`InDegreeOneCase2c.lean`) | Faithful |
| Lemma 14 (`lem:size_N2`, `main.tex:1001-1004`) | `SingleEdit.lem_size_N2` (`InDegreeOneCase2c.lean`) | Faithful |
| Lemma 15 (`lem:arb_vone`, `main.tex:1035-1042`) | `SingleEdit.lem_arb_vone` (`InDegreeOneCase2c.lean`) | Faithful |
| Equation (2) (`eqn:arb`, `main.tex:1050-1057`) | `SingleEdit.eqn_arb` (`GrammarSensitivity.lean`) | Faithful |
| Lemma 16 (`lem:value_MT`, `main.tex:1063-1075`) | `SingleEdit.lem_value_MT` (`GrammarSensitivity.lean`) | Faithful |
| Main Theorem (`g(T') - g(T) ≤ 4 e(T) + 4`, `main.tex:1090-1092`) | `cdawgGrammar_sensitivity_le`, `cdawgGrammar_sensitivity_of_editDist_eq_one`, `main_theorem_nondegenerate_witness` (`GrammarSensitivity.lean`) | Faithful |

## Formalization Notes

During formalization of `arXiv:2503.02415`, four localized statements in the compiled source
(`main.tex`) required slight adjustments to hold verbatim in full
generality. In each case, a public counterexample theorem under standard Lean axioms witnesses
why the literal statement fails, and a sharp repaired version is proved and used to establish all
downstream lemmas and the main $4 e(T) + 4$ theorem unconditionally.

1. **Definition of $S_{x_L}$ in Section 2.1 (`main.tex` lines 536–540, `arXiv:2503.02415`).**
   For an insertion or substitution at index $p$ yielding $T'$, taking the literal right-crossing
   slice starting at $p$ (`T'[p..k')`) can include the edited character, producing a string outside
   $\mathrm{Substr}(T)$ for which $\mathrm{lexp}_T(S_{x_L})$ is not defined. The public theorem
   `Papers.arxiv_2503_02415.literal_S_xL_counterexample` (`EdgeSensitivity.lean`) witnesses this
   on $T = \mathtt{abab\$}$, $T' = \mathtt{acbab\$}$ (insertion of $\mathtt{c}$ at $p = 1$) with
   $x = \mathtt{b} \in N_1$, where $T'[p..k') = \mathtt{cb} \notin \mathrm{Substr}(T)$. Taking the
   strictly post-edit suffix `SingleEdit.rightPartStar` ($T'[q'..k') \in \mathrm{Substr}(T)$)
   repairs the construction and yields `SingleEdit.U_star`, `SingleEdit.U_star_injOn`,
   `SingleEdit.outDeg_le_outDeg_U_star_add_two`, `SingleEdit.lem_dt1`, and
   `SingleEdit.lem_no_double_shadow_repaired`.

2. **Omitted copy of $e(T)$ in Theorem 1 (`lem:arb_edges`, `main.tex` line 708, `arXiv:2503.02415`).**
   Summing Lemma 3 (`lem:dt1`), Lemma 6 (`lem:dt2`), and Lemma 7 (`lem:dt3`) yields two copies of
   $e(T)$ on the right-hand side ($e(T') \leq 2 e(T) + 5 |\mathrm{MR}(T)| - |N_{(+1)}| -
   2|N_{(\leq +0)}| + |N_2| + 3$), whereas `main.tex` line 708 prints $e(T)$ once (note that
   `main.tex` line 1054 already uses the intended $e(T') - e(T) \leq e(T) + 5|\mathrm{MR}(T)| -
   \cdots$). The public theorem `Papers.arxiv_2503_02415.literal_theorem1_counterexample`
   (`GrammarSensitivity.lean`) witnesses that the literal single-$e(T)$ inequality fails for the
   canonical insertion of $1$ at the start of $T = (\prod_{i=0}^{12} [0, 1, i+2]) \mathbin{\Vert}
   [15]$ ($|T| = 40$, $|\mathrm{MR}(T)| = 2$, $e(T) = 29$, $e(T') = 43$, $|N_2| = 0$, giving
   $42 < 43 \leq e(T') + |N_{(+1)}| + 2|N_{(\leq +0)}|$). The sharp repaired bound is proved in
   `Papers.arxiv_2503_02415.SingleEdit.lem_arb_edges` and `lem_arb_edges_refined`.

3. **Strict overlap inequality in Lemma 9 (`lem:position_of_z`, `main.tex` lines 865–872, `arXiv:2503.02415`).**
   For $x \in V_{2c}$ with unique parent $y$ and suffix link $q = \mathrm{slink}_T(x)$, the
   parent-prefix interval $[0, |y|)$ and suffix-link interval $[|x| - |q|, |x|)$ can meet at a
   boundary with empty overlap ($|x| - |q| = |y|$), so the literal strict inequality
   $i_q < j_y$ (equivalently $|x| - |q| < |y|$) does not always hold. The public theorem
   `Papers.arxiv_2503_02415.literal_lem_position_of_z_counterexample` (`InDegreeOneCase2c.lean`)
   witnesses this on $T = \mathtt{ababab\$}$, $T' = \mathtt{abababb\$}$ with $x = \mathtt{abab} \in
   V_{2c}$, $y = \mathtt{ab}$, and $q = \mathtt{ab}$, where $|x| - |q| = 2 = |y|$. The repaired
   characterization `Papers.arxiv_2503_02415.SingleEdit.lem_position_of_z` establishes the exact
   covering and boundary inequalities needed for `SingleEdit.zLast_spec` and all downstream results.

4. **Case $U^*(z_l) = y$ in Lemma 11 (`lem:P_q`, `main.tex` lines 934–937, `arXiv:2503.02415`).**
   For $x \in V_{2c(\mathrm{II})}$ with parent $y$ and $P_q = \mathrm{slink}_T(y)$, the string
   $P_q$ need not have a crossing occurrence in $T'$ and $U^*(z_l)$ need not be a suffix of $P_q$:
   when $z_l$'s left-new occurrence lies strictly right of the edit, $U^*(z_l) = \mathrm{lexp}_T(z_l)
   = y$, and $d_{T'}(U^*(z_l))$ can be strictly smaller than $d_{T'}(z_l)$. The public theorem
   `Papers.arxiv_2503_02415.literal_lem_P_q_counterexample` (`InDegreeOneCase2c.lean`) witnesses
   all three phenomena simultaneously on $T = \mathtt{bababababbabab\$}$ and
   $T' = \mathtt{bababababbaab\$}$ (deletion of $\mathtt{b}$ at $p = 11$), with
   $x = \mathtt{babab} \in V_{2c(\mathrm{II})}$, $y = \mathtt{bab}$, $P_q = \mathtt{b}$,
   $z_l = \mathtt{ab}$, and $U^*(z_l) = \mathtt{bab} = y$. The sharp repair
   `Papers.arxiv_2503_02415.SingleEdit.lem_P_q_repaired` proves
   $U^*(z_l) \text{ is a suffix of } P_q \lor U^*(z_l) = y$; both branches imply
   $\mathrm{oldRightExts}(z_l) \subseteq \mathrm{rightExts}_T(U^*(z_l))$, which suffices to prove
   Lemmas 12–15 (`lem_injective_y`, `lem_size_VY`, `lem_size_N2`, `lem_arb_vone`), Equation (2),
   and the main $4 e(T) + 4$ theorem unconditionally.
