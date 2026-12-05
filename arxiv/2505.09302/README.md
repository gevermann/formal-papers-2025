# Rough Sets Semantics for the Three-Valued Extension of First-Order Priest's da Costa Logic

Lean 4 formalization of José Luis Castiglioni and Rodolfo C. Ertola-Biraben, *"Rough sets semantics for the three-valued extension of first-order Priest's da Costa logic"* (`arXiv:2505.09302v1`).

## Formalization Notes

The notes below record mathematical statement discrepancies observed while formalizing the compiled LaTeX source `Rough_sets_semantics_for_a_three-valued_logic.tex` (`arXiv:2505.09302v1`, lines 1–1068).

### 1. Non-surjective assignments in the associated rough interpretation (Section 5, Definition 11, lines 910–929)

- **Source location**: `Rough_sets_semantics_for_a_three-valued_logic.tex` (`arXiv:2505.09302v1`), Section 5, Definition 11 (lines 910–929) and Proposition 4 (lines 934–975).
- **Description**: Given a two-node Kripke model $\mathbf{K} = (K, \leq, U, \rho, e)$ with $(K, \leq) = \{1 < \frac{1}{2}\}$, Definition 11 defines the associated rough interpretation $\mathcal{I}_{\mathbf{K}}$ on $U' = U \times \{0,1\}$ with $(u,\varepsilon)\,\theta\,(v,\varepsilon') \iff u = v$, $f(x) = (e(x), 0)$, and
  $$R^{\sigma} := \bigl\{((e(x_1), 0), \dots, (e(x_n), 0)) : (e(x_1), \dots, e(x_n)) \in R^\rho_{\frac{1}{2}}\bigr\} \cup \bigl\{((e(x_1), \varepsilon_1), \dots, (e(x_n), \varepsilon_n)) : (e(x_1), \dots, e(x_n)) \in R^\rho_1 \text{ and } \varepsilon_i \in \{0,1\}\bigr\}.$$
  Writing tuples inside $R^{\sigma}$ strictly in terms of $(e(x_1), \dots, e(x_n))$ restricts $R^{\sigma}$ to tuples whose first coordinates lie in the image $\mathrm{im}(e) \subseteq U$. When the assignment $e : \mathrm{Var} \to U$ is not surjective (for instance, when the set of variables is smaller than $U$, or when $e$ is a constant assignment), quantifier evaluation in Proposition 4 (lines 965–974) quantifies over all elements $a \in U$ and $(a, \varepsilon) \in U \times \{0,1\}$, including elements $a \notin \mathrm{im}(e)$. For such $a$, $(a, \varepsilon)$ cannot appear in $R^{\sigma}$ under the image-restricted definition even when $a \in R^\rho_{\frac{1}{2}}$, causing Proposition 4 to fail for existentially or universally quantified formulas.
- **Lean counterexample**: Formalized and verified in `Papers/arxiv_2505_09302/RoughBridge.lean` as `Papers.arxiv_2505_09302.errata_def6_counterexample` (using `literalAssociatedRoughInterpretation`), taking $U = \mathrm{Bool}$, a constant variable assignment $e(x) = \mathrm{false}$, and a unary predicate $R$ with $R^\rho_1 = \emptyset$ and $R^\rho_{\frac{1}{2}} = \{\mathrm{true}\}$, for which $\frac{1}{2} \Vdash \exists x\, R(x)$ holds in $\mathbf{K}$ while $v_{\mathcal{I}_{\mathbf{K}}^{\mathrm{lit}}}(\exists x\, R(x)) = 0$.
- **Formalized statement**: Quantifying over arbitrary domain elements $(u_1, \dots, u_n) \in U^n$ in place of image tuples $(e(x_1), \dots, e(x_n))$,
  $$R^{\sigma} := \bigl\{((u_1, 0), \dots, (u_n, 0)) : (u_1, \dots, u_n) \in R^\rho_{\frac{1}{2}}\bigr\} \cup \bigl\{((u_1, \varepsilon_1), \dots, (u_n, \varepsilon_n)) : (u_1, \dots, u_n) \in R^\rho_1 \text{ and } \varepsilon_i \in \{0,1\}\bigr\}$$
  (`roughPairLift` in `Papers/arxiv_2505_09302/RoughBridge.lean`, used by `TwoNodeKripkeStructure.toRoughStructure` and `TwoNodeKripkeModel.toRoughInterpretation`), makes Proposition 4 (`prop_KtoI`) and Theorem 2 (`thm_BT`) hold unconditionally for every Kripke model $\mathbf{K}$ without requiring surjectivity of $e$.

### 2. Constant-domain and `[MCTN]` shift/disjunction rules in `FinDerives` and `ModalFinDerives` (Sections 2, 3.2, 5)

- **Source location**: `Rough_sets_semantics_for_a_three-valued_logic.tex` (`arXiv:2505.09302v1`), Section 2 (lines 93–355), Section 3.2 (line 680), and Section 5 (Corollary 1, line 995, citing `[MCTN]`).
- **Description**: Section 2 of the `.tex` paper lists the propositional rules and standard Gentzen quantifier rules for $\mathbf{ID}_3$ and $\mathbf{I\Box}_3$, while Section 3.2 and Section 5 invoke `[MCTN]` (Castiglioni & Ertola-Biraben 2024) for the constant-domain schema $\forall x(\alpha \lor Qx) \vdash \alpha \lor \forall x Qx$ and for first-order Kripke completeness. To formalize completeness directly inside Lean without taking `[MCTN]` as an external axiom, `FinDerives` (`Deduction.lean`) and `ModalFinDerives` (`ModalDeduction.lean`) include `constDomain` together with three `[MCTN]` shift/disjunction constructors:
  - `doubleNegShift`: $\forall x\,\neg\neg\alpha \vdash \neg\neg\forall x\,\alpha$ (`FinDerives.doubleNegShift`, `ModalFinDerives.doubleNegShift`),
  - `dualNegOr` / `negBoxOr`: $D\alpha, D\beta \vdash D(\alpha \lor \beta)$ (`FinDerives.dualNegOr`) and $\neg\Box\alpha, \neg\Box\beta \vdash_\Box \neg\Box(\alpha \lor \beta)$ (`ModalFinDerives.negBoxOr`),
  - `dualNegShift` / `negBoxShift`: $\forall x\,D\alpha \vdash D(\exists x\,\alpha)$ (`FinDerives.dualNegShift`) and $\forall x\,\neg\Box\alpha \vdash_\Box \neg\Box(\exists x\,\alpha)$ (`ModalFinDerives.negBoxShift`).
  All three rules are sound in constant-domain two-node Kripke models (`Soundness.lean`), commute with the translations $()^t$ and $()^s$ (`ModalTranslation.lean`), and are used in the Henkin–Hasenjaeger canonical model construction (`HenkinModel.lean`, `Completeness.lean`).

## Source & Attribution

- **Title**: *Rough sets semantics for the three-valued extension of first-order Priest's da Costa logic*
- **Author(s)**: José Luis Castiglioni, Rodolfo C. Ertola-Biraben
- **Copyright**: Copyright © 2025 José Luis Castiglioni, Rodolfo C. Ertola-Biraben (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2505.09302 (`arXiv:2505.09302v1`); arXiv math.LO (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This formalization covers the compiled mathematical content of `Rough_sets_semantics_for_a_three-valued_logic.tex` (`arXiv:2505.09302v1`, Sections 1–5, lines 1–1068) under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`):

1. **First-order logic $\mathbf{ID}_3$ and modality calculus (Section 2 & Section 3.2)**:
   - Gentzen natural deduction (`FinDerives`, `Derives`) over conjunction, disjunction, intuitionistic negation $\neg$, dual intuitionistic negation $D$ (`dualNegIntro`, `dualNegElim`), Stone (`stone`), co-Stone (`coStone`), Regularity (`reg`), first-order quantifiers (`allIntro`, `allElim`, `exIntro`, `exElim`), and the constant-domain / prime-top rules (`constDomain`, `doubleNegShift`, `dualNegOr`, `dualNegShift`).
   - Equivalent rules `(S')`, `(cS')`, `(DE')` (`derives_rule_S'`, `derives_rule_cS'`, `derives_rule_DE'`), double dual negation (`lemma_DND`), even/odd positive and negative modality string reductions (`modality_chain_neg`, `modality_chain_dualNeg`), contraposition and congruence (`prop_SD_i`, `prop_SD_ii`, `prop_SD_iii`), and bijective variable transport (`FinDerives.mapVarsEquiv`).
2. **Modal translation equivalence (Section 3.1 & Section 3.2)**:
   - Translation between first-order $\mathbf{ID}_3$ and first-order modal logic (`Formula.toModal`, `ModalFormula.toFormula`), equivalence lemmas (`lemma_equi_i`, `lemma_equi_ii`), translation preservation (`lemma_HTRANS_i`, `lemma_HTRANS_ii`), and Theorem 1 (`thm_translation_equiv_i`, `thm_translation_equiv_ii`).
3. **Three-valued, Kripke, and Pawlak rough-set semantics (Sections 4–5)**:
   - Three-valued truth-degree algebra `ThreeVal` ($\{0 < \frac{1}{2} < 1\}$), constant-domain two-node Kripke structures `TwoNodeKripkeStructure` and models `TwoNodeKripkeModel` over `TwoNode` ($\{1 < \frac{1}{2}\}$), and Pawlak rough-set structures `RoughStructure` and interpretations `RoughInterpretation` built on `setoidLowerApprox` / `setoidUpperApprox` and the Cartesian power equivalence `powSetoid`.
   - Connective and quantifier valuation identities (`remark3_*`), semantic consequence `RoughConsequence`, and its two-level characterization (`roughConsequence_iff`).
4. **Bridge theorem, soundness, and strong completeness (Section 5)**:
   - Forward and backward model translations (`RoughInterpretation.toKripkeModel`, `TwoNodeKripkeModel.toRoughInterpretation`), Proposition 3 (`prop_ItoK`), Proposition 4 (`prop_KtoI`, using the repaired product-domain relational lift documented in `## Formalization Notes`), and Theorem 2 (`thm_BT`).
   - Strong soundness (`kripke_soundness`, `rough_soundness`) and strong completeness (`kripke_completeness`, `rough_completeness`, `cor_rough_soundness_and_completeness`: $\Gamma \vdash_{\mathbf{ID}_3} \alpha \iff \Gamma \vDash \alpha$) proved via a transfinite Henkin–Hasenjaeger canonical model construction over a regular successor cardinal.

## Module Structure

All declarations live inside `namespace Papers.arxiv_2505_09302` and are re-exported by `Papers/arxiv-2505.09302.lean`:

| Module | Paper Section | Main Contents |
|:--- |:--- |:--- |
| `Papers/arxiv-2505.09302/Syntax.lean` | Sections 2–3 | `Formula`, `Formula.subst`, `Formula.mapVars`, `ModalFormula`, `Formula.toModal`, `ModalFormula.toFormula` |
| `Papers/arxiv-2505.09302/Deduction.lean` | Sections 2, 3.2 | `FinDerives`, `Derives`, `(S')`/`(cS')`/`(DE')`, `lemma_DND`, `modality_chain_*`, `prop_SD_*`, `FinDerives.mapVarsEquiv` |
| `Papers/arxiv-2505.09302/ModalDeduction.lean` | Section 3.2 | `ModalFinDerives`, `ModalDerives`, modal negation/box lemmas (`lemma_BLB_*`, `prop_SB_*`) |
| `Papers/arxiv-2505.09302/ModalTranslation.lean` | Sections 3.1–3.2 | `lemma_equi_i`, `lemma_equi_ii`, `lemma_HTRANS_i`, `lemma_HTRANS_ii`, `thm_translation_equiv_i`, `thm_translation_equiv_ii` (Theorem 1) |
| `Papers/arxiv-2505.09302/Semantics.lean` | Sections 4–5 | `ThreeVal`, `TwoNode`, `TwoNodeKripkeModel`, `RoughStructure`, `RoughInterpretation`, `remark3_*`, `RoughConsequence` |
| `Papers/arxiv-2505.09302/RoughBridge.lean` | Section 5 | `prop_ItoK` (Prop. 3), `prop_KtoI` (Prop. 4), `thm_BT` (Theorem 2), `errata_def6_counterexample` |
| `Papers/arxiv-2505.09302/Soundness.lean` | Section 5 | `kripke_soundness`, `rough_soundness` |
| `Papers/arxiv-2505.09302/HenkinTransport.lean` | Section 5 | Bijective variable-renaming preservation for `FinDerives` and `Derives` |
| `Papers/arxiv-2505.09302/HenkinModel.lean` | Section 5 | Regular successor cardinal stage enumeration, excluded-middle schema `lemSet`, Henkin witness extension lemmas |
| `Papers/arxiv-2505.09302/Completeness.lean` | Section 5 | Transfinite Henkin–Hasenjaeger model, `kripke_completeness`, `rough_completeness`, `cor_rough_soundness_and_completeness` |
| `Papers/arxiv-2505.09302.lean` | Sections 1–5 | Root re-export module for all paper declarations |

Rough-set approximation operators (`setoidLowerApprox`, `setoidUpperApprox`) and `powSetoid` are defined in `Semantics.lean`, while `quotientLowerRel`, `quotientUpperRel`, `fstSetoid`, and `roughPairLift` are defined in `RoughBridge.lean`.
