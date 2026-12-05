# A Note on Automatic Baire Property (`arXiv:2505.18626`)

Lean 4 (`v4.36.0`) formalization of Ludwig Staiger, *A note on Automatic Baire property*
(`arXiv:2505.18626`), proved unconditionally under standard Lean axioms.

## Source & Attribution

- **Title**: *A note on Automatic Baire property*
- **Author(s)**: Ludwig Staiger
- **Copyright**: Copyright © 2025 Ludwig Staiger (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2505.18626 (`arXiv:2505.18626`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

The paper studies the *Automatic Baire property* for $\omega$-languages in Cantor space $X^\omega$
over a finite alphabet $X$ with $|X| \ge 2$: an $\omega$-language $F \subseteq X^\omega$ belongs to
$\mathcal{A}$ if there exist a regular open $\omega$-language $E$ and a regular meagre
$\omega$-language $F'$ such that $F \mathbin{\Delta} E \subseteq F'$.

The formalization proves all definitions, properties, lemmas, theorems, corollaries, equations, and
counterexamples in `main.tex` (508 compiled lines), including
self-contained proofs of the three classical results cited and used in the paper—Staiger's
measure-category equivalence for regular $\omega$-languages (Theorem 3), Finkel's Automatic Baire
property for regular $\omega$-languages (Theorem 5), and Takeuti's rationality theorem for the
equidistribution measure of regular $\omega$-languages (Theorem 12)—as well as the deterministic
one-counter automata and irrationality proofs for Examples 1 and 2.

## Upstream Dependencies Reused

- **`Mathlib`**: Baire category (`IsMeagre`, `IsNowhereDense`, `BaireSpace`,
  `BaireMeasurableSet`, `MeasurableSet.baireMeasurableSet`), Borel probability product measures
  (`Measure.infinitePi`, `Measure.support`, `Measure.IsOpenPosMeasure`), finite-dimensional matrix
  invertibility (`Matrix.mulVec_injective_iff_isUnit`, `Matrix.isUnit_iff_isUnit_det`), and
  irrationality (`Irrational`, `Nat.Prime.irrational_sqrt`).
- **`Cslib`**: Cantor space and $\omega$-sequences (`Cslib.ωSequence`,
  `Cslib.Foundations.Data.OmegaSequence.Topology`, `Cslib.Foundations.Data.OmegaSequence.Flatten`),
  regular languages and regular $\omega$-languages (`Cslib.Language.IsRegular`,
  `Cslib.ωLanguage`, `Cslib.ωLanguage.IsRegular`, `Cslib.Automata.DA.FinAcc`,
  `Cslib.Automata.NA.Buchi`, `Cslib.Automata.NA.Buchi.BuchiCongruence`,
  `Cslib.Automata.NA.Buchi.buchiFamily_saturation`), and infinite Ramsey's theorem
  (`Cslib.infinite_graph_ramsey`).
- **`CslibFrontier`**: Deterministic pushdown automata (`Cslib.Automata.DPDA`,
  `Cslib.Automata.DPDA.Step`, `Cslib.Automata.DPDA.step_deterministic`) instantiating the
  unary-stack deterministic one-counter empty-storage automaton for $V_3$.

## Module Structure

- `Papers/arxiv_2505_18626.lean`: Root export module.
- `Papers/arxiv_2505_18626/Basic.lean`: Section 1 (`Preliminaries`): word cylinders, prefixes,
  infixes, ultimately periodic and disjunctive $\omega$-words, Cantor space properties,
  Property 1 (`pty.open`), and Theorem 1 (`th.regBool`).
- `Papers/arxiv_2505_18626/MeasureCategory.lean`: Section 2 (`Measure and Category`): balanced
  measures (Definition 1, `def.bala`), equidistribution measure $\mu_=$, unified geometric-decay
  nullity lemma, Büchi-congruence finite-group dichotomy, Theorem 3 (`th.MCreg`), and Equation (1)
  (`eq.R0`).
- `Papers/arxiv_2505_18626/AutomaticBaire.lean`: Section 3 (`Baire property and Automatic Baire
  property`): Definitions 2–3 (`def.Baire`, `def.ABaire`), Theorems 4–5 (`th.finkel`), Lemmas 6,
  7, 10 (`l.Boole`, `l.ABaire`, `l.Ult`), and Corollaries 8, 9, 11 (`c.ABaire`, `c.finite`,
  `c.Ult`).
- `Papers/arxiv_2505_18626/Takeuti.lean`: Section 4, Theorem 12 (`th.takeuti`): rationality of
  $\mu_=(F)$ for regular $\omega$-languages via finite-state Markov linear systems over $\mathbb{Q}$.
- `Papers/arxiv_2505_18626/Lukasiewicz.lean`: Section 4, the alphabets $\{a, b\}$ and
  $\{a, b, c\}$, the Łukasiewicz language $V_3 = a \cup b \cdot V_3^3$, its unary-stack
  `Cslib.Automata.DPDA` (`docaV3DPDA`), and real-time deterministic one-counter Büchi
  $\omega$-automata (`docaV3Omega`, `docaF2`, `docaF1`).
- `Papers/arxiv_2505_18626/Counterexamples.lean`: Section 4, Equation (3) (`eq.V3`), irrationality
  of $t_2$ and $t_3$, Examples 1 and 2 (`ex.open`, `ex.closed`), public counterexamples for the
  two repaired source typos (`main.tex:360`, `:410`), and a joint non-vacuity witness on
  $\{a, b\}^\omega$.

## Result Correspondence

| Paper item (`main.tex`) | Lean declaration (`Papers.arxiv_2505_18626.*`) |
| :--- | :--- |
| Section 1, Theorem 1 (`th.regBool`, L118–122) | `regularOmegaLanguageBooleanAlgebra`, `exists_isUltimatelyPeriodic_of_isRegular_nonempty` |
| Section 1, Property 1 (`pty.open`, L157–161) | `eq_empty_of_isMeagre_symmDiff_isOpen` |
| Section 2, Definition 1 (`def.bala`, L180–186) | `IsBalancedMeasure` |
| Section 2, Theorem 3 (`th.MCreg`, L194–205) | `measure_category_regular_tfae` |
| Section 2, Equation (1) (`eq.R0`, L209–213) | `regMeagreUnion_eq_iUnion_compl_infix` |
| Section 3, Definition 2 (`def.Baire`, L221–225) | `HasBaireProperty`, `hasBaireProperty_iff_baireMeasurableSet` |
| Section 3, Theorem 4 (L226–228) | `hasBaireProperty_of_measurableSet` |
| Section 3, Definition 3 (`def.ABaire`, L231–239) | `HasAutomaticBaireProperty`, `automaticBaireClass` |
| Section 3, Theorem 5 (`th.finkel`, L241–243) | `isRegular_hasAutomaticBaireProperty` |
| Section 3, Lemma 6 (`l.Boole`, L248–250) | `automaticBaireBooleanAlgebra` |
| Section 3, Lemma 7 & Remark (`l.ABaire`, L260–284) | `measure_eq_zero_iff_isMeagre_of_symmDiff_subset`, `HasAutomaticBaireProperty.measure_eq_zero_iff_isMeagre` |
| Section 3, Corollary 8 (`c.ABaire`, L286–290) | `hasAutomaticBaireProperty_iff_exists_subset_isRegular_isMeagre` |
| Section 3, Corollary 9 (`c.finite`, L292–295; abstract L43–44) | `hasAutomaticBaireProperty_iff_no_isDisjunctive_of_finite`, `exists_finite_not_hasAutomaticBaireProperty` |
| Section 3, Lemma 10 (`l.Ult`, L310–313) | `not_hasAutomaticBaireProperty_of_ult_subset_regMeagreUnion` |
| Section 3, Corollary 11 (`c.Ult`, L325–327) | `not_closed_under_countable_iUnion_automaticBaireClass` |
| Section 4, Theorem 12 (`th.takeuti`, L355–357) | `exists_rat_equidistMeasure_of_isRegular` |
| Section 4, $V_3$ & one-counter automata (L359–366) | `lukasiewicz3`, `lukasiewicz3_prefixFree`, `docaV3DPDA_emptyStack_iff`, `docaV3Omega_language`, `docaF2_language`, `docaF1_language` |
| Section 4, Equation (3) (`eq.V3`, L367–378) | `lukasiewicz3Weight_isMinPosRoot`, `lukasiewicz3Weight_two_eq_t2`, `languageWeight_lukasiewicz3`, `languageWeight_lukasiewicz3_tri`, `irrational_t2`, `irrational_t3` |
| Section 4, Example 1 (`ex.open`, L383–402) | `isOpen_exampleOpenF1`, `equidistMeasure_exampleOpenF1`, `irrational_equidistMeasure_exampleOpenF1`, `not_hasAutomaticBaireProperty_exampleOpenF1` |
| Section 4, Example 2 (`ex.closed`, L405–416) | `isClosed_exampleClosedF2`, `equidistMeasure_exampleClosedF2`, `isNowhereDense_exampleClosedF2`, `not_hasAutomaticBaireProperty_exampleClosedF2` |

## Formalization Notes

Two typographical slips in Section 4 of `arXiv:2505.18626` were repaired to preserve the intended
mathematical constructions and conclusions, with public counterexamples for the literal printed
expressions included under standard Lean axioms:

1. **Missing exponent in the defining equation of $V_3$ (`main.tex:360`, `arXiv:2505.18626`)**:
   Line 360 prints $V_3 = a \cup b \cdot V_3$ rather than the cubic Łukasiewicz equation
   $V_3 = a \cup b \cdot V_3^3$ indicated by the subscript $3$, the reference to Staiger (2005,
   Theorem 3.1), and Equation (3) ($t = |X|^{-1}(1 + t^3)$, `main.tex:373`). The literal linear
   equation has the unique regular solution $b^* \cdot a$
   (`Papers.arxiv_2505_18626.literalLinearEq_unique_solution`), for which the resulting
   $\omega$-languages are regular (hence satisfy the Automatic Baire property) and satisfy
   $\mu_=(b^* a \cdot \{a, b\}^\omega) = 1 \ne t_2$
   (`Papers.arxiv_2505_18626.literalLinearEq_counterexample`). The formalization defines
   `Papers.arxiv_2505_18626.lukasiewicz3` via the intended cubic equation
   $V_3 = a \cup b \cdot V_3^3$ (`Papers.arxiv_2505_18626.lukasiewicz3_eq_fixedPoint`,
   `Papers.arxiv_2505_18626.lukasiewicz3_unique_fixedPoint`), from which Equation (3) and
   Examples 1–2 follow.
2. **Nowhere-density extension word in Example 2 (`main.tex:410`, `arXiv:2505.18626`)**:
   Line 410 prints $w \cdot b^{2|w|} \in V_3 \cdot \{a, b\}^*$ in the argument showing that $F_2$
   is nowhere dense. Because every word in $V_3$ contains the letter $a$, appending only $b$'s
   fails for $w = b$ (and also for the empty word $w = \varepsilon$, giving $\varepsilon \notin V_3
   \cdot \{a, b\}^*$), as verified in
   `Papers.arxiv_2505_18626.literalNowhereDenseWord_counterexample`. Replacing the suffix with
   $a^{2|w| + 1}$ yields $w \cdot a^{2|w| + 1} \in V_3 \cdot \{a, b\}^*$ for all $w \in \{a, b\}^*$
   (`Papers.arxiv_2505_18626.append_replicate_a_mem_lukasiewicz3_mul_top`), establishing
   nowhere-density (`Papers.arxiv_2505_18626.isNowhereDense_exampleClosedF2`) and Example 2
   (`Papers.arxiv_2505_18626.not_hasAutomaticBaireProperty_exampleClosedF2`).
