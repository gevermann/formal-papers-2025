# A Graded Modal Type Theory for Pulse Schedules

Lean 4 formalization of Pulse Schedule Type Theory (PSTT), its metatheory, categorical semantics,
concrete pulse-signal model, syntactic model, initiality theorem, and soundness and completeness
theorem from *"A Graded Modal Type Theory for Pulse Schedules"* (`arXiv:2510.03130`). All results
are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`)
with zero `sorry`s and zero custom or megatheorem axioms.

## Source & Attribution

- **Title**: *A Graded Modal Type Theory for Pulse Schedules*
- **Author(s)**: Robin Adams, Jean-Philippe Bernardy, Lorenzo Perticone, Jeremy Pope
- **Copyright**: Copyright © 2025 Robin Adams, Jean-Philippe Bernardy, Lorenzo Perticone, Jeremy Pope (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2510.03130 (`arXiv:2510.03130`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Main Formalized Results

Every compiled definition, proposition, example, theorem, and corollary in
`main.tex` is formalized inside `namespace Papers.arxiv_2510_03130`:

| Source Item (`main.tex`) | Lean Declaration(s) | Module |
| :--- | :--- | :--- |
| Quantum chip, types, contexts, terms (§2, lines 55–85) | `QuantumChip`, `Ty`, `Ctx`, `CtxValid`, `shiftCtx`, `Term` (`Cslib.HasSubstitution`) | `Syntax.lean` |
| Rules of deduction (Figure 1, lines 92–146) | `Deriv`, `HasType` | `Typing.lean` |
| Judgemental equality: β, η, 31 commuting conversions (lines 148–244) | `DefEq` | `DefEq.lean` |
| **Proposition 1** (Free-variable linearity, lines 247–249) | `HasType.fvMultiset_eq_ctxVars` | `Typing.lean` |
| **Proposition 2** (Substitution, lines 255–272) | `HasType.subst`, `HasType.subst_mid` | `Typing.lean` |
| **Proposition 3** (Well-typedness of equality, lines 274–280) | `DefEq.hasType_both`, `DefEq.hasType_left`, `DefEq.hasType_right` | `DefEq.lean` |
| **Proposition 4** (Functionality, lines 282–299) | `DefEq.functionality`, `DefEq.functionality_mid` | `Metatheory.lean` |
| **Proposition 5** (Commuting substitution, lines 300–324) | `DefEq.subst_letUnit`, `DefEq.subst_letPair`, `DefEq.subst_letBox` (and `*_mid`) | `CommutingSubst{,Pair,Box}.lean` |
| **Definition 6** (Model & chip model, lines 328–354) | `Model`, `Model.IsStrict`, `ChipModel` | `Model.lean` |
| **Definition 7** (Strict & strong homomorphisms, lines 356–362) | `StrictModelHom`, `ModelHom`, `StrictModelHom.instCategoryChipModel` | `Model.lean` |
| Denotational interpretation & derivation coherence (lines 364–423) | `interpTy`, `interpCtx`, `interpDeriv`, `interpDeriv_coherence`, `interp` | `Model.lean`, `SemanticsBase.lean`, `SemanticsCoherence.lean`, `Semantics.lean` |
| **Proposition 8** (Context append isomorphism, lines 429–440) | `interpCtxAppendIso` | `Model.lean` |
| **Proposition 9** (Soundness of substitution, lines 442–449) | `interp_subst`, `interp_subst_mid` | `SubstSoundness.lean` |
| **Proposition 10** (Soundness of equality, lines 451–457) | `interp_eq_of_defEq` | `Soundness.lean` |
| **Example 11** (Strict pulse-signal model, lines 459–489) | `PulseSignalObj`, `PulseSignalHom`, `pulseSignalModel`, `pulseSignalModel_isStrict`, `pulseSignalChipModel`, `pulseSignalChipModelOfChannels` | `PulseSignalModel.lean` |
| Syntactic model **Syntax** (lines 491–538) | `SyntaxHom`, `syntaxHomEquivPairQuot`, `syntaxCat`, `syntaxMon`, `syntaxSym`, `syntaxAct`, `syntaxActMon`, `syntaxActBraided`, `syntaxActUnit`, `syntaxActMul`, `syntaxModel` | `Syntactic{Category,Monoidal,Action,ActionCoh,ActionIso,Model}.lean` |
| **Proposition 12** ("The syntax interprets itself", lines 540–557) | `syntax_interprets_itself`, `syntax_interprets_itself_ctx`, `defEq_of_interp_syntaxModel_eq` | `SelfInterp.lean` |
| **Theorem 13** (Initiality of **Syntax**, lines 559–567) | `interpFunctor`, `interpStrictHom`, `modelHomNatIso`, `modelHomNatIso_{unit,tensor,act,qubit,unique}`, `interpStrictHom_unique`, `syntax_isInitial` | `InterpHom.lean`, `Initiality.lean` |
| **Corollary 14** (Completeness, lines 569–576) | `completeness_tfae`, `defEq_iff_interp_all_models`, `defEq_iff_interp_syntaxModel`, `interp_all_models_of_interp_syntaxModel` | `Completeness.lean` |

### Non-Vacuity Witnesses

`Completeness.lean` instantiates the full pipeline on a concrete two-qubit chip
`exampleTwoQubitChip` (`Fin 2` qubits, 1-qubit `H` of duration `20`, 2-qubit `CNOT` of duration
`50`):

- `hasType_bellSchedule`: well-typedness of the Bell-state pulse schedule `CNOT(H(0), 1)` in
  context `0 :^(-70) q₀, 1 :^(-50) q₁`.
- `defEq_bellSchedule_eta` and `bellSchedule_interp_eq_examplePulseChipModel`: concrete
  judgemental equality and semantic agreement in `examplePulseChipModel` (constructed via
  `pulseSignalChipModelOfChannels`).
- `pulseSignalModel_nondegenerate`: witness that `pulseSignalModel (Fin 2)` has at least two
  distinct morphisms in `[(-20, 0)] ⟶ [(0, 0)]`.

## Module Overview

- **Syntax & Metatheory**: `Syntax.lean` (locally nameless terms with `Cslib.HasSubstitution`),
  `Typing.lean`, `DefEq.lean`, `Metatheory.lean`, `CommutingSubst.lean`,
  `CommutingSubstPair.lean`, `CommutingSubstBox.lean`.
- **Models & Denotational Semantics**: `Model.lean` (built on Mathlib's `CategoryTheory`
  symmetric monoidal categories and braided strong monoidal functors), `ContextIso.lean`,
  `ContextConcat.lean`, `SemanticsBase.lean`, `UnitGrade.lean`, `CtxUnitCompat.lean`,
  `SemanticsCoherence.lean`, `Semantics.lean`.
- **Soundness & Concrete Model**: `SubstSoundness.lean`, `SoundnessComm.lean`,
  `SoundnessHelpers.lean`, `Soundness.lean`, `PulseSignalModel.lean`.
- **Syntactic Model, Initiality & Completeness**: `SyntacticCategory.lean`,
  `SyntacticMonoidal.lean`, `SyntacticAction.lean`, `SyntacticActionCoh.lean`,
  `SyntacticActionIso.lean`, `SyntacticModel.lean`, `MorphEval.lean`, `WrapCtx.lean`,
  `SelfInterp.lean`, `InterpHom.lean`, `Initiality.lean`, `Completeness.lean`.

## Formalization Notes

During formalization of `arXiv:2510.03130`, four small discrepancies in the compiled source
(`main.tex`) required clarification or sharp repair; each is
accompanied by a compiling witness under standard Lean axioms:

1. **Proposition 5, first commuting-substitution rule (`main.tex:304`, `arXiv:2510.03130`)**: The
   second premise of the `let *` rule is written as $x :^d 1, \Delta \vdash t : A$, whereas the
   `let *` typing rule (`main.tex:109–111`) does not bind a variable in $t$. Under the literal
   premise, $x$ remains unbound in the conclusion $\mathrm{let}\ * = s\ \mathrm{in}\ u[y := t]$,
   making the conclusion untypable; `Papers.arxiv_2510_03130.not_hasType_literal_prop5_letUnit`
   (`Metatheory.lean`) proves this explicitly for $\Gamma = \Delta = \Theta = []$, $s = *$,
   $t = x$, $u = y$. Replacing the second premise by $\Delta \vdash t : A$ (matching Figure 1)
   yields the proved rule `Papers.arxiv_2510_03130.DefEq.subst_letUnit` (`CommutingSubst.lean`).
   Similarly, in the third rule (`main.tex:321–322`), the third premise uses variable $y$ while
   the conclusion writes $z$; `DefEq.subst_letBox` (`CommutingSubstBox.lean`) uses a consistent
   variable name throughout.

2. **Definition 6, monoidality of the action unitor and multiplicator (`main.tex:328–354`,
   `arXiv:2510.03130`)**: Definition 6 specifies strong monoidal endofunctors $d \odot -$ with
   natural isomorphisms $\lambda_A : A \cong 0 \odot A$ and
   $\mu_{c,d,A} : c \odot (d \odot A) \cong (c + d) \odot A$, without stating that $\lambda$ and
   $\mu_{c,d}$ are monoidal natural isomorphisms (and that $d \odot -$ is braided). Without
   monoidality of $\lambda$, Proposition 10 (soundness of $\eta_1$) fails:
   `Papers.arxiv_2510_03130.soundness_fails_without_monoidal_actUnit` (`SoundnessHelpers.lean`)
   constructs a concrete one-object $\mathbb{Z}/2$-groupoid model `z2WeakModel : WeakModel`
   satisfying every condition explicitly written in `main.tex:328–346` in which
   `x :^0 1 ⊢ let * = x in * = x : 1` evaluates to two distinct morphisms (`false ≠ true`).
   Adding the standard symmetric monoidal action axioms (`(act d).Braided`,
   `NatTrans.IsMonoidal actUnit.hom`, and `NatTrans.IsMonoidal (actMul c d).hom`) in `Model`
   (`Model.lean`) makes Propositions 9–10, Example 11, Proposition 12, Theorem 13, and Corollary 14
   hold in full generality.

3. **Example 11, distinct-qubit objects and index-preserving morphisms (`main.tex:466, 468, 475`,
   `arXiv:2510.03130`)**: The preprint defines objects of the pulse-signal model as sequences of
   `(d_i, q_i)` with distinct qubits (`main.tex:466`), tensor product by sequence concatenation
   (`main.tex:475`), and morphisms as index-preserving (`q_i = q_i'`, `main.tex:468`). Restricting
   objects to distinct qubits breaks totality of `xs ++ xs` on any single-qubit object
   (`Papers.arxiv_2510_03130.nodup_append_self_false` in `PulseSignalModel.lean`), and
   restricting morphisms to index-preserving maps precludes a symmetric braiding between distinct
   qubits (`Papers.arxiv_2510_03130.no_braiding_without_permutation` in `PulseSignalModel.lean`).
   Allowing arbitrary finite lists `PulseSignalObj Q := List (ℤ × Q)` as objects and explicit
   wire permutations `Equiv.Perm` in `PulseSignalHom` yields a strict symmetric monoidal
   `ChipModel` (`pulseSignalModel`, `pulseSignalModel_isStrict`, `pulseSignalChipModelOfChannels`).

4. **Syntactic model unit comparison $I \to d \odot I$ (`main.tex:516`, `arXiv:2510.03130`)**:
   The unit comparison morphism of $d \odot -$ in $\mathbf{Syntax}$ is written as
   $x :^0 1 \vdash \mathrm{box}\ d\ x : \boxed{d} 1$. Whenever $d \neq 0$, this judgement is not
   derivable because the `box` rule shifts the context grade of $x$ from $0$ to $d$;
   `Papers.arxiv_2510_03130.not_hasType_box_var_zero` (`Metatheory.lean`) proves this formally.
   The well-typed morphism is $x :^0 1 \vdash \mathrm{let}\ * = x\ \mathrm{in}\ \mathrm{box}\ d\ * : \boxed{d} 1$,
   proved in `Papers.arxiv_2510_03130.hasType_unit_to_box_unit` (`Metatheory.lean`) and used in
   `SyntacticAction.lean` (`syntaxActEpsHomTerm`) to establish the full syntactic model.

In addition, two minor formalization generalizations are included relative to the printed text:
`QuantumChip` allows an arbitrary qubit carrier type `Q : Type u` (generalizing finite sets of
qubits), and the `let box` commuting conversions (`main.tex:239–243`) allow independent grades
$d, d' \in \mathbb{Z}$ on the inner and outer boxes. We also prove derivation coherence of the
denotational interpretation (`main.tex:379–423`) via `interpDeriv_coherence`
(`SemanticsCoherence.lean`).
