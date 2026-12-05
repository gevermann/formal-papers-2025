# Formalization of *JustAct: A Framework for Auditable Multi-Agent Systems Regulated by Inter-Organisational Policies*

## Formalization Notes

### Pinning the Agent Parameter in the `(enact)` Update Rule (Section 5.5, Definition 5.16)

- **Source location**: Section 5.5, Definition 5.16 (`update` transition relation) of `arXiv:2502.00138v5`, together with the accompanying prose describing agent views and action sourcing.
- **Formalization choice**: In `arXiv:2502.00138v5`, Definition 5.16 writes the `(enact)` premise as $\mathit{payload}(a) \subseteq v(\alpha)$, where the agent symbol $\alpha$ is not explicitly bound in the rule. In accordance with the surrounding Section 5.5 prose—which specifies that actors must source their actions from messages present in their own local views, originating from their authors via `(state)` and transmitted via `(gossip)`—`UpdateStep.enact` (`Papers/arxiv_2502_00138/Defs.lean`) instantiates $\alpha$ to `a.actor`, requiring `∀ m ∈ a.payload, m ∈ v a.actor`.
- **Verified sourcing invariants**: Under `UpdateStep.enact`, `Papers.arxiv_2502_00138.enact_pre_sourced_of_accurate` (`Papers/arxiv_2502_00138/Runtime.lean`) proves that every action eligible to be enacted from an accurate state is already `Sourced` prior to enactment, and `Papers.arxiv_2502_00138.reachable_stated_iff_mem_statedSet` proves that along every `UpdateChain` from `initialSystem`, every stated message originates explicitly from an author's `UpdateStep.state` transition.
- **Comparison with the reversed subset direction**: For completeness and comparison with earlier preprint drafts that printed the reversed inclusion $v(\alpha) \subseteq \mathit{payload}(a)$, `Papers/arxiv_2502_00138/Defs.lean` and `Papers/arxiv_2502_00138/Runtime.lean` also retain `LiteralUpdateStep` and `LiteralUpdateChain`. While view accuracy (`literal_reachable_implies_accurate`) and monotonic configuration growth (`literal_updates_grow`) still hold under the reversed direction, `Papers.arxiv_2502_00138.exists_literalUpdateStep_unstated_foreign_message` demonstrates that reversing the inclusion would allow an actor starting from `initialSystem` to enact an unsourced action carrying an unstated foreign-authored message.

### Computable Evaluator for the Parameterized `eval` Function (Section 4.5)

- **Source location**: Section 4.5, Parameter 4.10 (`eval : policy → list(fact)`) of `arXiv:2502.00138v5`.
- **Formalization choice**: Because Section 4.5 leaves `eval` as an abstract parameter in the Rocq specification (implemented in Rust via Van Gelder's alternating fixpoint), all abstract and runtime theorems in `Defs.lean`, `Framework.lean`, and `Runtime.lean` are parameterized over an arbitrary `eval : Policy → List Fact`. To formally verify the illustrative Slick policies and the Section 6 Brane case study end-to-end inside Lean, `SlickSemantics.lean` supplies a computable bounded Van Gelder alternating-fixpoint evaluator `wfsEval` for range-restricted policies.

## Source & Attribution

- **Title**: *JustAct: A Framework for Auditable Multi-Agent Systems Regulated by Inter-Organisational Policies*
- **Author(s)**: Christopher A. Esterhuyse, Tim Müller, L. Thomas van Binsbergen
- **Copyright**: Copyright © 2026 Christopher A. Esterhuyse, Tim Müller, L. Thomas van Binsbergen (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2502.00138v5 (`arXiv:2502.00138v5`); DOI: https://doi.org/10.46298/lmcs-22(3:9)2026; Logical Methods in Computer Science, Volume 22, Issue 3 (September 22, 2026) lmcs:15187
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source article. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers every formalizable definition, lemma, theorem, and policy/runtime example in Sections 3–6 of `arXiv:2502.00138v5`, proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

- **Abstract JustAct framework (Section 3)**: universe-polymorphic `Ontology`, configuration growth preorder (Lemmas 3.5–3.6), enacted-effect persistence (`Ontology.enactedEffect_pres_while_growing`, Theorem 3.9), sourcing monotonicity (`Ontology.grows_pres_sourced`, Theorem 3.15), `WeakBased` implication (`Ontology.weakBased_of_based`, Theorem 3.18), non-preservation of `Based`/`WeakBased`/`Permitted` under growth (`not_forall_growing_based_imp_based`, Theorem 3.19), prospection (`Ontology.prospection`, Theorem 3.20), emergency agreement clearance (`Ontology.prohibited_of_agreed_eq_empty`), constructive `Decision` combinators (`Ontology.decidePermittedVia`, `Ontology.decideSourcedOfDecideStated`, `Ontology.decideBasedOfAuthorAgreed`, Lemmas 3.24–3.25), and justification properties (`Ontology.justifies_of_growing_of_based`).
- **Slick policy language & alternating-fixpoint semantics (Section 4)**: rose-tree syntax (`RoseTree`, `Fact`, `Atom`), rule schemas and constructive safety decidability (`decSafe`, `SafeRule`, Theorem 4.5), unconditional fact-rule safety (`factRule_safe`, Lemma 4.8), policy validity decidability (`decValid`, Lemma 4.13), authorship reflection safety (`reflectAuthor_safe`, Lemma 4.15), declarative rule application (`Cond.Holds`, `Rule.Applicable`), computable bounded Van Gelder alternating-fixpoint evaluator (`wfsEval`), and exact verifications of all five illustrative policies (`egPolicy1`–`egPolicy5`), non-stratified cyclic negation (`cyclicNegPolicy`), and bounded overflow under recursive rules (`wfsEval_infiniteChainPolicy`).
- **Generic data-exchange runtime (Section 5)**: read/write effects (`Affects`), reflective message extraction (`extract`), actor-reflective actions (`Action`, Lemma 5.6), dynamic configurations (`Config`), `runtimeOntology`, constructive agreement decidability and enacted-action sourcing (`decAgreed`, `enacted_stated`, `enacted_sourced`, Theorem 5.8, Lemma 5.9, Theorem 5.10), computable `runtimeEnumEffectsOf` and `runtimeDecPermitted` operators, monotonic growth of reconfigurations and update chains (`reconfigs_grow`, `updates_grow`, Lemma 5.13, Theorem 5.21), view accuracy (`reachable_implies_accurate`, Theorem 5.20), and actor-view sourcing analysis for the `(enact)` update rule (see `## Formalization Notes`).
- **Brane medical data case study (Section 6)**: formalizations of the framework illustrative examples (`egAmyMessage`, `egBobAction`), the 12-rule initial agreement `consortium 1`, Scenarios 1, 2, and 5 (`stAntoniusCountAct`, `danPoisonedCountAct`, `amyPrematureEndAct`, `amyEndAct`, `bobStep4Act`, `consortium 2`, `bobReportAct`, `bobReportNoInsensitiveAct`, `stAntoniusCountConsortium2Act`), emergency break-the-glass pause/resume, and an end-to-end reachable `UpdateChain` trace (`brane_end_to_end_trace_nonvacuous`). Informal software-engineering descriptions of the Rust TUI and external agent scripting DSL in Sections 4.7, 5.1, and 5.6, as well as the Scenario 4 prose listings (`st-antonius 5`, `surf 3`, `st-antonius 6`), are outside the formal theorem inventory; every formal statement in Sections 3–5 and the core Brane workflow scenarios in Section 6 are formally verified.

## Module Structure

| Module | Paper Section(s) | Main Contents |
|:--- |:--- |:--- |
| `Papers.arxiv_2502_00138.Defs` | Sections 3–5 | `Ontology`, predicates, `RoseTree`, `Rule`, `decSafe`, `decValid`, `reflectAuthor_safe`, `runtimeOntology`, `UpdateStep`, `LiteralUpdateStep` |
| `Papers.arxiv_2502_00138.Framework` | Section 3 | `Ontology.growing_refl`, `Ontology.enactedEffect_pres_while_growing`, `Ontology.grows_pres_sourced`, `not_forall_growing_based_imp_based`, `Ontology.prospection`, decision combinators |
| `Papers.arxiv_2502_00138.SlickSemantics` | Sections 3.1, 4.4–4.6 | `Atom.subst`, `Cond.Holds`, `Rule.Applicable`, `wfsEval`, `egPolicy1`–`egPolicy5`, `cyclicNegPolicy`, `wfsEval_infiniteChainPolicy` |
| `Papers.arxiv_2502_00138.Runtime` | Section 5 | `runtimeEnumEffectsOf`, `runtimeDecPermitted`, `reconfigs_grow`, `reachable_implies_accurate`, `updates_grow`, `exists_literalUpdateStep_unstated_foreign_message`, `enact_pre_sourced_of_accurate` |
| `Papers.arxiv_2502_00138.CaseStudy` | Sections 3 & 6 | `egBobAction`, `consortium1Policy`, Scenarios 1, 2, 5, emergency pause/resume, `brane_end_to_end_trace_nonvacuous` |
| `Papers.arxiv_2502_00138` | All | Public umbrella export |
