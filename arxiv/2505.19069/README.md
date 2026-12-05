# Failure Divergence Refinement for Event-B (`arXiv:2505.19069`)

## Source & Attribution

- **Title**: *Failure divergence refinement for Event-B*
- **Author(s)**: Sebastian Stock, Michael Leuschel, Atif Mashkoor
- **Copyright**: Copyright © 2025 Sebastian Stock, Michael Leuschel, Atif Mashkoor (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2505.19069 (`arXiv:2505.19069`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This package formalizes the Event-B failure divergence refinement framework, trace-equivalence
theorems, coupled state-space checking characterization, and concrete machine examples from
Stock, Leuschel, and Mashkoor (*Failure divergence refinement for Event-B*, `arXiv:2505.19069`,
Sections 2–4 and Appendix A) in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

An Event-B machine state space `(S, E, δ, I)` is represented directly on top of `Cslib.LTS S E`
equipped with an initial state set `init : Set S`, reusing `Cslib.LTS.MTr`, `Cslib.LTS.traces`,
`Cslib.LTS.outgoingLabels`, `Cslib.LTS.Deterministic`, `Cslib.ωSequence`, and
`Cslib.LTS.OmegaExecution`. All mathematical definitions (Definitions 1–13), Propositions 1 and 2,
the coupled state-space exploration criterion behind Algorithm 1, and the paper's vending-machine,
CSP internal-choice, and nondeterminism examples are formalized without `sorry`. The empirical
ProB runtime evaluation and third-party industrial case studies (Section 5, Tables 1–2) are
outside the scope of this formalization.

## Module Structure

- `Papers/arxiv_2505_19069.lean`: Root export module for `Papers.arxiv_2505_19069`.
- `Papers/arxiv_2505_19069/Defs.lean`: Event-B machines (`Machine`), event refinement mappings
  (`EventMapping`), concealment/renaming on finite and infinite traces, enabled/refused events,
  stable states, failure traces, abstract refusals (`absRefusal`), divergence, trace/failure/
  divergence refinement (`TraceRefines`, `FailureRefines`, `TraceDivergenceRefines`,
  `FailureDivergenceRefines`), and event determinism (`EventDeterministic`).
- `Papers/arxiv_2505_19069/Refinement.lean`: Proofs of Proposition 1
  (`convergence_induces_stable_states`), trace refinement from failure divergence refinement
  (`FailureDivergenceRefines.traceRefines`), finite-state König's lemma for infinite traces
  (`mem_infTraces_of_forall_take_mem_traces`), Proposition 2
  (`failureDivergenceRefines_preserves_traces` and
  `failureDivergenceRefines_implies_trace_equivalence`), and soundness/completeness of the coupled
  state-space exploration criterion (`coupledFDCheck_sound`, `coupledFDCheck_complete`,
  `coupledFDCheck_iff_failureDivergenceRefines`).
- `Papers/arxiv_2505_19069/Examples.lean`: Concrete vending machine refinement (`vendingAbstract`,
  `vendingConcrete`, `vendingMapping`, `vending_trace_equivalence`, `vending_nonvacuity_witness`),
  the `lst:vending2` literal-guard counterexample (`vendingConcreteLiteral_not_failureRefines`),
  the nondeterminism vs. event-determinism example (`nondetAbstract`, `nondetConcrete`,
  `detAbstract`, `nondet_trace_not_preserved`), the CSP internal-choice example
  (`cspInternalChoice_example`), and sharpness witnesses for `divergence = ∅`, `Finite S_C`,
  `C.init.Nonempty`, and `Finite S_A`.

## Statement Correspondence

| Source item (`main.tex`) | Lean declaration (`Papers.arxiv_2505_19069.*`) | Notes |
| :--- | :--- | :--- |
| Def. 1 `def:machine` (L258–266) | `Machine` | Extends `Cslib.LTS S E` with `init : Set S` |
| Def. 2 `def:ref` (L293–305) | `EventMapping`, `EventMapping.newEvents`, `EventMapping.psi`, `EventMapping.psi_surjective` | Encodes `𝒩_C` and surjective `ψ_{C,A} : E_C \ 𝒩_C ↠ E_A` |
| Def. 3 `eq:trace` (L322–334) | `Machine.traces` | Uses `Cslib.LTS.traces` / `Cslib.LTS.MTr` |
| Def. 4 `def:renaming` (L358–370) | `EventMapping.concealRename`, `EventMapping.concealRenameSet` | Exact recursive clauses verified in `concealRename_{nil,cons_new,cons_visible}` |
| Def. 5 `def:trace_ref` (L373–376) | `TraceRefines` | `τ_{C,A}(traces(C)) ⊆ traces(A)` |
| Def. 6 `eq:definition_enabled` (L401–406) | `Machine.enabled`, `Machine.refusal` | Directly uses `Cslib.LTS.outgoingLabels` |
| Def. 7 `eq:definition_stable` (L412–420) | `Machine.stable` | No outgoing transition in `𝒩_C`; `stable ∅ = univ` |
| Def. 8 `eq:definition_failure` (L423–425) | `Machine.failures` | Pairs `(σ, refusal(s))` over runs ending in `s ∈ stable` |
| Def. 9 `def:absRefusals` (L439–443) | `EventMapping.absRefusal` | Invariant under removing `𝒩_C` (`absRefusal_diff_newEvents`) |
| Def. 10 `def:failure_trace_ref` (L446–448) | `FailureRefines` | Maps every `(σ, X) ∈ failure(C)` to `(τ(σ), AbsRefusal(X)) ∈ failure(A)` |
| Def. 11 `eq:definition_convergent` (L466–476) | `Machine.divergence`, `TraceDivergenceRefines`, `FailureDivergenceRefines` | Nonempty `𝒩_C`-cycles (see Formalization Notes) |
| Prop. 1 `def:prop:convergence_induces_stable_states` (L479–490) | `convergence_induces_stable_states`, `exists_stable_of_divergence_empty` | Proved assuming only `Finite S_C` (generalizes `Finite S_A`) |
| Def. 12 `def:evdet` (L628–631) | `Machine.EventDeterministic`, `Machine.eventDeterministic_of_deterministic` | Unique refusal per abstract trace; implied by `Cslib.LTS.Deterministic` |
| Def. 13 `def:infi_traces` (L641–647) | `Machine.infTraces` | Built on `Cslib.ωSequence` and `Cslib.LTS.OmegaExecution` |
| Prop. 2 `def:prop:mainProp` (L651–657) | `failureDivergenceRefines_preserves_traces`, `failureDivergenceRefines_implies_trace_equivalence` | Proves both inclusions and full finite/infinite trace equivalence |
| Alg. 1 `alg:algB` (L697–754) | `CoupledStep`, `CoupledReachable`, `CoupledFDCheck`, `coupledFDCheck_sound`, `coupledFDCheck_complete`, `coupledFDCheck_iff_failureDivergenceRefines`, `coupledReachable_finite` | Soundness, completeness (deterministic `A`), and finite-state termination |
| Examples (`lst:vending`, `lst:vending2`, L162–251, 336–463) | `vendingAbstract`, `vendingConcrete`, `vendingMapping`, `vending_trace_equivalence`, `vending_nonvacuity_witness`, `vendingConcreteLiteral_not_failureRefines` | Exact 10 and 29 states matching Table 1 |
| Examples (`lst:nondet`, `lst:concrete`, `lst:evdet`, L503–623) | `nondetAbstract`, `nondetConcrete`, `detAbstract`, `nondet_failureDivergenceRefines`, `nondetAbstract_not_eventDeterministic`, `nondet_trace_not_preserved`, `detAbstract_eventDeterministic`, `cspInternalChoice_example` | Nondeterminism and CSP internal-choice counterexamples |

## Formalization Notes

- **Vending machine listing `lst:vending2` (`main.tex:214`, `arXiv:2505.19069`)**: In the printed
  Event-B listing `lst:vending2` (`main.tex:211-217`), the event `insert_coin` includes the
  guard `selectedDrink = none`. Under that literal guard, after executing `insert_coin` followed
  by `select_drink`, the stable concrete state `(soda = 2, water = 1, coin = 1, selected = soda)`
  refuses `insert_coin`, yielding `AbsRefusal(X) = {insert_coin, restock}` rather than
  `{restock}` (whereas the abstract machine `lst:vending` enables `insert_coin` after
  `insert_coin`). The public theorem `Papers.arxiv_2505_19069.vendingConcreteLiteral_not_failureRefines`
  verifies under standard Lean axioms that the literal listing does not satisfy `FailureRefines`
  against `lst:vending`. Removing `selectedDrink = none` from the guard of `insert_coin` yields
  `vendingConcrete`, which has the exact 29 states and 47 transitions reported for `vend_conc` in
  Table 1 (`main.tex:791`), matches the failure-trace calculations in the example at
  `main.tex:450-463`, and satisfies full failure divergence refinement and finite/infinite trace
  equivalence (`vendingConcrete_failureDivergenceRefines`, `vending_trace_equivalence`).
- **Divergence definition (`eq:definition_convergent`, `main.tex:471`, `arXiv:2505.19069`)**:
  The displayed formula writes `σ ∈ 𝒩_C*` for a skip-event loop `s ⇒^σ s`, whereas the prose
  immediately following clarifies that a divergent state admits a cycle of `skip`-refining events;
  allowing the empty sequence `σ = []` would make every state divergent. We formalize `divergence`
  using nonempty sequences (`σ ≠ []`).
- **Abstract refusal remark (`def:absRefusals`, `main.tex:442`, `arXiv:2505.19069`)**: The prose
  remark notes `X ∩ 𝒩_C = ∅` for a stable state's refusal set `X`, whereas under Definition 6 and
  Definition 7 stability implies `enabled(s) ∩ 𝒩_C = ∅`, i.e., `𝒩_C ⊆ refusal(s)`. As shown in
  `EventMapping.absRefusal_diff_newEvents`, `AbsRefusal(X)` is identical whether `𝒩_C` is kept in
  or removed from `X` because `ψ_{C,A}` has domain `E_C \ 𝒩_C`.
- **Algorithm 1 pseudocode (`alg:algB`, `main.tex:697-754`, `arXiv:2505.19069`)**: The printed
  pseudocode contains minor transcription slips (`trans_a` for `trans_c` at `main.tex:710`,
  collecting enabled events before `AbsRefusals` at `main.tex:744-746`, and returning
  `s_c ∈ divergence_C` rather than `s_c ∉ divergence_C` at `main.tex:748`). In `Refinement.lean`
  we formalize the intended coupled state-space exploration criterion (`CoupledFDCheck`) and prove
  its soundness (`coupledFDCheck_sound`), completeness for deterministic `A` with singleton initial
  states (`coupledFDCheck_complete`), equivalence (`coupledFDCheck_iff_failureDivergenceRefines`),
  and finite-state termination (`coupledReachable_finite`).
