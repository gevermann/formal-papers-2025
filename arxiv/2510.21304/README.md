# Arbitration-Free Consistency is Available (and Vice Versa)

Lean 4 formalization of Hagit Attiya, Constantin Enea, and Enrique Román-Calvo,
*Arbitration-Free Consistency is Available (and Vice Versa)* (`arXiv:2510.21304`),
verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero
`sorry`s.

## Source & Attribution

- **Title**: *Arbitration-Free Consistency is Available (and Vice Versa)*
- **Author(s)**: Hagit Attiya, Constantin Enea, Enrique Román-Calvo
- **Copyright**: Copyright © 2025 Hagit Attiya, Constantin Enea, Enrique Román-Calvo (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2510.21304 (`arXiv:2510.21304`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

The paper characterizes which distributed storage specifications `(C, O)` — combining an abstract
consistency model `C` defined by visibility formulas with a maximally-layered operation
specification `O` — admit an available (always-responsive, partition-tolerant) storage
implementation. The main theorem (**Arbitration-Free Consistency**, Theorem 8.1) establishes that
`(C, O)` admits an available implementation if and only if `C` is arbitration-free with respect to
`O` (i.e., has a normal form whose visibility formulas do not use the global arbitration order
`ar`). Consequently, Causal Consistency (`CC`) is the strongest consistency model that admits an
available implementation (Corollary 8.3).

All Lean declarations live in `namespace Papers.arxiv_2510_21304` and are exported via
`Papers/arxiv_2510_21304.lean`.

## Upstream Reuse

- `Cslib.Foundations.Relation.Defs`: `Relation.Acyclic` for acyclicity of `so ∪ wr` in `History`
  (`Executions.lean`).
- `Cslib.Foundations.Semantics.LTS.Basic`: `Cslib.LTS`, `Cslib.LTS.MTr`, `Cslib.LTS.traces`,
  `Cslib.LTS.CanReach`, and `Cslib.LTS.IsTerminal` for programs, storage implementations, and
  asymmetric parallel composition (`Implementations.lean`, `CausalStorage.lean`, `Dekker.lean`).
- `Mathlib`: finite sets (`Finset`, `Set.Finite`), extended naturals (`ℕ∞`), transitive closure
  (`Relation.TransGen`), and object-space permutations (`Equiv.Perm`).

## Module Structure

| Module | Contents |
| :--- | :--- |
| `Papers/arxiv_2510_21304.lean` | Public umbrella re-exporting all submodules |
| `Papers/arxiv_2510_21304/Executions.lean` | `Event`, `History`, `AbstractExecution`, `Context` |
| `Papers/arxiv_2510_21304/Layers.lean` | `IsStrictChain`, `layer`, `topLayers`, finite maximality & bound lemmas |
| `Papers/arxiv_2510_21304/Visibility.lean` | `BaseRel`, `RelExpr`, `VisibilityFormula`, `unfoldSimple`, `strictXStrengthenings` |
| `Papers/arxiv_2510_21304/ConsistencyModels.lean` | `ConsistencyModel`, `ctxtSet`, `WeakerThan`, `RVC`/`CC`/`PC`/`SC`/`BS`, `CausalSuffixClosed`, `SemCausalSuffixClosed` |
| `Papers/arxiv_2510_21304/Specs.lean` | `LayerOrder`, `OpSpec`, `IsValidExec`, `IsBasicNormalForm`, `IsNormalForm`, `IsArbitrationFree`, `exists_normalForm`, `conflictMaximal_exact_witness`, `isVacuous_of_layerBound_le_suffixes` |
| `Papers/arxiv_2510_21304/Implementations.lean` | `ImplAction`, `Program`, `StorageImpl`, `asymmetricParallel`, `IsAvailable`, `IsValidImpl`, `IsAvailableImpl`, `exists_terminal_no_recv_trace` |
| `Papers/arxiv_2510_21304/CausalStorage.lean` | Universal available `CC` storage implementation `ccImpl` and `ccImpl_isAvailableImpl_cc` |
| `Papers/arxiv_2510_21304/Dekker.lean` | Local replica execution semantics, `ObjSymmetry`, `HasExecutionCorrectors`, `twoReplicaProgram`, `twoReplicaProgram_terminal_exec` |
| `Papers/arxiv_2510_21304/AFC.lean` | `afc_theorem`, `no_available_impl_with_ar`, `arbitrationFree_invariant_across_normalForms`, `cc_strongest_available` |
| `Papers/arxiv_2510_21304/Examples.lean` | Concrete specs (`LWW-KV`, `MVR`, `FAA`, `Counter`, `MultiObj-KV`), unconditional `ObjSymmetry`/`HasExecutionCorrectors` instances, and joint non-vacuity witnesses |

## Correspondence with `main.tex`

| Source item (`main.tex`) | Lean declaration(s) in `Papers.arxiv_2510_21304` |
| :--- | :--- |
| Definition `def:normal-form` (`main.tex:1139-1142`) & existence (`main.tex:1145`) | `OpSpec.IsBasicNormalForm`, `OpSpec.IsBasicNormalFormOf`, `OpSpec.IsNormalForm`, `OpSpec.IsNormalFormOf`, `OpSpec.exists_basicNormalForm`, `OpSpec.exists_normalForm` |
| Definition `def:arbitration-free-model` (`main.tex:1150-1152`) | `OpSpec.IsArbitrationFree`, `OpSpec.IsBasicArbitrationFree` |
| Normal-form invariance (`main.tex:1155`) | `arbitrationFree_invariant_across_normalForms` |
| Theorem `th:characterization-cons-available` — AFC (`main.tex:1170-1179`) | `afc_theorem` (with `exists_available_of_arbitrationFree`, `exists_available_of_basicArbitrationFree`) |
| Lemma `lemma:cons-available:3-1` / `lemma:cons-available:no-implementation-with-ar` (`main.tex:1186-1220`) | `no_available_impl_with_ar`, `no_available_impl_with_ar_of_causalSuffixClosed` (steps: `exists_terminal_no_recv_trace`, `isValidExec_cc_of_rb_eq_so`, `twoReplicaProgram_terminal_exec`, `conflictMaximal_exact_witness`, `isVacuous_of_layerBound_le_suffixes`) |
| Corollary `corollary:cc-strongest` (`main.tex:1225-1229`) | `cc_strongest_available` (with `ccImpl_isAvailableImpl_cc`, `ConsistencyModel.weakerThan_cc_of_all_arFree`) |
| Concrete storage instances & witnesses | `lwwKVSpec`, `mvrSpec`, `faaSpec`, `counterSpec`, `multiObjKVSpec`, `lww_afc_sc`, `lww_sc_not_available`, `lww_sc_not_arbitrationFree`, `lww_cc_arbitrationFree`, `lww_rvc_arbitrationFree`, `lww_cc_strongest`, `mvr_sc_not_available` |

## Formalization Notes

- **Staged LaTeX snapshot**: The staged `main.tex` contains the
  top-level section headers, `def:normal-form`, `def:arbitration-free-model`,
  `th:characterization-cons-available`, `lemma:cons-available:no-implementation-with-ar` (with
  its 6-step proof sketch), and `corollary:cc-strongest`, while `\input`-referenced subsection
  files are not bundled in the snapshot. The supporting definitions (histories, abstract
  executions, visibility formulas, generalized maximally-layered operation specifications, LTS
  implementations, and concrete storage examples) follow the full `arXiv:2510.21304` framework.
- **Explicit statement of Section 7.2 assumptions**: In `afc_theorem`,
  `no_available_impl_with_ar`, `arbitrationFree_invariant_across_normalForms`, and
  `cc_strongest_available`, the paper's standing assumptions on generalized storage specifications
  are parameterized explicitly as typeclasses and hypotheses: infinite event identifiers
  (`[Infinite Id]`), at least two replicas (`[Nontrivial Rep]`), infinite object domain
  (`[Infinite Obj]`), object-permutation symmetry (`ObjSymmetry O`), execution correctors for
  conditional read-writes (`HasExecutionCorrectors O sym`), inclusion of Return-Value Consistency
  (`IncludesRVC C`), read-from coverage across `O`-equivalent models (`WrCovered`), and semantic
  causal-suffix closure (`SemCausalSuffixClosed`, implied by syntactic `CausalSuffixClosed`).
  All hypotheses are jointly inhabited unconditionally on concrete specs (`LWW-KV`, `MVR`, `FAA`,
  `Counter`, `MultiObj-KV`) in `Examples.lean` (see `lww_afc_sc`, `lww_sc_not_available`,
  `lww_cc_strongest`, and `mvr_sc_not_available`).
- **Index convention in proof sketch (`main.tex:1197`)**: In the proof sketch of
  `lemma:cons-available:no-implementation-with-ar` (`main.tex:1197`), the sentence stating that
  `e_{len(v)}^{x_l}` reads `x_{1-l}` differs by a subscript swap from the subsequent steps
  (`main.tex:1210, 1212, 1215`), which consistently have `e_{len(v)}^{x_l}` reading `x_l` so that
  `e_0^{x_0} ∈ ctxt_{x_0}(e_{len(v)}^{x_0})` holds. The formal proof in `AFC.lean` follows the
  consistent indexing of `main.tex:1210–1215`.
- **Initial event visibility**: `ConsistencyModel.ctxtSet` includes `Event.init` for every
  non-initial event `e ∈ ξ.events`, matching `main.tex:1215` (where `init` is visible for `x_0`
  whenever no later same-replica write precedes it) while preserving the semantics of `RVC`,
  `CC`, `PC`, `SC`, and `BS k`.
