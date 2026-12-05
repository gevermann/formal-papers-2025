# Protocol Insecurity with Finitely Many Sessions and XOR (`arXiv:2506.24072`)

This package formalizes all definitions, observations, lemmas, corollaries, theorems, and
complexity-theoretic decision procedures of R Ramanujam, Vaishnavi Sundararajan, and S P Suresh,
*Protocol insecurity with finitely many sessions and XOR* (`arXiv:2506.24072`), in Lean 4
(`v4.36.0`) unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`), with zero `sorry`s and zero custom or literature axioms.

## Source & Attribution

- **Title**: *Protocol insecurity with finitely many sessions and XOR*
- **Author(s)**: R Ramanujam, Vaishnavi Sundararajan, S P Suresh
- **Copyright**: Copyright © 2025 R Ramanujam, Vaishnavi Sundararajan, S P Suresh (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2506.24072 (`arXiv:2506.24072`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Structure

All declarations live in `namespace Papers.arxiv_2506_24072` and are exported through the root
module `Papers/arxiv_2506_24072.lean`:

| Module | Contents |
| :--- | :--- |
| `Terms.lean` | Dolev–Yao + XOR term algebra, total order, standard/atomic predicates, factors `fac`, canonical normal forms `nf`, and Lemma 14 (`lem:funcnormA`) |
| `Subterms.lean` | Variables `vars`, ground terms, subterms `st`, DAG sizes `‖·‖`, finite-domain substitutions, and Corollary 15 (1) (`cor:normintsub`) |
| `Derivations.lean` | Inference rules (Table 2), proof trees `Derivation`, literal and repaired normal proofs (Definition 2), derivability `⊢_dy`, and Theorem 3 (Normalization) |
| `SubtermProperty.lean` | Observation 4 (`obs:lrxor`), Theorem 5 (Subterm property), Lemma 16 (`lem:nfintsub-derive`), and compiling counterexamples to literal zero-handling cases |
| `Protocols.lean` | Roles, protocols, sessions, interleavings, runs, attacks, `K`-bounded insecurity (Definitions 7–10), sets `T_p` and `D`, and Observation 11 (`obs:honestsends`) |
| `Zaps.lean` | Typed and zappable terms, literal `zapLiteral` and repaired `zap` (Definitions 12–13), and Corollary 15 (2) (`cor:normintsub`) |
| `TypedProofs.lean` | Corollary 17 (`cor:whconst-proofs`), Lemma 18 (`lem:sigmax-in-sigmaTp` + literal counterexample), Lemma 19 (`lem:earlier-proof`), Definition 20 (`def:typed-proofs`), and Theorem 21 (`thm:rustur`) |
| `SmallSubst.lean` | Small substitution `σ*` (Definition 22), Lemma 23 (`lem:sigmastart-zapt`), Theorem 24 (`thm:simulate`), Lemma 25 (`lem:stzapnfintsub`), and Theorem 26 (`thm:vintsub-small`) |
| `SmallSubstWitnesses.lean` | Compiling counterexamples to literal Lemma 25 and Theorem 26, plus a concrete non-vacuity witness showing strict attack shrinking |
| `DagTerms.lean` | Hash-consed DAG representation `DagNode`, binary encoding `encDagNode`, well-formedness `DagWellFormed`, evaluation `evalDag`, and factor queries |
| `DagClosure.lean` | Downward subterm closure `downClosure`, canonical DAG construction `dagOfTermSet`, and multi-tape polynomial-time certificates |
| `DagOrder.lean` | Exact DAG term ordering comparator `dagNodeLt`, polynomial-time rank-certificate verifier `dagRankCheck`, soundness, and canonical rank witness |
| `DerivabilityP.lean` | DAG derivability language `dagDerivLanguage`, Gaussian-elimination saturation decider `derivCheck`, Theorem 6 (`thm_derivability_mem_P` in `Cslib.Complexity.P`), and witnesses |
| `AlphaRename.lean` | Order-preserving atom renaming `Term.mapAtom`, atom containment `Term.AtomsIn`, and invariance of `nf`, `st`, and `⊢_dy` |
| `BoundedAttack.lean` | Protocol subterm universe `protSubterms` and bounded small-attack compression (`exists_bounded_small_attack`) |
| `DagProtocol.lean` | DAG protocol encoding `DagRole`/`DagProtocol`, language `dagKBoundedInsecurity`, polynomial-time well-formedness decider `protWellFormedBool`, and bit-length bounds |
| `InsecurityCheck.lean` | Complete attack certificate `AttackWitness`, polynomial-time NP verifier `insecurityCheck`, and native multi-tape polynomial-time certificate |
| `InsecuritySound.lean` | Full soundness of `insecurityCheck` (`insecurityCheck_sound`) recovering a genuine `K`-bounded attack on `dp.toProtocol` |
| `InsecurityComplete.lean` | Helper lemmas for witness construction, DAG mapping, session checking, and substitution-map verification |
| `InsecurityNP.lean` | Completeness and polynomial witness bound (`insecurityCheck_complete`), Section 3.4 main theorem (`thm_kBoundedInsecurity_mem_NP` in `Cslib.Complexity.NP`), and concrete witnesses |

## Theorem Inventory

Every numbered definition, observation, lemma, corollary, and theorem in
`main.tex` (plus Section 1 and Section 3.4) is formalized 1-to-1:

| Source item (`main.tex`) | Lean declaration(s) in `Papers.arxiv_2506_24072` |
| :--- | :--- |
| §1, Table 1 (`main.tex:207–249`) | `Term`, `Term.IsStandard`, `Term.IsAtomic`, `Term.factors`, `Term.nf`, `Term.IsNormalized`, `Term.vars`, `Term.IsGround`, `Term.subterms`, `Term.subtermsSet`, `Term.dagSize`, `Subst`, `Subst.dagSize` |
| Table 2, Def. 1 (`main.tex:251–326`) | `Rule`, `Derivation`, `Derivation.lastRule`, `Derivation.axioms`, `Derivation.terms`, `Derivation.Derives` |
| Def. 2 (`main.tex:328–339`) | `Derivation.IsNormalLiteral` (literal), `Derivation.IsNormal` (repaired; see Formalization Notes §2) |
| Thm. 3 (`main.tex:341–396`) | `Derivation.exists_normal_derivation` |
| Obs. 4 `obs:lrxor` (`main.tex:398–423`) | `Derivation.obs_lrxor`, `counterexample_obs_lrxor_2a_and_subterm_property_literal`, `counterexample_obs_lrxor_2b_literal` |
| Thm. 5 (`main.tex:425–448`) | `Derivation.subterm_property` |
| Thm. 6 (`main.tex:450–461`) | `dagDerivLanguage`, `derivCheck_eq_true_iff`, `thm_derivability_mem_P`, `non_vacuity_dagDerivLanguage` |
| Def. 7 `def:prot` (`main.tex:464–468`) | `Role`, `Role.agVars`, `Role.intVars`, `Role.WellFormed`, `Protocol`, `Protocol.WellFormed` |
| Def. 8 `def:sessions` (`main.tex:470–474`) | `Session`, `Session.Valid`, `Session.Coherent` |
| Def. 9 `def:protruns` (`main.tex:476–496`) | `IsInterleavingPrefix`, `knowledgeAt`, `IsRunOfSessions`, `IsAttackOfSessions` |
| Def. 10 `def:insecurity` (`main.tex:498–500`) | `KBoundedInsecurity`, `dagKBoundedInsecurity` |
| §3 sets `T_p`, `D` (`main.tex:504–507`) | `constSet`, `stdNonVarSet` |
| Obs. 11 `obs:honestsends` (`main.tex:509–514`) | `obs_honest_sends` |
| Def. 12 `def:zappable` (`main.tex:517–519`) | `typedSet`, `IsTyped`, `IsZappableLiteral` (literal), `IsZappable` (repaired; see Formalization Notes §1) |
| Def. 13 `def:zap` (`main.tex:521–529`) | `zapLiteral` (literal), `zap` (repaired; see Formalization Notes §1) |
| Lem. 14 `lem:funcnormA` (`main.tex:531–549`) | `Term.func_nf_xor` |
| Cor. 15 `cor:normintsub` (`main.tex:551–568`) | `Subst.nf_apply_nf_xor` (part 1), `zap_nf_xor` and `zapLiteral_nf_xor` (part 2) |
| Lem. 16 `lem:nfintsub-derive` (`main.tex:572–583`) | `Derivation.substDeriv`, `Derivation.lastRule_substDeriv`, `Derivation.axioms_substDeriv`, `Derivation.terms_substDeriv` |
| Cor. 17 `cor:whconst-proofs` (`main.tex:585–592`) | `cor_whconst_proofs` |
| Lem. 18 `lem:sigmax-in-sigmaTp` (`main.tex:596–605`) | `lem_sigmax_in_sigmaTp` (repaired), `lem_sigmax_in_sigmaTp_of_zero_mem`, `counterexample_lem_sigmax_in_sigmaTp_literal` |
| Lem. 19 `lem:earlier-proof` (`main.tex:607–612`) | `lem_earlier_proof` |
| Def. 20 `def:typed-proofs` (`main.tex:617–619`) | `IsTypedDeriv` |
| Thm. 21 `thm:rustur` (`main.tex:621–645`) | `thm_rustur` |
| Def. 22 `def:vintsub` (`main.tex:648–650`) | `smallSubst` (repaired), `smallSubstLiteral` (literal) |
| Lem. 23 `lem:sigmastart-zapt` (`main.tex:652–697`) | `lem_sigmastart_zapt`, `lem_sigmastart_zapt_literal` |
| Thm. 24 `thm:simulate` (`main.tex:699–724`) | `thm_simulate`, `smallSubst_isAttackOfSessions` |
| Lem. 25 `lem:stzapnfintsub` (`main.tex:728–743`) | `lem_stzapnfintsub` (repaired), `counterexample_lem_stzapnfintsub_literal` |
| Thm. 26 `thm:vintsub-small` (`main.tex:745–753`) | `thm_vintsub_small` (repaired), `counterexample_thm_vintsub_small_literal`, `non_vacuity_smallSubst_attack_shrinks` |
| §3.4 NP procedure (`main.tex:755–758`) | `exists_bounded_small_attack`, `insecurityCheck_sound`, `insecurityCheck_complete`, `thm_kBoundedInsecurity_mem_NP`, `non_vacuity_dagKBoundedInsecurity` |

## Upstream Libraries Reused

The formalization directly targets canonical complexity classes and polynomial-time multi-tape
Turing machine infrastructure from `Cslib` and `CslibFrontier` (alongside `Mathlib`):

- `Cslib.Complexity.P` (via `CslibFrontier.Computability.Complexity.Classes.P.mem_P_of_computableInPolyTime`)
  for Theorem 6 (`thm_derivability_mem_P`).
- `Cslib.Complexity.NP` (via `CslibFrontier.Computability.Complexity.Classes.NP.Witness.mem_NP_of_verifier`)
  for the Section 3.4 main theorem (`thm_kBoundedInsecurity_mem_NP`).
- `CslibFrontier.Computability.Complexity.Problems.XORSAT.Dense` (`solveXORSATDense`,
  `solveXORSATDense_spec`, `computableInPolyTime_solveXORSATDense`) for the GF(2) linear-system
  check inside Theorem 6's `O(N^3)` saturation step.
- `CslibFrontier.Computability.Machines.Turing.MultiTape.*` (`enc_structure`, `ComputableInPolyTime`,
  binary list/nat encodings, decoders, and polynomial-time loop combinators) for verified native
  multi-tape polynomial-time certificates of `derivCheck`, `protWellFormedBool`, and
  `insecurityCheck`.

## Non-Vacuity Witnesses

Every major decision problem and compression theorem is paired with concrete, non-degenerate
ground witnesses proved under standard Lean axioms:

- `Papers.arxiv_2506_24072.non_vacuity_smallSubst_attack_shrinks`: constructs a concrete
  well-formed protocol and attack whose intruder substitution `σ` has arbitrarily large DAG size
  and verifies that `smallSubst` produces a strictly smaller valid attack on the same protocol.
- `Papers.arxiv_2506_24072.non_vacuity_dagDerivLanguage`: exhibits concrete positive and
  negative well-formed `DagDerivInstance` witnesses in and outside `dagDerivLanguage`.
- `Papers.arxiv_2506_24072.non_vacuity_dagKBoundedInsecurity`: exhibits a concrete well-formed
  `DagProtocol` with a 1-session XOR-oracle attack (`dpPos ∈ dagKBoundedInsecurity 1`) and a
  concrete well-formed protocol with no 1-session attack (`dpNeg ∉ dagKBoundedInsecurity 1`).

## Formalization Notes

During formalization of `arXiv:2506.24072`, three subtle boundary cases were encountered in the
literal compiled statements of `main.tex`. Each case is repaired
sharply without changing any downstream security or complexity theorem; all three literal
statements are paired with compiling counterexample witnesses under standard Lean axioms:

1. **Untyped atomic names in `zap` (`def:zappable`, `def:zap`, `lem:stzapnfintsub`, `thm:vintsub-small`, `main.tex:517–529, 728–753`)**:
   In the literal definition (`zapLiteral`), every atomic name `a ∈ N` satisfies `zap(a) = a` even
   when `a ∉ nf(Dσ)`. If the intruder substitution `σ` maps a variable to an XOR of arbitrarily
   many fresh untyped names `a₁ ⊕ ⋯ ⊕ aₘ`, then `zapLiteral` preserves all `aᵢ` intact, so each
   `aᵢ ∈ st(zapLiteral(nf(xσ)))` falls outside `zapLiteral(nf(T_pσ))` (falsifying literal
   Lemma 25) and `‖σ*‖` can exceed `|T_p|` by any prescribed margin `M` (falsifying literal
   Theorem 26). Both behaviors are witnessed unconditionally by
   `Papers.arxiv_2506_24072.counterexample_lem_stzapnfintsub_literal` and
   `Papers.arxiv_2506_24072.counterexample_thm_vintsub_small_literal`.
   Defining `IsZappable` for all standard terms outside `nf(Dσ)` (including atomic names, so
   `zap` maps untyped names to `0`) restores the exact statements of Corollary 15 (2)
   (`zap_nf_xor`), Lemma 23 (`lem_sigmastart_zapt`), Theorem 24 (`thm_simulate`), Lemma 25
   (`lem_stzapnfintsub`), Theorem 26 (`thm_vintsub_small`), and Section 3.4 NP membership
   (`thm_kBoundedInsecurity_mem_NP`).

2. **Zero-term handling in normal proofs (`Table 2`, `Definition 2`, `obs:lrxor`, `Theorem 5`, `main.tex:312, 328–339, 398–408, 425–427`)**:
   Under the literal normality clauses (`Derivation.IsNormalLiteral`), a `0`-premise `xor`
   derivation of `0` (as well as `xor` applications with `0` as a premise) is literally normal,
   and classifying `xor` with conclusion `0` as a destructor rule (`xor_d`) allows `0` to be
   derived by a destructor rule even when `0 ∉ st(X)`. This yields counterexamples to both
   clauses (2a)/(2b) of literal Observation 4 and the literal destructor clause of Theorem 5,
   witnessed by `Papers.arxiv_2506_24072.counterexample_obs_lrxor_2a_and_subterm_property_literal`
   and `Papers.arxiv_2506_24072.counterexample_obs_lrxor_2b_literal`.
   Strengthening `Derivation.IsNormal` to forbid `0` as an `xor` premise, require `ts = []` when
   an `xor` rule concludes `0`, and classify `xor` concluding `0` as a constructor rule (`xor_c`,
   leaving `xor_d` for standard nonzero conclusions) preserves full normalization
   (`Derivation.exists_normal_derivation`) and makes Observation 4 (`Derivation.obs_lrxor`),
   Theorem 5 (`Derivation.subterm_property`), and all downstream results hold verbatim.

3. **Zero term in Lemma 18 (`lem:sigmax-in-sigmaTp`, `main.tex:596–598`)**:
   In `arXiv:2506.24072`, Section 3 does not require `0 ∈ X₀` in `def:prot`. When a role sends
   `s₁ = 0` derived via the `0`-premise `xor` rule (or when `x ⊕ x = 0`), `0 ∈ st(nf(X₁σ))` can
   fail to be in `nf(Dσ)` or in `st(nf(r₁σ))`, witnessed by
   `Papers.arxiv_2506_24072.counterexample_lem_sigmax_in_sigmaTp_literal`.
   Adding the sharp hypothesis `t ≠ .name zero` yields `Papers.arxiv_2506_24072.lem_sigmax_in_sigmaTp`
   (and when `0 ∈ X₀`, the literal statement follows immediately as
   `Papers.arxiv_2506_24072.lem_sigmax_in_sigmaTp_of_zero_mem`). Because `0` is always
   derivable by the `0`-premise `xor` rule, Lemma 19 (`lem_earlier_proof`), Theorem 21
   (`thm_rustur`), Theorem 24 (`thm_simulate`), and Section 3.4 NP membership all hold
   unconditionally without assuming `0 ∈ X₀`.
