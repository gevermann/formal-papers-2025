# Logical GANs: Adversarial Learning through Ehrenfeucht–Fraïssé Games

Lean 4 formalization of the mathematical results of:

- **Author**: Mirco A. Mannucci (HoloMathics, LLC)
- **Title**: *Logical GANs: Adversarial Learning through Ehrenfeucht--Fraïssé Games*
- **arXiv**: `arXiv:2510.22824v1` (https://arxiv.org/abs/2510.22824)

## Scope

All formalized declarations live inside `namespace Papers.arxiv_2510_22824` and depend only on
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero custom axioms or
imported megatheorems.

The formalization covers all mathematical definitions, theorems, propositions, algorithm
constructions, loss functions, and directed-graph case study claims in Sections 3, 4, 5, and 7.4
of `arXiv:2510.22824v1`. Two minor source discrepancies in the preprint (the literal one-sided
wording of Definition 4.1 vs. Proposition 4.2, and the parenthetical directed-cycle / bridge claim
in Section 7.4) are formalized with concrete counterexamples and exact characterizations in
`## Formalization Notes`. The empirical CSV evaluation tables and PyTorch CPU training
curves in Section 6 (Tables 1–4, Experiments 1–4) and the software repository CLI instructions in
Appendix A are empirical/software notes outside the scope of mathematical formalization.

## Section-to-Module Mapping

| Paper Section | Module | Main Formalized Declarations |
|:--- |:--- |:--- |
| Section 3: Ehrenfeucht–Fraïssé Games (Definition 3.1, Theorem 3.2 `\label{thm:ef_char}`, EF round-resilience $r^\star$ and pseudodistances $d_{\mathrm{EF}}, \tilde{d}_{\mathrm{EF}}$) | `Papers/arxiv_2510_22824/EFGame.lean` | `DuplicatorWinsEF`, `DuplicatorWinsEFPointed`, `SentenceIndistinguishableUpTo`, `ef_characterization`, `ef_characterization_tfae`, `forall_duplicatorWinsEF_iff_elementarilyEquivalent`, `roundResilienceENat`, `efInvPseudodistance`, `efInvPseudodistance_ultrametric`, `cappedRoundResilience`, `efNegDistance`, `efInvDistance`, `efNegDistance_ultrametric`, `efInvDistance_ultrametric` |
| Section 4.1: Extension-Probe Game $\mathrm{EP}_k(T)$ (Definition 4.1, Proposition 4.2 `\label{prop:ep_ef_equiv}`) | `Papers/arxiv_2510_22824/ExtensionProbe.lean` | `ExtensionProbeStrategy`, `ExtensionProbeWins`, `prop_ep_ef_equiv`, `prop_ep_ef_equiv_sentenceIndistinguishable`, `extensionProbeWins_iff_exists_model_boundedRankEquiv`, `ForthOnlyStrategy`, `ForthOnlyExtensionProbeWins`, `extensionProbeWins_imp_forthOnlyExtensionProbeWins`, `errata_counterexample_standing_hypotheses`, `forthOnlyExtensionProbeWins_errata_counterexample`, `not_extensionProbeWins_errata_counterexample`, `forthOnly_not_iff_duplicatorWinsEF_errata` |
| Sections 4.2–4.3 & 7: Logical GAN Architecture & Idealized Equilibrium (Definition 4.3 `\label{def:logical_gan}`, Proposition 4.4 `\label{prop:equilibrium}`) | `Papers/arxiv_2510_22824/LogicalGAN.lean` | `IsDepthBoundedDiscriminator`, `isDepthBoundedDiscriminator_iff_exists_comp_hintikkaCode`, `LogicalGAN`, `IsDiscriminatorEquilibrium`, `IsDistributionalDepthEquiv`, `isDiscriminatorEquilibrium_iff_bounded01`, `adversarialValue`, `isDiscriminatorEquilibrium_iff_adversarialValue_le`, `prop_equilibrium_iff`, `prop_equilibrium_tfae`, `LogicalGAN.prop_equilibrium_tfae`, `LogicalGAN.equilibrium_latent_support_extensionProbeWins`, `digraphEquilibriumGAN_isEquilibrium`, `not_digraphNonEquilibriumGAN_isEquilibrium` |
| Section 5: EF-Probe Simulator & Logical Loss (Algorithm 1 `\label{alg:ef_distance}`, Section 5.3 `\label{sec:logical-loss}`) | `Papers/arxiv_2510_22824/LogicalLoss.lean` | `IsPartialGraphIso`, `alg1Step`, `alg1Pool`, `isPartialGraphIso_of_mem_alg1Pool`, `alg1RoundResilience`, `cappedRoundResilience_le_alg1UnprunedRoundResilience`, `alg1UnprunedRoundResilience_strict_gap`, `bfWinningTuple`, `exactEFRoundResilience_eq_cappedRoundResilience`, `singlePrototypeEFLoss`, `efPrototypeLoss`, `efPrototypeLoss_eq_zero_iff`, `logicalLoss`, `logicalLoss_eq_zero_iff`, `logicalLoss_eq_zero_imp_extensionProbeWins`, `logicalLoss_bidirectedCycle_three_eq_zero`, `logicalLoss_directedCycle_three_pos` |
| Section 7.4: Case Study — Two Edge-Disjoint Paths in Network Reliability | `Papers/arxiv_2510_22824/DigraphCaseStudy.lean` | `pathArcSet`, `AreArcDisjointPaths`, `HasTwoArcDisjointPathsBetween`, `HasTwoArcDisjointPaths`, `IsUnitArcCut`, `IsDirectedBridge`, `isDirectedBridge_iff_isUnitArcCut_endpoints`, `not_isDirectedBridge_iff`, `insertBypassArc`, `not_isUnitArcCut_insertBypassArc`, `HasMinInOutDegreeTwo`, `hasMinInOutDegreeTwo_of_hasTwoArcDisjointPaths`, `ArcOnDirectedCycle`, `exists_arcOnDirectedCycle_and_isDirectedBridge`, `bidirectedCycle`, `not_hasTwoArcDisjointPaths_directedCycle`, `hasTwoArcDisjointPaths_bidirectedCycle`, `nonempty_efStrategy_one_directedCycle_bidirectedCycle`, `isEmpty_efStrategy_two_directedCycle_bidirectedCycle`, `isEmpty_efStrategy_three_directedCycle_bidirectedCycle`, `existsTwoOutNeighborsSentence` |

## Formalization Notes

### 1. Section 4.1, Definition 4.1 and Proposition 4.2 (`\label{prop:ep_ef_equiv}`, `main.tex:150-157`)

- **Location in `arXiv:2510.22824v1`**: Section 4.1 (*A Builder--Opponent View (Extension-Probe Game)*), Definition 4.1 (*Extension-Probe Game $\mathrm{EP}_k(T)$*, `main.tex:150-152`) and Proposition 4.2 (*Equivalence to bounded EF*, `main.tex:154-157`).
- **Source statement**:
  Definition 4.1 defines $\mathrm{EP}_k(T)$ on a finite structure $G$ and theory $T$ by specifying that *"Opponent plays an EF-style $k$-round probe on $G$; after each Opponent pick in $G$, Builder answers with a matching pick in some $B \models T$ to keep the partial map a partial isomorphism. Builder wins if the map survives all $k$ rounds."* Proposition 4.2 then states: *"Builder wins $\mathrm{EP}_k(T)$ on $G$ iff there exists $B \models T$ such that Duplicator wins $EF_k(G, B)$."*
- **Mathematical note**:
  In the standard $k$-round Ehrenfeucht–Fraïssé game $EF_k(G, B)$, Spoiler (Opponent) may choose an element in either $G$ (a forth move) or $B$ (a back move) at each round. When $\mathrm{EP}_k(T)$ is interpreted as Builder selecting a target model $B \models T$ and playing the full two-sided back-and-forth game $EF_k(G, B)$ (`Papers.arxiv_2510_22824.ExtensionProbeStrategy` and `Papers.arxiv_2510_22824.ExtensionProbeWins`), Proposition 4.2 holds as stated (`Papers.arxiv_2510_22824.prop_ep_ef_equiv` and `Papers.arxiv_2510_22824.extensionProbeWins_iff_exists_model_boundedRankEquiv`, matching the paper's formulation in Section 7, `main.tex:350`: $\exists B \models T,\ G \equiv_k B$).
  If instead Definition 4.1 is read literally as a one-sided (forth-only) probe in which Opponent only picks elements in $G$ (`Papers.arxiv_2510_22824.ForthOnlyStrategy` and `Papers.arxiv_2510_22824.ForthOnlyExtensionProbeWins`), the backward implication ($\exists B \models T,\ \text{Duplicator wins } EF_k(G, B) \implies \text{Builder wins one-sided } \mathrm{EP}_k(T)$) holds (`Papers.arxiv_2510_22824.extensionProbeWins_imp_forthOnlyExtensionProbeWins`), but the forward implication fails for $k \ge 2$:
  - **Counterexample (`Papers/arxiv_2510_22824/ExtensionProbe.lean`)**:
    Over `FirstOrder.Language.graph`, let $G$ be the $1$-vertex empty simple graph `(⊥ : SimpleGraph (Fin 1))` (`Papers.arxiv_2510_22824.errataProbeGraph`), let $B_0$ be the $2$-vertex complete simple graph `(⊤ : SimpleGraph (Fin 2))` (`Papers.arxiv_2510_22824.errataTargetGraph`), and let $T = \mathrm{Th}(B_0)$ (`Papers.arxiv_2510_22824.errataCompleteGraphTheory`). Both structures are finite and nonempty and $B_0 \models T$ (`Papers.arxiv_2510_22824.errata_counterexample_standing_hypotheses`). Every sequence of Opponent picks in $G$ is constant (`0 : Fin 1`), so Builder wins the literal one-sided game for every $k$ by always responding with `0 : Fin 2` in $B_0$ (`Papers.arxiv_2510_22824.forthOnlyExtensionProbeWins_errata_counterexample`). However, every model $B \models T$ satisfies the rank-$2$ sentence $\exists x \exists y\, (x \ne y)$ (`Papers.arxiv_2510_22824.twoDistinctVerticesSentence`), which fails in the $1$-element structure $G$, so no $B \models T$ admits a winning Duplicator strategy in $EF_2(G, B)$ (`Papers.arxiv_2510_22824.not_extensionProbeWins_errata_counterexample`, combined in `Papers.arxiv_2510_22824.forthOnly_not_iff_duplicatorWinsEF_errata`).

### 2. Section 7.4, Directed-Cycle Certificate and Directed Bridges (`\label{sec:digraph-case}`, `main.tex:394, 397`)

- **Location in `arXiv:2510.22824v1`**: Section 7.4 (*Case Study: Two Edge-Disjoint Paths in Network Reliability*, `main.tex:394` and `main.tex:397`).
- **Source statement**:
  Line 394 defines a *directed bridge* as an arc *"whose removal kills reachability for some ordered pair."* Line 397 then states as a certificate heuristic: *"keep edges on directed cycles (no directed bridges)."*
- **Mathematical note**:
  Unlike in undirected graphs (where an edge is non-bridge iff it lies on a cycle), in a directed graph lying on a directed cycle does **not** prevent an arc from being a directed bridge under the paper's definition. Specifically, an arc $e = (u, v)$ fails to be a directed bridge iff $v$ remains reachable from $u$ after deleting $e$ (`Papers.arxiv_2510_22824.not_isDirectedBridge_iff`), whereas lying on a directed cycle only provides a return path from $v$ back to $u$ (`Papers.arxiv_2510_22824.ArcOnDirectedCycle`), which is necessary for two arc-disjoint paths (`Papers.arxiv_2510_22824.arcOnDirectedCycle_of_hasTwoArcDisjointPaths`) but not sufficient to prevent $e$ from being a directed bridge.
  - **Counterexample (`Papers/arxiv_2510_22824/DigraphCaseStudy.lean`)**:
    In the paper's own one-way directed $n$-cycle `Digraph.directedCycle n` for any $n \ge 2$, every arc lies on the directed cycle (`Papers.arxiv_2510_22824.arcOnDirectedCycle_directedCycle`), yet deleting any arc $(u, v)$ destroys reachability from $u$ to $v$, so every arc is simultaneously a directed bridge (`Papers.arxiv_2510_22824.isDirectedBridge_directedCycle`, combined in `Papers.arxiv_2510_22824.exists_arcOnDirectedCycle_and_isDirectedBridge`).

## Source & Attribution

- **Title**: *Logical GANs: Adversarial Learning through Ehrenfeucht--Fraïssé Games*
- **Author(s)**: Mirco A. Mannucci
- **Copyright**: Copyright © 2025 Mirco A. Mannucci (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2510.22824 (`arXiv:2510.22824v1`); arXiv cs.LG (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
