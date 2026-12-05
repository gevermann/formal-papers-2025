# Higher-Order Pattern Unification Modulo Similarity Relations (`arXiv:2507.13208v1`)

## Source & Attribution

- **Title**: *Higher-Order Pattern Unification Modulo Similarity Relations*
- **Author(s)**: Besik Dundua, Temur Kutsia
- **Copyright**: Copyright © 2025 Besik Dundua, Temur Kutsia (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2507.13208 (`arXiv:2507.13208v1`); arXiv cs.AI (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This repository formalizes all definitions, constructions, lemmas, propositions, theorems, and worked examples of `TR-DK-Fuzzy-hopu.tex` (`arXiv:2507.13208v1`) inside `namespace Papers.arxiv_2507_13208`, verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero custom axioms or `sorry`s.

## Canonical Upstream Carriers Reused

- `unitInterval` (`Mathlib.Topology.UnitInterval`) for membership degrees `[0, 1]` and cut thresholds `μ`.
- `TNorm`, `TNorm.godel`, `TNorm.product`, `halfUnitInterval`, `quarterUnitInterval` (`PaperLib.Order.Lattice.TriangularNorm`, `PaperLib.Order.Lattice.TriangularNormDuality`) for fuzzy triangular norms.
- `Multiset.IsDershowitzMannaLT`, `Multiset.wellFounded_isDershowitzMannaLT` (`Mathlib.Data.Multiset.DershowitzManna`) for the Dershowitz–Manna multiset termination ordering.
- `Relation.IsTerminating`, `Relation.IsNormalForm`, `Relation.normalForm_unique_of_isTerminating_of_isLocallyConfluent` (`PaperLib.Logic.ProofTheory.Rewriting`) for termination and determinism of `varelimsu` and `hopsu`.

## Paper Statement Mapping

| Source Reference (`TR-DK-Fuzzy-hopu.tex`) | Description | Lean Declaration(s) |
| :--- | :--- | :--- |
| §2 (Preliminaries, L186–205) | Simple types, typed signatures, locally nameless $\lambda$-terms, $\eta$-long $\beta$-normal forms | `SimpleType`, `Signature`, `Term`, `HasType`, `etaLongBetaNorm`, `NipkowTerm` |
| §2 Definition (L206–210) | Higher-order patterns (and non-pattern `λ x. X(x, x)` refutation) | `IsHigherOrderPattern`, `not_isHigherOrderPattern_dup_bvar`, `NipkowTerm.IsPattern`, `IsNipkowPattern`, `nipkowTerm_isPattern_iff_isNipkowPattern`, `isHigherOrderPattern_of_isNipkowPattern` |
| §2 Definition (L243–245) | Proximity and similarity relations (`T`-transitivity) and cut equivalence classes | `FuzzyRel`, `IsProximityRel`, `IsSimilarityRel`, `IsSimilarityRel.equivalence_cut_godel` |
| §2 Definition (L255–269) | Extension of alphabet fuzzy relation to terms | `normalTermSim`, `termSim` |
| §2 Non-idempotent example (L281–285) | Product T-norm non-preservation `0.5 ≠ 0.25` | `prodEx_termSim_pos_and_ne` |
| §2 Proposition 1 (L289–294) | Substitution preservation (counterexample for literal (a), sharp repair, exact (b)) | `prop1_idempotent_counterexample`, `termSim_subst_le_of_idem`, `termSim_subst_eq_of_isPattern` |
| §2 Theorem 1 (L319–321) | Similarity preservation on terms for any T-norm | `normalTermSim_similarity`, `termSim_similarity` |
| §2 Definition (L338, L341–346) | $(\mathcal{R},\mu)$-equivalence, generality ordering, unification problem, unifier, degree, mgu | `SimEquiv`, `MoreGeneral`, `UnifEq`, `UnifProb`, `unifDegree`, `IsUnifier`, `IsMGU` |
| §2 Example 1 (L357–375) | MGUs vs. degree-maximal unifiers ($\sigma_1,\dots,\sigma_5$), global bound `0.6`, and `IsMGU` | `ex1_isUnifier_1`–`ex1_isUnifier_5`, `ex1_sigma1_sigma2_sigma3_equiv`, `ex1_sigma4_strictly_less_general`, `ex1_sigma5_strictly_less_general`, `ex1_max_degree`, `ex1_isMGU_1`–`ex1_isMGU_3`, `ex1_half_lt_max_degree` |
| §3 Rules (L381–471) | `VE1`, `VE2`, `varelimsu`, `Abs`, `Dec`, `SV`, `Ori`, `LF`, `Fail`, `StepSU`, `hopsu`, determinism | `VarElimStep`, `varelimsu`, `StepSU`, `stepsu_det_unique`, `hopsu` |
| §3 Example 2 (L473–498) | Running execution for $\mu = 0.4$ (both branches), $\mu = 0.7$, and $\mu = 1$ | `ex2_hopsu_cut_04`, `ex2_hopsu_second_branch`, `ex2_hopsu_cut_07_fail`, `ex2_hopsu_cut_1_fail` |
| §3 Theorem 2 (L500–530) | Termination of `varelimsu` and `hopsu` | `varElimStep_terminating`, `stepSU_measure_lt`, `stepSU_terminating`, `hopsu_termination` |
| §3 Lemma 1 (L534–592) | Single-step soundness of `varelimsu` and `StepSU` | `varElimStep_sound`, `varelimsu_sound`, `stepsu_sound` |
| §3 Theorem 3 (L594–608) | Soundness of `hopsu` | `hopsu_sound` |
| §3 Lemma 2 (L610–750) | Single-step completeness, repaired idempotent lemma, unconditional step, counterexamples | `varelimsu_complete`, `stepsu_complete_idem`, `stepsu_complete_step`, `lemma2_nonidem_counterexample`, `lemma2_dom_empty_prob_witness` |
| §3 Theorem 4 (L752–782) | Completeness, mgu, degree-maximality, failure iff, and `dom(τ)` counterexample/corollary | `hopsu_complete`, `hopsu_isMGU`, `hopsu_degree_maximal`, `hopsu_eq_fail_iff_not_unifiable`, `hopsu_complete_of_dom_subset_fv`, `thm4_dom_tau_counterexample` |
| §4 Crisp limit (L787–800) | Crisp $\mu = 1$ equivalence and cyclic occurs-check `{F ≃ c(G), G ≃ c(F)}` failure | `isUnifier_one_discrete_iff`, `hopsu_crisp_iff`, `sec4_crisp_occurs_check_fail` |
| §4 T-norms (L803–818) | Multiset product T-norm incompleteness (`μ = 0.3`) and suboptimality (`μ = 0.1`) | `MultisetStepSU`, `sec4_prod_substB_isUnifier_03`, `sec4_prod_substA_degree`, `sec4_prod_hopsu_03_fail`, `sec4_prod_hopsu_01_suboptimal` |

## Module Structure

1. [`Papers/arxiv_2507_13208.lean`](Papers/arxiv_2507_13208/) — Umbrella re-exporting all 28 leaf modules.
2. [`Papers/arxiv_2507_13208/Term.lean`](Papers/arxiv_2507_13208/Term.lean) — Simple types, signatures, locally nameless terms, typing, opening/closing, capture-avoiding substitution.
3. [`Papers/arxiv_2507_13208/NormalForm.lean`](Papers/arxiv_2507_13208/NormalForm.lean) — $\beta/\eta$-reduction, normalization by evaluation (`etaLongBetaNorm`), higher-order patterns (`not_isHigherOrderPattern_dup_bvar`), `NipkowTerm`.
4. [`Papers/arxiv_2507_13208/FuzzySimilarity.lean`](Papers/arxiv_2507_13208/FuzzySimilarity.lean) — Proximity/similarity relations, `termSim`, Theorem 1 (`termSim_similarity`), `UnifProb`, `IsUnifier`, `IsMGU`, and `prop1_idempotent_counterexample`.
5. [`Papers/arxiv_2507_13208/SubstitutionSim.lean`](Papers/arxiv_2507_13208/SubstitutionSim.lean) — Substitution commutation with $\eta$-long $\beta$-normalization (`etaLongBetaNorm_subst_etaLongBetaNorm`, `etaLongBetaNorm_subst_congr`) via logical-relation semantics.
6. [`Papers/arxiv_2507_13208/Proposition1.lean`](Papers/arxiv_2507_13208/Proposition1.lean) — Proof of Proposition 1(b) (`termSim_subst_eq_of_isPattern`) and sharp idempotent repair (`termSim_subst_le_of_idem`).
7. [`Papers/arxiv_2507_13208/Section2Examples.lean`](Papers/arxiv_2507_13208/Section2Examples.lean) — Non-idempotent substitution counterexample and Example 1 ($\sigma_1,\dots,\sigma_5$ unifiers, equivalence, and strict inferiority of $\sigma_4, \sigma_5$).
8. [`Papers/arxiv_2507_13208/Example1MGU.lean`](Papers/arxiv_2507_13208/Example1MGU.lean) — Example 1 global degree bound (`ex1_max_degree`), `IsMGU` proofs (`ex1_isMGU_1`–`ex1_isMGU_3`), and strict non-maximality (`ex1_half_lt_max_degree`).
9. [`Papers/arxiv_2507_13208/PatternUnif.lean`](Papers/arxiv_2507_13208/PatternUnif.lean) — Nipkow pattern well-typedness, bound-variable instantiation, $\eta$-expansion, pattern substitutions, unification measure.
10. [`Papers/arxiv_2507_13208/InstBVarCompat.lean`](Papers/arxiv_2507_13208/InstBVarCompat.lean) — Compatibility of `etaLongBetaNorm` and `NipkowTerm.instBVar`.
11. [`Papers/arxiv_2507_13208/NormalSpine.lean`](Papers/arxiv_2507_13208/NormalSpine.lean) — Normal-form spine inversion lemmas for pattern terms.
12. [`Papers/arxiv_2507_13208/NormalInst.lean`](Papers/arxiv_2507_13208/NormalInst.lean) — Bound-variable renaming and instantiation invariance for `normalTermSim`.
13. [`Papers/arxiv_2507_13208/AbstractBVar.lean`](Papers/arxiv_2507_13208/AbstractBVar.lean) — Bound-variable abstraction helper (`abstractBVar`) and typing preservation.
14. [`Papers/arxiv_2507_13208/BVarSimInvariance.lean`](Papers/arxiv_2507_13208/BVarSimInvariance.lean) — Congruence of `normalTermSim` and `termSim` under bound-variable abstraction.
15. [`Papers/arxiv_2507_13208/VarElim.lean`](Papers/arxiv_2507_13208/VarElim.lean) — Variable elimination (`VE1`, `VE2`, `varelimsu`), determinism, termination, and state invariant `VarElimInv`.
16. [`Papers/arxiv_2507_13208/Unification.lean`](Papers/arxiv_2507_13208/Unification.lean) — `StepSU` (`Abs`, `Dec`, `SV`, `Ori`, `LF`, `Fail`), determinism, Theorem 2 (`hopsu_termination`), and `StepSUConfigInv`.
17. [`Papers/arxiv_2507_13208/OccursCheck.lean`](Papers/arxiv_2507_13208/OccursCheck.lean) — Unsolvability of occurs-check cycles and rigid-rigid cut failures.
18. [`Papers/arxiv_2507_13208/SoundnessHelpers.lean`](Papers/arxiv_2507_13208/SoundnessHelpers.lean) — Soundness helpers for `VE1`, `VE2`, and `SV`.
19. [`Papers/arxiv_2507_13208/Soundness.lean`](Papers/arxiv_2507_13208/Soundness.lean) — `varelimsu_sound`, Lemma 1 (`stepsu_sound`), and Theorem 3 (`hopsu_sound`).
20. [`Papers/arxiv_2507_13208/VarElimRange.lean`](Papers/arxiv_2507_13208/VarElimRange.lean) — Range and pattern-unifier witnesses generated along `VarElimStep`.
21. [`Papers/arxiv_2507_13208/VarElimCompleteStep.lean`](Papers/arxiv_2507_13208/VarElimCompleteStep.lean) — Single-step completeness witness construction for `VarElimStep`.
22. [`Papers/arxiv_2507_13208/VarElimComplete.lean`](Papers/arxiv_2507_13208/VarElimComplete.lean) — Multi-step completeness of `varelimsu` (`varelimsu_complete`).
23. [`Papers/arxiv_2507_13208/CompletenessStep.lean`](Papers/arxiv_2507_13208/CompletenessStep.lean) — Unconditional completeness step `stepsu_complete_step` and repaired idempotent step `stepsu_complete_idem` with `StepSUIdemInv`.
24. [`Papers/arxiv_2507_13208/Lemma2Counterexamples.lean`](Papers/arxiv_2507_13208/Lemma2Counterexamples.lean) — Compiling counterexamples for Lemma 2 (`lemma2_nonidem_counterexample`, `lemma2_dom_empty_prob_witness`).
25. [`Papers/arxiv_2507_13208/Completeness.lean`](Papers/arxiv_2507_13208/Completeness.lean) — Theorem 4 (`hopsu_complete`, `hopsu_isMGU`, `hopsu_degree_maximal`), completeness-failure equivalence, conditional `hopsu_complete_of_dom_subset_fv`, and `thm4_dom_tau_counterexample`.
26. [`Papers/arxiv_2507_13208/Example2Setup.lean`](Papers/arxiv_2507_13208/Example2Setup.lean) — Signature, similarity relation, terms, and substitution witnesses for Example 2.
27. [`Papers/arxiv_2507_13208/Example2.lean`](Papers/arxiv_2507_13208/Example2.lean) — Full derivations for Example 2 (`μ = 0.4` both branches, `μ = 0.7`, and `μ = 1`).
28. [`Papers/arxiv_2507_13208/CrispEquivalence.lean`](Papers/arxiv_2507_13208/CrispEquivalence.lean) — Crisp `μ = 1` equivalence (`hopsu_crisp_iff`) and Section 4 occurs-check example (`sec4_crisp_occurs_check_fail`).
29. [`Papers/arxiv_2507_13208/DiscussionExamples.lean`](Papers/arxiv_2507_13208/DiscussionExamples.lean) — Section 4 multiset product T-norm incompleteness and suboptimality examples.

## Formalization Notes

This section records verified mathematical and typographical discrepancies identified in `TR-DK-Fuzzy-hopu.tex` (`arXiv:2507.13208v1`, Besik Dundua and Temur Kutsia, *Higher-Order Pattern Unification Modulo Similarity Relations*) during formalization, together with compiling Lean 4 counterexamples under all standing assumptions of the paper and the sharp statements proved in the formalization.

---

### 1. Proposition 1(a): Strict Equality Fails for Erasing Substitutions

- **Source location**: `TR-DK-Fuzzy-hopu.tex`, Section 2 (Preliminaries), Proposition 1 (lines 289–294) and proof (lines 295–316).
- **Published statement**: Given a similarity relation $\mathcal{R}$ using T-norm $\land$, terms $t$ and $s$, and substitution $\sigma$, $\mathcal{R}(t, s) > 0$ implies $\mathcal{R}(t, s) = \mathcal{R}(t\sigma, s\sigma)$ whenever **(a)** $\land$ is idempotent or **(b)** $t$ and $s$ are higher-order patterns.
- **Discrepancy**: Part **(a)** is false when $t$ and $s$ are non-patterns and $\sigma$ is an *erasing* substitution (where a bound variable $y_1$ in $X\sigma = \lambda y_1,\dots,y_m. r$ occurs zero times in $r$). In the proof (lines 308–314), the case where $r$ does not contain $y_i$ is overlooked: replacing $X$ by a constant function discards the subterms $t'_i, s'_i$ whose similarity degree strictly determined $\mathcal{R}(t, s) < 1$.
- **Counterexample (`prop1_idempotent_counterexample` in [`Papers/arxiv_2507_13208/FuzzySimilarity.lean`](Papers/arxiv_2507_13208/FuzzySimilarity.lean))**: Under all standing assumptions of the paper (countably infinite constant and variable alphabets, non-empty base types, infinitely many variables of every simple type, finite-support well-typed substitution $\sigma$, alphabet fuzzy relation $\mathcal{R}_A$, and the idempotent Gödel similarity relation `TNorm.godel`), take $t = X(a)$, $s = X(b)$, $\mathcal{R}_A(a, b) = 1/2 > 0$, and $\sigma = \{X \mapsto \lambda x.\, c\}$. Then $\mathcal{R}(t, s) = 1/2 > 0$, whereas $\mathcal{R}(t\sigma, s\sigma) = \mathcal{R}(c, c) = 1 \neq 1/2$.
- **Sharp repair**:
  - For any idempotent T-norm `T` and arbitrary terms, the sharp monotonic bound $\mathcal{R}(t, s) \le \mathcal{R}(t\sigma, s\sigma)$ holds (`termSim_subst_le_of_idem` in [`Papers/arxiv_2507_13208/Proposition1.lean`](Papers/arxiv_2507_13208/Proposition1.lean)).
  - Part **(b)** holds as equality $\mathcal{R}(t, s) = \mathcal{R}(t\sigma, s\sigma)$ without modification (`termSim_subst_eq_of_isPattern` in [`Papers/arxiv_2507_13208/Proposition1.lean`](Papers/arxiv_2507_13208/Proposition1.lean)).

---

### 2. Definition 4 Repeated Subscript Typo

- **Source location**: `TR-DK-Fuzzy-hopu.tex`, Section 2, Definition 4 (line 343).
- **Published statement**: Line 343 writes the unification problem as $\{t_1 \simeq_{\mathcal{R},\mu}^? s_1, \dots, t_1 \simeq_{\mathcal{R},\mu}^? s_1\}$ with repeated index $1$ before computing $\mathcal{R}(t_1\sigma, s_1\sigma) \land \dots \land \mathcal{R}(t_n\sigma, s_n\sigma)$.
- **Formalization resolution**: `UnifProb` and `PatternUnifProb` represent arbitrary finite lists `[(t₁, s₁), ..., (tₙ, sₙ)]` with distinct index positions.

---

### 3. Lemma 2 & Theorem 4

- **Source location**: `TR-DK-Fuzzy-hopu.tex`, Section 3, Lemma 2 (lines 610–625), its proof (lines 626–750), and Theorem 4 (lines 752–782).
- **Discrepancy 3(a) — Invalid WLOG idempotence assumption on $\tau$ (line 627)**:
  - The proof of Lemma 2 opens: *"Assume without loss of generality that $\tau$ is idempotent."* However, the step-level conclusion asserts the existence of $\varphi_1$ supported on new variables such that $\varphi_1 \tau$ solves $P_1$ and $\sigma_1 \precsim_{\mathcal{R},\mu}^{\dots} \varphi_1 \tau$ **for the specific substitution $\tau$ given in the hypothesis**, which fails when $\tau$ is not idempotent.
  - **Counterexample (`lemma2_nonidem_counterexample` in [`Papers/arxiv_2507_13208/Lemma2Counterexamples.lean`](Papers/arxiv_2507_13208/Lemma2Counterexamples.lean))**: On `(cexSig, cexRel)` (satisfying all standing assumptions of the paper), let $P_0 = \{F_0(1) \simeq^? F_0(0),\ F_0(1) \simeq^? G_0(0)\}$, `used` $= \{F_0, G_0, X_0\}$, and take the non-idempotent unifier $\tau = \{F_0 \mapsto \lambda x.\, X_0,\ G_0 \mapsto \lambda z.\, X_0,\ X_0 \mapsto b\}$ (whose degree is $1 \ge \mu$ and satisfies `idSubst` $\precsim_{\mathcal{R},\mu}^{\text{used}} \tau$). Deterministic `StepSU.sv` yields $P_1 = \{H \simeq^? G_0(0)\}$ with new variable $H \in \mathrm{used}_1 \setminus \mathrm{used}$, yet **no** well-typed $\varphi_1$ supported on $\mathrm{fv}(P_1) \setminus \mathrm{fv}(P_0) = \{H\}$ with $\mathrm{fv}(\mathrm{ran}(\varphi_1)) \cap \mathrm{dom}(\tau) = \emptyset$ makes $\varphi_1 \tau$ a unifier of $P_1$. (Under composition $\varphi_1 \tau$, the right-hand side of $P_1$ evaluates to $G_0(0)(\varphi_1 \tau) = X_0$ rather than $b$, so neither $\varphi_1(H) = X_0$ — which yields $H(\varphi_1 \tau) = X_0 \tau = b \neq X_0$ — nor $\varphi_1(H) = b$ solves $P_1$; setting $\varphi_1(H) = F_0(0)$ or $G_0(0)$ would solve $P_1$ while violating $\mathrm{fv}(\mathrm{ran}(\varphi_1)) \cap \mathrm{dom}(\tau) = \emptyset$.)
- **Discrepancy 3(b) — Broken proof equality $\mathrm{dom}(\varphi_1) = \mathrm{fv}(P_1) \setminus \mathrm{fv}(P_0)$ (lines 619, 651, 705; Theorem 4 line 765)**:
  - Even when $\tau$ **is** idempotent and $\sigma_0$ satisfies the idempotence invariant, an `SV` step (or `LF` step) on an equation may eliminate the last occurrence of a fresh variable $H$ from $P_1$ (for instance when $P_0$ consists of a single equation, so $P_1 = \emptyset$). This breaks the proof's asserted equalities $\{H\} = \mathrm{fv}(P_1) \setminus \mathrm{fv}(P_0)$ (line 651) and $\mathrm{fv}(P_1) \setminus \mathrm{fv}(P_0) = \mathrm{fv}(\mathrm{ran}(\vartheta))$ (line 705), because $\mathrm{fv}(P_1) \setminus \mathrm{fv}(P_0) = \emptyset$ while $H$ is newly introduced in $\sigma_1$.
  - **Witness (`lemma2_dom_empty_prob_witness` in [`Papers/arxiv_2507_13208/Lemma2Counterexamples.lean`](Papers/arxiv_2507_13208/Lemma2Counterexamples.lean))**: Let $P_0 = \{F_0 \simeq^? F_0\}$, `used` $= \{F_0, X_0\}$, and **idempotent** $\tau = \{F_0 \mapsto X_0\}$ ($X_0 \neq F_0$). Deterministic `StepSU.sv` yields $P_1 = \emptyset$ with fresh $H \in \mathrm{used}_1 \setminus \mathrm{used}$, so $\mathrm{fv}(P_1) \setminus \mathrm{fv}(P_0) = \emptyset$ (refuting the proof's equality $\{H\} = \mathrm{fv}(P_1) \setminus \mathrm{fv}(P_0)$). While $\varphi' = \varepsilon$ satisfies the four literal bullets of Lemma 2 on the narrower scope $\mathrm{dom}(\varphi'\tau) = \{F_0\}$, any $\varphi'$ supported on $\mathrm{fv}(P_1) \setminus \mathrm{fv}(P_0) = \emptyset$ must equal `idSubst`, which fails the strengthened $\mathrm{used}_1$-scope generality invariant $\sigma_1 \precsim_{\mathcal{R},\mu}^{\mathrm{used}_1} \varphi'\tau$ (since $\sigma_1(F_0) = H = \sigma_1(H)$, whereas $(\varphi'\tau)(F_0) = X_0 \neq H = (\varphi'\tau)(H)$). The repaired witness $\varphi_1 = \{H \mapsto X_0\}$ supported on $\mathrm{used}_1 \setminus \mathrm{used}$ satisfies all conclusions on $\mathrm{used}_1$.
- **Discrepancy 3(c) — Omitted idempotence invariant on $\sigma_0$ (lines 692, 745)**:
  - Lines 692 and 745 of the proof of Lemma 2 require $\sigma_0$ to be idempotent (`fv(ran(σ₀)) ∩ dom(σ₀) = ∅`); we formalize this as `StepSUIdemInv`. Moreover, the variable restriction in the step-level generality conclusion must cover `used₁` (the accumulated variable set) rather than $\mathrm{dom}(\varphi_1 \tau)$.
- **Discrepancy 3(d) — Theorem 4 generality scope $\mathrm{dom}(\tau)$ vs. $\mathrm{fv}(t, s)$ (lines 754, 780)**:
  - Literal Theorem 4 asserts $\sigma \precsim_{\mathcal{R},\mu}^{\mathrm{dom}(\tau)} \tau$ for any unifier $\tau$, arguing in line 780 that the fresh variables introduced during `hopsu` satisfy $\mathrm{dom}(\varphi_1 \cdots \varphi_n) \cap \mathrm{dom}(\tau) = \emptyset$. However, an arbitrary finite-support unifier $\tau$ may already bind a fresh variable $H \notin \mathrm{fv}(t) \cup \mathrm{fv}(s)$ picked by `hopsu`. On `eq = (F ≃^? G)`, deterministic `VE2` sets $\sigma(F) = \sigma(G) = H$ while leaving $\sigma(H) = H$. Any substitution $\psi$ witnessing $\sigma \precsim_{\mathcal{R},\mu}^{\mathrm{dom}(\tau)} \tau$ must simultaneously satisfy $\psi(H) \simeq_{\mathcal{R},\mu} \tau(F)$ and $\psi(H) \simeq_{\mathcal{R},\mu} \tau(H)$, which is impossible when $\mathcal{R}(\tau(F), \tau(H)) < \mu$.
  - **Counterexample (`thm4_dom_tau_counterexample` in [`Papers/arxiv_2507_13208/Completeness.lean`](Papers/arxiv_2507_13208/Completeness.lean))**: Under all standing assumptions of the paper on `(cexSig, cexRel)` (`Infinite`/`Countable` constants and variables, non-empty base types, infinitely many variables per simple type, `IsAlphabetFuzzyRel`, `IsSimilarityRel TNorm.godel`), for `eq = (F ≃^? G)` and any $0 < \mu \le 1$, `hopsu` returns `.running [] σ 1 used` with fresh variable $H \notin \{F, G\}$ and $\sigma(F) = H = \sigma(H)$, whereas $\tau = \{F \mapsto a, G \mapsto a, H \mapsto c\}$ ($\mathrm{dom}(\tau) = \{F, G, H\}$, $\mathcal{R}_A(a, c) = 0$) is a finite-support well-typed unifier of degree $1 \ge \mu$ with `¬ MoreGeneral cexSig TNorm.godel cexRel μ dom_τ σ τ`.
- **Sharp repairs**:
  - `stepsu_complete_idem` ([`Papers/arxiv_2507_13208/CompletenessStep.lean`](Papers/arxiv_2507_13208/CompletenessStep.lean)) proves the repaired step-level statement under explicit idempotence of $\tau$ and `StepSUIdemInv`, replacing $\mathrm{fv}(P_1) \setminus \mathrm{fv}(P_0)$ by $\mathrm{used}_1 \setminus \mathrm{used}$ and restricting generality on `used₁`.
  - `stepsu_complete_step` ([`Papers/arxiv_2507_13208/CompletenessStep.lean`](Papers/arxiv_2507_13208/CompletenessStep.lean)) proves an unconditional single-step completeness invariant without idempotence of $\tau$, yielding **Theorem 4** unconditionally on $\mathrm{fv}(eq)$ (`hopsu_complete`, `hopsu_isMGU`, `hopsu_degree_maximal` in [`Papers/arxiv_2507_13208/Completeness.lean`](Papers/arxiv_2507_13208/Completeness.lean), matching Definition 4's $\mathrm{fv}(P)$ scope in `IsMGU`), together with the conditional $\mathrm{dom}(\tau)$ corollary `hopsu_complete_of_dom_subset_fv` when $\mathrm{dom}(\tau) \subseteq \mathrm{fv}(eq)$.

---

### 4. Section 4 Product T-Norm Example Degree Typo

- **Source location**: `TR-DK-Fuzzy-hopu.tex`, Section 4 (Discussion), line 817.
- **Published statement**: On $f(X, X, X) \simeq_{\mathcal{R},\mu}^? f(a, b, b)$ with $\mathcal{R}_A(a, b) = 0.5$ under the product T-norm $s_1 \land s_2 = s_1 \cdot s_2$, line 805 correctly computes that $\{X \mapsto b\}$ is a unifier of degree $0.5$. However, line 817 states that at $\mu = 0.1$, $\{X \mapsto a\}$ achieves degree $0.25$ while $\{X \mapsto b\}$ has *"a better degree 0.3"*.
- **Discrepancy**: The actual unification degree of $\{X \mapsto b\}$ on $f(X, X, X) \simeq^? f(a, b, b)$ is $\mathcal{R}_A(b, a) \cdot \mathcal{R}_A(b, b) \cdot \mathcal{R}_A(b, b) = 0.5 \cdot 1 \cdot 1 = 0.5$, not $0.3$.
- **Formalization verification (`sec4_prod_substB_isUnifier_03` and `sec4_prod_hopsu_01_suboptimal` in [`Papers/arxiv_2507_13208/DiscussionExamples.lean`](Papers/arxiv_2507_13208/DiscussionExamples.lean))**: Both the multiset and list derivations at $\mu = 0.1$ compute $\{X \mapsto a\}$ with degree $1/4$ (`quarterUnitInterval`), while `sec4ProdSubstB = {X ↦ b}` is verified to be a $(\mathcal{R}, 0.1)$-unifier (and $(\mathcal{R}, 0.3)$-unifier) with degree $1/2$ (`halfUnitInterval`), strictly exceeding $1/4$ and unequal to $3/10$.
