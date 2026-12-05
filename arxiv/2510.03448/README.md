# Cooling Under Convexity: An Inventory Control Perspective on Industrial Refrigeration (`arXiv:2510.03448v1`)

Lean 4 (`v4.36.0`) formalization of the inventory-control framework, algorithms, and
performance bounds from Vade Shah, Yohan John, Ethan Freifeld, Lily Y. Chen, and Jason R. Marden,
*Cooling Under Convexity: An Inventory Control Perspective on Industrial Refrigeration*
(`arXiv:2510.03448v1`). Under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`),
this package proves all sound theoretical definitions, algorithms, and results from Sections II–VI
and Appendices A–D, formally refutes literal Theorem 3 (paired with Algorithm 2) via
`Papers.arxiv_2510_03448.theorem3_as_stated_false` and
`Papers.arxiv_2510_03448.theorem3_as_stated_false_of_isOptimal` as well as the intermediate
Appendix C lower bound (`acc_draft.tex:733`) via
`Papers.arxiv_2510_03448.appC_refutes_intermediate_lower_bound`, and establishes repaired forms
of Theorem 3 alongside an unconditional proof of Theorem 2.

## Source & Attribution

- **Title**: Cooling Under Convexity: An Inventory Control Perspective on Industrial Refrigeration
- **Authors**: Vade Shah, Yohan John, Ethan Freifeld, Lily Y. Chen, and Jason R. Marden
- **Copyright**: Copyright © 2025 Vade Shah, Yohan John, Ethan Freifeld, Lily Y. Chen, and
  Jason R. Marden (retained by the authors under the source license)
- **Source**: [https://arxiv.org/abs/2510.03448](https://arxiv.org/abs/2510.03448) (`arXiv:2510.03448v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`),
  [https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/)
  (legal code: [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Disclaimer of Warranties**: The source work and this adapted formalization are provided
  without warranties (see Section 5 of CC BY 4.0 at
  [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Modifications / Adaptation Notice**: These Lean 4 modules and `README.md` are an AI-generated
  formalization adapted from the source preprint `arXiv:2510.03448v1`, translating the
  definitions, algorithms, theorems, and proofs into Lean 4. No endorsement by or affiliation with
  the original authors or copyright holders is implied.

## Refuted Key Results

- **Theorem 3 (`acc_draft.tex:536–547`, `arXiv:2510.03448v1`) paired with Algorithm 2 (`acc_draft.tex:507–519`)**: Literal Theorem 3 claims
  $$J_{\bm{\pi}^{\textup{h}}}(0) - J_{\bm{\pi}^*}(0) \leq \frac{L}{2}\left(S_u + \sum_{k=0}^{N-2} \sigma_k^2\right)$$
  where $\bm{\pi}^{\textup{h}}$ is Algorithm 2 (`lshPolicy`) and $S_u = \sum_{k=0}^{N-1} (u_k - M)^2$ is the spread of the full-horizon profile $\bm{u} = \textsc{LoadShift}(\bm{\mu}, \Delta, 0)$ (`loadShiftSpread`). Under all standing and theorem hypotheses (Assumptions 1–2 and $G''(x) \leq L$), this literal pairing is refuted by `Papers.arxiv_2510_03448.lshPolicy_refutes_theorem3_with_loadShiftSpread`, `Papers.arxiv_2510_03448.theorem3_as_stated_false`, and `Papers.arxiv_2510_03448.theorem3_as_stated_false_of_isOptimal` in `Papers/arxiv_2510_03448/Counterexamples.lean` (with standing-hypothesis optimality and non-vacuity witnesses `Papers.arxiv_2510_03448.thm3MismatchOptimalPolicy_isOptimal`, `Papers.arxiv_2510_03448.thm2_nontrivial_witness`, and `Papers.arxiv_2510_03448.thm3_repaired_nontrivial_witness`).
- **Intermediate Appendix C lower bound (`acc_draft.tex:733`, `arXiv:2510.03448v1`)**: The intermediate inequality $J_{\bm{\pi}^*}(0) \geq N\,\mathbb{E}\!\left[G\!\left(\frac{\mu_0 + \Delta + \sum_{k=1}^{N-1} w_k}{N}\right)\right]$ is refuted by `Papers.arxiv_2510_03448.appC_refutes_intermediate_lower_bound` in `Papers/arxiv_2510_03448/Counterexamples.lean` (with optimality witness `Papers.arxiv_2510_03448.appCOptimalPolicy_isOptimal`), while the target bound $J^*(0) \geq N G(M)$ (`acc_draft.tex:734`) is proved unconditionally in `Papers.arxiv_2510_03448.feasiblePolicy_expectedCost_ge` and `Papers.arxiv_2510_03448.optimalExpectedCost_ge`.

**Downstream status:** All downstream results in the paper are proved unconditionally without relying on the refuted pairing: Theorem 2 is proved in `Papers.arxiv_2510_03448.myopicPolicy_suboptimality_ge` via the full-horizon load-shifting upper bound `Papers.arxiv_2510_03448.lshFullPolicy_expectedCost_le`, and repaired forms of Theorem 3 are proved in `Papers/arxiv_2510_03448/Stochastic.lean`.

## Formalization Notes

1. **Theorem 3 (Section V-C) and Algorithm 2 spread mismatch (`acc_draft.tex:512`, `acc_draft.tex:536–547`, `acc_draft.tex:723–740`, `acc_draft.tex:748`, `arXiv:2510.03448v1`)**:
   - **Observation**: Theorem 3 (`acc_draft.tex:536`) states $J_{\bm{\pi}^{\textup{h}}}(0) - J_{\bm{\pi}^*}(0) \leq \frac{L}{2}\left(S_u + \sum_{k=0}^{N-2} \sigma_k^2\right)$ where $\bm{u} = \textsc{LoadShift}(\bm{\mu}, \Delta, 0)$ and $S_u = \sum_{k=0}^{N-1} (u_k - M)^2$. However, Algorithm 2 (`acc_draft.tex:512`) sets $x'_0 = \mu_0 + \Delta$ and $\bm{u}_{1:N-1} = \textsc{LoadShift}(\bm{\mu}_{1:N-1}, 0, 0)$. Whenever $\mu_0 + \Delta$ is strictly smaller than the first batch average of $\bm{\mu}_{1:N-1}$, Algorithm 2's profile differs from $\textsc{LoadShift}(\bm{\mu}, \Delta, 0)$, can have strictly larger spread, and can violate the bound written with $S_u$. Likewise, Appendix D (`acc_draft.tex:748`) invokes the heuristic upper bound to upper-bound $J_{\bm{\pi}^*}(0)$, which requires the full-horizon profile $\textsc{LoadShift}(\bm{\mu}, \Delta, 0)$ rather than Algorithm 2.
   - **Counterexample**: Formalized in `Papers.arxiv_2510_03448.lshPolicy_refutes_theorem3_with_loadShiftSpread`, `Papers.arxiv_2510_03448.theorem3_as_stated_false`, and `Papers.arxiv_2510_03448.theorem3_as_stated_false_of_isOptimal` (`Papers/arxiv_2510_03448/Counterexamples.lean`) for $N = 2$, $G(x) = x^2$ ($l = L = 2$), deterministic demands $\bm{\mu} = (2, 4)$, $\Delta = 0$ ($\sigma_0^2 = 0$), satisfying all standing assumptions: $\textsc{LoadShift}(\bm{\mu}, 0, 0) = (3, 3)$ gives $S_u = 0$ and optimal cost $18$, whereas Algorithm 2 outputs $(2, 4)$ with cost $20$, so $J_{\bm{\pi}^{\textup{h}}}(0) - J^*(0) = 2 > 0 = \frac{L}{2}(S_u + \sigma_0^2)$.
   - **Repaired statements (`Papers/arxiv_2510_03448/Stochastic.lean`)**:
     - `Papers.arxiv_2510_03448.lshFullPolicy_suboptimality_le` (and `lshFullPolicy_suboptimality_le_of_isOptimal`) proves the exact Theorem 3 bound unconditionally against `optimalExpectedCost G D 0` for the full-horizon heuristic `lshFullPolicy` tracking $\bm{u} = \textsc{LoadShift}(\bm{\mu}, \Delta, 0)$, and `Papers.arxiv_2510_03448.myopicPolicy_suboptimality_ge` uses `lshFullPolicy` to prove Theorem 2 unconditionally.
     - `Papers.arxiv_2510_03448.lshPolicy_suboptimality_le_ownSpread` proves the unconditional bound for Algorithm 2 using its own batch spread $S_{\mathrm{lsh}} = \sum_{k=0}^{N-1} (u_k^{\mathrm{lsh}} - M)^2$ (`lshSpread`), while `Papers.arxiv_2510_03448.lshPolicy_suboptimality_le_of_batch_eq` and `Papers.arxiv_2510_03448.lshPolicy_suboptimality_le_of_head_ge` prove the bound with $S_u$ whenever `lshBatch D.mean D.delta = loadShift D.mean D.delta 0` (which holds whenever $\textsc{LoadShift}(\bm{\mu}_{1:N-1}, 0, 0)_0 \leq \mu_0 + \Delta$, proved in `Papers.arxiv_2510_03448.lshBatch_eq_loadShift_of_le`).

2. **Appendix C (`acc_draft.tex:727–735`) intermediate lower bound on $J_{\bm{\pi}^*}(0)$ (`acc_draft.tex:733`, `arXiv:2510.03448v1`)**:
   - **Observation**: Appendix C writes that any optimal policy must order at least $\sum_{k=1}^{N-1} w_k$ across periods $1, \dots, N - 1$ for every realization, deducing $J_{\bm{\pi}^*}(0) \geq N\,\mathbb{E}\!\left[G\!\left(\frac{\mu_0 + \Delta + \sum_{k=1}^{N-1} w_k}{N}\right)\right]$ (`acc_draft.tex:733`) before applying Jensen's inequality to obtain $J_{\bm{\pi}^*}(0) \geq N G(M)$ (`acc_draft.tex:734`). Because an optimal policy may build buffer inventory during periods $0, \dots, N - 2$ and draw it down when $w_{N-1} < \mu_{N-1} + \Delta$, the intermediate inequality at `acc_draft.tex:733` need not hold.
   - **Counterexample**: Formalized in `Papers.arxiv_2510_03448.appC_refutes_intermediate_lower_bound` (`Papers/arxiv_2510_03448/Counterexamples.lean`) for $N = 2$, $G(x) = x^2$, $\bm{\mu} = (3, 10)$, $\Delta = 2$, $w_0 = 3$ deterministic, and $w_1 \in \{8, 12\}$ uniform (satisfying $\mu_k - \Delta \geq 1 > 0$): the optimal policy `appCOptimalPolicy` (ordering $15/2$ in both periods on both realizations) achieves $J^*(0) = \frac{225}{2} < \frac{229}{2} = 2\,\mathbb{E}\!\left[\left(\frac{5 + w_1}{2}\right)^2\right]$.
   - **Repaired proof (`Papers/arxiv_2510_03448/Stochastic.lean`)**: `Papers.arxiv_2510_03448.feasiblePolicy_expectedCost_ge` and `Papers.arxiv_2510_03448.optimalExpectedCost_ge` prove the target inequality $J^*(0) \geq N G(M)$ unconditionally via non-anticipativity against the worst-case final-period demand $w_{N-1} = \mu_{N-1} + \Delta$, yielding $\sum_{k=0}^{N-1} u_k(w) \geq \mu_{N-1} + \Delta + \sum_{k=0}^{N-2} w_k$ pointwise on the support box.

3. **Algorithm 1 (`acc_draft.tex:372,375`, `arXiv:2510.03448v1`) index range and offset**:
   - Line 4 of Algorithm 1 (`acc_draft.tex:372`) prints $j \in \{1, \dots, N - k + 1\}$ in $0$-indexed notation (where $j = N - k + 1$ would reach index $N$), whereas the valid $0$-indexed batch lengths are $j \in \{1, \dots, N - k\}$ (`validEnds N k = Finset.Icc (k + 1) N` in `Papers/arxiv_2510_03448/Deterministic.lean`). Line 7 (`acc_draft.tex:375`) omits the initial-buffer offset $-x$ present in line 4; for $x = 0$ (Theorems 1–3) both expressions coincide, while deducting $x$ in `blockAvg` matches line 4 when $x > 0$ in Algorithm 3 (`rhhPolicy`, preserving `myopicPolicy_act_le_rhhOrder` and `rhhPolicy_feasible`).

## Mathematical Scope

This formalization establishes under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`) all sound theoretical definitions, algorithms, and theorems from Sections II–VI and
Appendices A–D of `arXiv:2510.03448v1`, together with formal refutations of the literal Theorem 3
spread mismatch and the intermediate Appendix C inequality, and repaired forms of Theorem 3.
Empirical simulation experiments and industrial facility data analysis in Section VI (Figures 3–4)
are outside the scope of the formalization.

- **Thermodynamic & Inventory Model (`Papers/arxiv_2510_03448/Defs.lean`)**:
  - Normalized work-heat map `Papers.arxiv_2510_03448.workOfHeat` ($G = W \circ H^{-1}$), buffer
    dynamics `Papers.arxiv_2510_03448.buffer`, deterministic feasibility
    `Papers.arxiv_2510_03448.IsFeasibleOrder`, and objective
    `Papers.arxiv_2510_03448.totalOrderCost`.
  - Standing Assumption 1 (`Papers.arxiv_2510_03448.IsConvexOrderCost`: strictly convex and
    monotone on $[0, \infty)$ with $G(0) = 0$, from which strict monotonicity and nonnegativity
    follow) and Assumption 2 (`Papers.arxiv_2510_03448.DemandModel`: measurable bounded demands
    $w_k \in [\mu_k - \Delta, \mu_k + \Delta]$ with $\Delta \geq 0$ and $\mu_k - \Delta > 0$,
    covariance matrix `covMatrix`, and variances `var`).
  - Measurable state-feedback policies `Papers.arxiv_2510_03448.Policy`, closed-loop dynamics
    `Policy.state` and `Policy.order`, expected cost `Policy.expectedCost`, optimal expected cost
    `Papers.arxiv_2510_03448.optimalExpectedCost`, policy optimality `Policy.IsOptimal`, and the
    myopic policy `Papers.arxiv_2510_03448.myopicPolicy`.
- **Deterministic Optimal Load Shifting (`Papers/arxiv_2510_03448/Deterministic.lean`,
  `Papers/arxiv_2510_03448/DeterministicOptimality.lean`)**:
  - Algorithm 1 (`Papers.arxiv_2510_03448.loadShift`), greedy batch selection, and **Theorem 1**
    (`Papers.arxiv_2510_03448.loadShift_optimal`, `Papers.arxiv_2510_03448.loadShift_antitone`,
    `Papers.arxiv_2510_03448.eq_loadShift_of_optimal`,
    `Papers.arxiv_2510_03448.deterministic_optimal`): feasibility, unique global optimality over
    all feasible deterministic profiles, and non-increasing monotonicity.
- **Stochastic Policies & Closed-Form Costs (`Papers/arxiv_2510_03448/Policies.lean`)**:
  - Appendix A (`Papers.arxiv_2510_03448.myopicPolicy_feasible`,
    `Papers.arxiv_2510_03448.myopicPolicy_expectedCost_eq`, Eq. `(11)`).
  - Target-tracking framework and Appendix B (`Papers.arxiv_2510_03448.targetLevels`,
    `Papers.arxiv_2510_03448.targetTrackingPolicy`,
    `Papers.arxiv_2510_03448.targetTrackingPolicy_feasible`,
    `Papers.arxiv_2510_03448.targetTrackingPolicy_expectedCost_eq`, Eq. `(12)`).
  - Algorithm 2 (`Papers.arxiv_2510_03448.lshBatch`, `Papers.arxiv_2510_03448.lshPolicy`) and
    the full-horizon variant (`Papers.arxiv_2510_03448.lshFullPolicy`) tracking
    $\textsc{LoadShift}(\bm{\mu}, \Delta, 0)$.
  - Algorithm 3 (`Papers.arxiv_2510_03448.rhhOrder`, `Papers.arxiv_2510_03448.rhhPolicy`,
    measurability via continuity, and `Papers.arxiv_2510_03448.rhhPolicy_feasible`).
- **Second-Order Taylor & Suboptimality Performance Bounds
  (`Papers/arxiv_2510_03448/QuadraticBounds.lean`, `Papers/arxiv_2510_03448/Stochastic.lean`)**:
  - Second-order quadratic Taylor bounds from $l \leq G''(x) \leq L$
    (`Papers.arxiv_2510_03448.quadratic_upper_bound_of_deriv2_le`,
    `Papers.arxiv_2510_03448.quadratic_lower_bound_of_deriv2_ge`).
  - **Theorem 2** (`Papers.arxiv_2510_03448.myopicPolicy_suboptimality_ge`, plus
    `myopicPolicy_suboptimality_ge_of_isOptimal`): unconditional lower bound on
    $J_{\bm{\pi}^{\textup{my}}}(0) - J^*(0)$.
  - Non-anticipativity Jensen lower bound (`Papers.arxiv_2510_03448.feasiblePolicy_expectedCost_ge`,
    `Papers.arxiv_2510_03448.optimalExpectedCost_ge`): $J^*(0) \geq N G(M)$ for all admissible
    feasible state-feedback policies.
  - Repaired **Theorem 3** bounds (`Papers.arxiv_2510_03448.lshFullPolicy_suboptimality_le`,
    `Papers.arxiv_2510_03448.lshPolicy_suboptimality_le_ownSpread`,
    `Papers.arxiv_2510_03448.lshPolicy_suboptimality_le_of_batch_eq`,
    `Papers.arxiv_2510_03448.lshPolicy_suboptimality_le_of_head_ge`, plus `.of_isOptimal`
    corollaries): unconditional suboptimality upper bounds against $J^*(0)$.
- **Counterexamples & Non-Vacuity Witnesses (`Papers/arxiv_2510_03448/Counterexamples.lean`)**:
  - Concrete intended-domain witnesses satisfying Assumptions 1–2 (`sqCost_isConvexOrderCost`,
    `thm1_nontrivial_witness`, `thm2WitnessOptimalPolicy_isOptimal`, `thm2_nontrivial_witness`,
    `thm3_repaired_nontrivial_witness`) and compiling counterexamples refuting the literal
    Theorem 3 spread mismatch with Algorithm 2 (`lshPolicy_refutes_theorem3_with_loadShiftSpread`,
    `theorem3_as_stated_false`, `theorem3_as_stated_false_of_isOptimal`) and the intermediate
    Appendix C inequality (`appC_refutes_intermediate_lower_bound`).

## Section-to-Module Mapping

| Compiled Source Section (`acc_draft.tex`) | Lean Module | Key Declarations |
| :--- | :--- | :--- |
| Section II (Eqs. (1)–(2)) | [Defs.lean](Papers/arxiv_2510_03448/Defs.lean) | `workOfHeat`, `buffer`, `IsFeasibleOrder`, `totalOrderCost` |
| Section III (Assumptions 1–2, Eq. (4)) | [Defs.lean](Papers/arxiv_2510_03448/Defs.lean) | `IsConvexOrderCost`, `DemandModel`, `Policy`, `Policy.expectedCost`, `optimalExpectedCost`, `myopicPolicy` |
| Section IV-B, Algorithm 1, Theorem 1 | [Deterministic.lean](Papers/arxiv_2510_03448/Deterministic.lean), [DeterministicOptimality.lean](Papers/arxiv_2510_03448/DeterministicOptimality.lean) | `loadShift`, `loadShift_feasible`, `loadShift_antitone`, `loadShift_optimal`, `eq_loadShift_of_optimal`, `deterministic_optimal` |
| Appendix A (Eq. (11)), Appendix B (Eq. (12)), Algorithm 2, Algorithm 3 | [Policies.lean](Papers/arxiv_2510_03448/Policies.lean) | `myopicPolicy_expectedCost_eq`, `targetTrackingPolicy`, `lshBatch`, `lshPolicy`, `lshFullPolicy`, `rhhPolicy`, `rhhPolicy_feasible` |
| Section V-B, Theorem 2, Appendix D & Section V-C, Theorem 3, Appendix C | [QuadraticBounds.lean](Papers/arxiv_2510_03448/QuadraticBounds.lean), [Stochastic.lean](Papers/arxiv_2510_03448/Stochastic.lean) | `quadratic_upper_bound_of_deriv2_le`, `quadratic_lower_bound_of_deriv2_ge`, `myopicPolicy_suboptimality_ge`, `feasiblePolicy_expectedCost_ge`, `optimalExpectedCost_ge`, `lshFullPolicy_suboptimality_le`, `lshPolicy_suboptimality_le_ownSpread`, `lshPolicy_suboptimality_le_of_head_ge` |
| Discrepancy witnesses & non-vacuity checks | [Counterexamples.lean](Papers/arxiv_2510_03448/Counterexamples.lean) | `lshPolicy_refutes_theorem3_with_loadShiftSpread`, `theorem3_as_stated_false`, `theorem3_as_stated_false_of_isOptimal`, `appC_refutes_intermediate_lower_bound`, `thm1_nontrivial_witness`, `thm2_nontrivial_witness`, `thm3_repaired_nontrivial_witness` |
| Paper umbrella | [arxiv_2510_03448.lean](Papers/arxiv_2510_03448/) | Re-exports all modules |
