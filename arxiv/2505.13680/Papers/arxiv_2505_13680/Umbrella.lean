module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Siddharth Prasad, Maria-Florina Balcan,
   Tuomas Sandholm, "Weakest Bidder Types and New Core-Selecting Combinatorial Auctions",
   arXiv:2505.13680 (v1), https://arxiv.org/abs/2505.13680v1. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2505_13680.AuctionModel
public import Papers.arxiv_2505_13680.ConstraintGeneration
public import Papers.arxiv_2505_13680.CoreConstraintGeneration
public import Papers.arxiv_2505_13680.CorePolytope
public import Papers.arxiv_2505_13680.CoreSelection
public import Papers.arxiv_2505_13680.CoreSlacks
public import Papers.arxiv_2505_13680.CoreTrichotomy
public import Papers.arxiv_2505_13680.DeviationProfiles
public import Papers.arxiv_2505_13680.ExampleCore
public import Papers.arxiv_2505_13680.OptimalIncentives
public import Papers.arxiv_2505_13680.RevenueEquivalence
public import Papers.arxiv_2505_13680.WeakestTypeAuction
public import Papers.arxiv_2505_13680.WinnerDetermination

/-!
# Weakest Bidder Types and New Core-Selecting Combinatorial Auctions (`arXiv:2505.13680v1`)

Root re-export module for the Lean 4 formalization of Siddharth Prasad, Maria-Florina Balcan, and
Tuomas Sandholm, *"Weakest Bidder Types and New Core-Selecting Combinatorial Auctions"*
(`arXiv:2505.13680v1`):

- `Papers.arxiv_2505_13680.AuctionModel`: Section 2 combinatorial auction valuations, XOR bid
  domains $\Gamma(B_1, \ldots, B_n)$, feasible allocations, and efficient welfare $w(\vec{v})$.
- `Papers.arxiv_2505_13680.WeakestTypeAuction`: Section 2 joint and projected type spaces,
  incentive compatibility, individual rationality, Groves / VCG / weakest-type (`wtPayment`)
  mechanisms, and canonical `MechanismDesign` (`QuasilinearVCG`) bridges.
- `Papers.arxiv_2505_13680.CorePolytope`: Section 2 core polytope, upward-closed IR regions,
  minimum-revenue core (`minRevenueCoreAbove`), and `GameTheory.CooperativeGame` / `InCore` bridges.
- `Papers.arxiv_2505_13680.RevenueEquivalence`: Section 3 convex-domain revenue equivalence,
  WT payment optimality, and Theorem 3.1 Part 1 impossibility when
  $\vec{p}^{\mathrm{WT}} \notin \mathsf{Core}(\vec{v})$.
- `Papers.arxiv_2505_13680.CoreSlacks`: Section 3 Theorem 3.1 Part 2 core slacks, explicit
  counterexample to the unamended second clause, sharp coalitional core-slack repair, and
  interpolated Groves attainment.
- `Papers.arxiv_2505_13680.CoreTrichotomy`: Section 1.1 and 3 three-way IC core-selection
  trichotomy, unrestricted core dichotomy (`unrestrictedTypeSpace_core_dichotomy`), and Section 6.1
  footnote box-core line segment theorem.
- `Papers.arxiv_2505_13680.DeviationProfiles`: Section 4 utility and deviation profiles (bridged
  to `GameTheory.playerRegretOn`), Lemma 4.1, and Theorem 4.2 (with boundary tie-breaking
  counterexample and unconditional $\varepsilon$-perturbed identities).
- `Papers.arxiv_2505_13680.OptimalIncentives`: Section 4 `wtFloorPaymentRule`, Theorem 4.3,
  Corollary 4.4 (`coreSelectingPaymentRules`, `IsGlobalCoreSelectingRule`), Pareto efficiency via
  `Multiobjective.IsEfficient`, and Section 6.2 proportional burden impossibility and minimax rules.
- `Papers.arxiv_2505_13680.ExampleCore`: Section 4 Example 4.5 and Figure 1 explicit 3-item,
  10-bidder single-minded auction (`exampleCore_4_5`) comparing VCG-nearest `(14, 14, 13)` and
  WT-nearest `(11, 17, 15)`.
- `Papers.arxiv_2505_13680.WinnerDetermination`: Section 5.1 winner determination IP `(WD-1)`
  and Bikhchandani–Ostroy LP `(WD-2)` / `(WD-2-D)` duality, integrality, and canonical
  `LinearProgramming.StrongDuality` bridge.
- `Papers.arxiv_2505_13680.ConstraintGeneration`: Section 5.2 constrained bundle domains, `(BPS)`
  and `(BO)` weakest-type formulations, separation oracles, finite multi-step constraint
  generation, and finite type-space specialization.
- `Papers.arxiv_2505_13680.CoreSelection`: Section 6 five core-selecting payment rules, Section
  6.2 weighted Euclidean rules, `LP + QP(r)` equivalence via `Optimization.QuadraticProgram`, and
  necessity of the revenue-minimization LP.
- `Papers.arxiv_2505_13680.CoreConstraintGeneration`: Section 6 Day–Sandholm reduced-bid core
  separation oracle (`reducedBidValuations`) and finite `LP + QP(r)` constraint-generation
  termination.
-/

namespace Papers.arxiv_2505_13680

end Papers.arxiv_2505_13680
