# Verifiability and Privacy in Federated Learning through Context-Hiding Multi-Key Homomorphic Authenticators

Lean 4 formalization of the cryptographic primitives, four-phase verifiable federated aggregation
protocol, security analysis, and communication complexity claims in `arXiv:2509.05162`, proved
entirely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero
`sorry`s.

## Source & Attribution

- **Title**: *Verifiability and Privacy in Federated Learning through Context-Hiding Multi-Key Homomorphic Authenticators*
- **Author(s)**: Simone Bottoni, Giulio Zizzo, Stefano Braghin, Alberto Trombetta
- **Copyright**: Copyright © 2025 Simone Bottoni, Giulio Zizzo, Stefano Braghin, Alberto Trombetta (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2509.05162 (`arXiv:2509.05162`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This package formalizes all mathematical constructions, correctness claims, security reductions,
and analytical communication-overhead claims in Sections 3, 4, and 5.3 of `arXiv:2509.05162`,
together with a concrete prime-order bilinear pairing instantiation of the 3-component
authenticator `σ = (Λ, R, S)` and an unconditional intended-domain non-vacuity witness.
Empirical ML accuracy benchmarks and Rust/BLS12-381 wall-clock timing measurements in Sections
5.1–5.2 (Table 1 and Figures 2–4) are experimental evaluations outside the scope of formal proof.
As detailed in [Formalization Notes](#formalization-notes), literal Algorithm 1's transmission of
individual unmasked-column authenticators admits a passive distinguishing attack against a
semi-honest aggregator; we formalize both the counterexample and the repaired masked-column
authentication protocol satisfying all claimed privacy and verifiability guarantees.

## Modules

- [SecureAggregation.lean](Papers/arxiv_2509_05162/SecureAggregation.lean): Section 3.1 pairwise masking-based secure
  aggregation (`Mask`, `Unmask`), algebraic zero-sum mask cancellation, exact affine-hyperplane
  simulation, collusion resilience against arbitrary coalitions `C ⊆ S`, and computational PRG
  privacy via hybrid argument over `Cslib.Crypto.PRG.Generator`.
- [HomomorphicAuthenticator.lean](Papers/arxiv_2509_05162/HomomorphicAuthenticator.lean): Section 3.2 Context-Hiding
  Identity-Based Multi-Key Linearly Homomorphic Authenticators (`MKHomAuth`) and a concrete
  prime-order bilinear pairing instantiation (`bilinearMKHomAuth`) with constant-size 3-component
  authenticators `σ = (Λ, R, S)`.
- [Protocol.lean](Papers/arxiv_2509_05162/Protocol.lean): Section 4.1 four-phase protocol (Algorithm 1, Equations
  (1)–(12)), end-to-end honest-execution and repaired-execution averaging correctness, rejection
  on failing columns, and Section 5.3 communication overhead analysis.
- [Security.lean](Papers/arxiv_2509_05162/Security.lean): Section 4.2 malicious-aggregator reductions, concrete attack
  detection bounds (additive perturbation, replacement, unauthorized signer injection, and client
  omission), Phase-2 broadcast context-hiding, the semi-honest distinguishing counterexample and
  repaired Phase-1 privacy proofs, and the unconditional joint non-vacuity witness.

## Source Correspondence

| Source Reference (`main.tex`) | Formalized Declaration(s) in `Papers.arxiv_2509_05162` |
| :--- | :--- |
| §3.1 `Mask` / `Unmask` (`main.tex:148-149`) | `pairwiseMask`, `maskUpdate`, `unmaskAggregate`, `maskMatrix`, `unmaskMatrix` |
| §3.1 Zero-sum cancellation & recovery (`main.tex:149`) | `sum_pairwiseMask_eq_zero`, `unmaskAggregate_maskUpdate`, `unmaskMatrix_maskMatrix` |
| §3.1, §4.2.1 Masking privacy & collusion (`main.tex:141-149,347,359`) | `idealMaskedView_eq_simMaskView`, `idealMaskedView_eq_of_sum_eq`, `idealMaskedView_posterior_eq_prior`, `idealMaskedView_collusion_indist`, `prgMaskedView_advantage_le_sim`, `prgMaskedView_indist_of_sum_eq` |
| §3.2 MK-LHA interface & `σ = (Λ, R, S)` (`main.tex:154-178`) | `MKHomAuth`, `BilinearPairing`, `zmodBilinearPairing`, `BilinearSig`, `bilinearMKHomAuth` |
| §3.2 Homomorphic correctness & context-hiding (`main.tex:161-177`) | `bilinearMKHomAuth_homomorphicCorrect`, `bilinearMKHomAuth_perfectContextHiding`, `bilinearMKHomAuth_evalAuthDist_eq_sim` |
| §4.1 Algorithm 1 Phases 0–3 & Eqs. (1)–(12) (`main.tex:193-338`) | `aggregatorUnmask`, `aggregatorEval`, `verifyColumn`, `verifyAllColumns`, `clientFinalize`, `honestExecution_verifyAll_eq_true`, `honestExecution_finalize_eq_average`, `clientFinalize_eq_none_of_column_reject` |
| §4.2.2 Malicious aggregator verifiability (`main.tex:349-359`) | `vflMaliciousGame_le_multiColForgery`, `vflMalicious_soundness_of_unforgeable`, `vflRepairedMalicious_soundness_of_unforgeable` |
| §4.2.2 Additive, replacement, injection & omission attacks (`main.tex:94,352-355`) | `bilinearMKHomAuth_tamper_prob`, `bilinear_additiveTamper_prob`, `bilinear_replacementTamper_prob`, `bilinear_unauthorizedInjection_prob`, `bilinear_clientOmission_prob` |
| §3.2, §4.2 Phase-2 broadcast context-hiding (`main.tex:165,175,237`) | `phase2Broadcast_perfectContextHiding`, `phase2Broadcast_statisticallyClose` |
| §4.2.1 Semi-honest privacy counterexample & repair (`main.tex:216,307,346-348`) | `literalPhase1_semiHonest_advantage_ge`, `literalProtocol_semiHonest_counterexample`, `literalProtocol_semiHonest_counterexample_mod7`, `repairedExecution_finalize_eq_average`, `repairedPhase1_perfect_semiHonest_privacy`, `repairedPhase1_collusion_privacy`, `repairedPhase1_prg_semiHonest_privacy` |
| §5.3 Communication overhead & Table 2 (`main.tex:447-472`) | `clientToServerAuthCount`, `serverToClientAuthCount`, `elementwiseAuthBytes_eq_mul_clientAuthBytes`, `clientAuthBytes_le_elementwiseAuthBytes`, `bilinear_total_auth_group_elements` |
| Intended-domain joint non-vacuity witness | `joint_nonvacuity_bilinear_vfl` |

## Formalization Notes

1. **Semi-honest aggregator privacy under unmasked column authentication (`main.tex:216,307,346-348`, `arXiv:2509.05162`)**:
   In Algorithm 1 Phase 1 (`main.tex:216,307`), each client `k` masks its matrix update to obtain
   `c_{i,j}^{(k)}` and computes column authenticators `σ_j^{(k)} = Auth(sk_k, x_j^{(k)})` on the
   *unmasked* columns `x_j^{(k)}`, sending both `{c_{i,j}^{(k)}}` and `{σ_j^{(k)}}` to the
   aggregator while `{vk_k}` is published on the bulletin board (`main.tex:201,278`). Although the
   masked updates `{c_{i,j}^{(k)}}` alone reveal nothing beyond `∑_{k ∈ S} X^{(k)}`
   (`Papers.arxiv_2509_05162.idealMaskedView_eq_simMaskView`), any publicly verifiable MK-LHA
   scheme satisfying singleton verification correctness and `ε`-singleton soundness allows a
   passive semi-honest aggregator to test candidate individual updates via
   `Ver({vk_k}, x_cand, σ_j^{(k)})`.
   - **Formal counterexample**: `Papers.arxiv_2509_05162.literalPhase1_semiHonest_advantage_ge`
     proves that this passive distinguisher achieves advantage at least `1 - ε` between any two
     equal-sum profiles differing on a client column. Instantiated on `bilinearMKHomAuth` over
     `ZMod p` with `d = 2`, `m = 2`, and `S = {0, 1, 2}`
     (`Papers.arxiv_2509_05162.literalProtocol_semiHonest_counterexample`), the masked updates
     have zero distinguishing advantage while the full literal Phase-1 view has distinguishing
     advantage at least `1 - 1 / p` (specifically `≥ 6 / 7` at `p = 7` in
     `Papers.arxiv_2509_05162.literalProtocol_semiHonest_counterexample_mod7`).
   - **Clarified repair**: Because pairwise masks cancel column-wise
     (`Papers.arxiv_2509_05162.sum_subtype_matrixCol_maskMatrix`), having each client
     authenticate its *masked* column `σ_j^{(k)} = Auth(sk_k, c_j^{(k)})` leaves Phase 2 and
     Phase 3 completely unchanged—preserving exact verification against the unmasked aggregate and
     exact federated averaging (`Papers.arxiv_2509_05162.repairedExecution_finalize_eq_average`)
     as well as malicious-aggregator soundness
     (`Papers.arxiv_2509_05162.vflRepairedMalicious_soundness_of_unforgeable`)—while achieving
     full Phase-1 semi-honest privacy (`Papers.arxiv_2509_05162.repairedPhase1_perfect_semiHonest_privacy`),
     collusion resilience (`Papers.arxiv_2509_05162.repairedPhase1_collusion_privacy`), and
     PRG-based computational privacy (`Papers.arxiv_2509_05162.repairedPhase1_prg_semiHonest_privacy`).
2. **Algebraic domain and index conventions (`main.tex:148,290,372`)**:
   Section 3.1 writes `v > i` for the upper summation index of client `u`'s mask (`main.tex:148`),
   which is formalized as `v > u` in agreement with the cancellation argument in `main.tex:149`.
   Algebraic correctness and averaging are formalized over general `[AddCommGroup]` /
   `[DivisionRing]` carriers (covering both `ℝ` and prime fields `ZMod p`), while probabilistic
   masking and bilinear instantiation operate over finite additive groups / `ZMod p` matching the
   fixed-precision integer/field encoding described in Section 5.1 (`main.tex:367,372`).
