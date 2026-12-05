# Achievable DoF Bounds for Cache-Aided Asymmetric MIMO Communications

Lean 4 formalization of `arXiv:2501.10854v3`, verified under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Formalization Notes

All closed-form DoF formulas, Lemmas, and numerical regime separations in `arXiv:2501.10854v3`
hold as stated. During formalization of Section III-C / Appendix A and Appendix B, two statement
clarifications (one implicit channel-genericity hypothesis and one typographical display item) were
noted and addressed:

1. **Implicit generic-channel subspace requirement in Theorem 1 (`DoF.tex`, Section III-C, and `Proof_Theorem_sbpkt_removal_L_D.tex`, Appendix A, Eqs. (25)–(28), `arXiv:2501.10854v3`)**:
   - **Source text**: Theorem 1 (`DoF.tex`) states that the multicast transmission vectors
     $\mathbf{x}_{\mathrm{MC}}(s)$ in Eq. (17) are linearly decodable by each user
     $k \in \mathcal{K}_{\mathrm{MC}}(s)$ without stating an i.i.d. or generic channel subspace
     condition across users beyond per-user spatial multiplexing rank $G_k$ (`SystemModel.tex`,
     footnote 1). Appendix A (`Proof_Theorem_sbpkt_removal_L_D.tex`, Eqs. (25)–(28)) proves
     per-subfile nullspace capacity
     $\lceil \hat{\beta} / \binom{\hat{\Omega} - 1}{K\gamma} \rceil \le \mathrm{nullity}(\bar{\mathbf{H}}_{\mathcal{P},k})$,
     $\beta_k \le G_k$, and inter-user interference nulling
     $\mathbf{w}_{\mathcal{P},k}^q \in \mathrm{Null}(\bar{\mathbf{H}}_{\mathcal{P},k})$.
   - **Mathematical note**: Per-subfile nullspace linear independence guarantees complete
     inter-user interference cancellation for arbitrary channels $\mathbf{H}_k$, and in the
     zero-interference regime $\hat{\Omega} = K\gamma + 1$ per-user full row rank of $\mathbf{H}_k$
     suffices unconditionally for full linear symbol recovery. However, in the interfering regime
     $\hat{\Omega} > K\gamma + 1$, if one user's channel row space lies inside the row space of an
     interfering user whose receive combiner has full rank ($\beta_{k'} = G_{k'}$), every
     interference-nulling transmit beamformer $\mathbf{w} \in \mathrm{Null}(\bar{\mathbf{H}}_{\mathcal{P},k})$
     is also annihilated by $\mathbf{H}_k$, rendering user $k$'s effective channel
     $\mathbf{U}_k^{\mathrm{H}} \mathbf{H}_k \mathbf{W}_k$ singular even though every $\mathbf{H}_k$
     has full row rank. Under generic (e.g. continuous i.i.d.) channels, the effective channel is
     invertible across subfile indices.
   - **Counterexample & formalized theorems**: In `Papers/arxiv_2501_10854/LinearDecodability.lean`,
     `collinear_surjective_not_isUnit_effectiveMimoChannel` exhibits full-row-rank channels
     $\mathbf{H}_0 = [1, 0, 0]$ and $\mathbf{H}_1 = \mathbf{H}_2 = \mathbf{H}_3 = [I_2 \mid 0]$ on
     `PhantomFeasible 3 2 1 3 2` ($K = 4, L = 3, t = 1, \hat{\Omega} = 3, \hat{\beta} = 2, G = (1, 2, 2, 2), \mathcal{K}_{\mathrm{MC}} = \{0, 1, 2\}$)
     for which no $(\mathbf{U}, \mathbf{w})$ with $\mathbf{w}_{k'',j} \in \mathrm{Null}(\bar{\mathbf{H}}_{\mathcal{P},k''})$
     makes `effectiveMimoChannel` invertible for all $k \in \mathcal{K}_{\mathrm{MC}}$. On the
     positive side, `phantom_theorem1` proves unconditionally from `PhantomFeasible` all rank-nullity,
     multiplicity, $\beta_k \le G_k$, per-subfile linear independence, and interference-nulling
     claims of Appendix A; `exists_zeroIntf_surjective_realization` proves unconditional symbol
     recovery for all full-row-rank channels when $\hat{\Omega} = t + 1$; and
     `phantom_linear_decodability`, `isUnit_effectiveMimoChannel_iff_linearIndependent`, and
     `exists_asymmetric_interfering_realization` establish exact linear symbol recovery whenever
     `effectiveMimoChannel` is invertible (including on the same $(4, 3, 1, 3, 2)$ parameter tuple
     for non-collinear full-row-rank channels).

2. **Subfile-cardinality typo in Example 1's Grouping packet-index set builder (`Examples_Tx_Design.tex`, Appendix B, Eqs. (31)–(34), `arXiv:2501.10854v3`)**:
   - **Source text**: For Group 1 in Example 1 ($\mathcal{K}(s_1) = \{1, 2, 3\}$,
     $K_{(1)}\gamma = 1$), `Examples_Tx_Design.tex` writes
     $\mathsf{P}_k = \{\mathcal{P} \subseteq \mathcal{K}(s_1) \setminus \{k\}, |\mathcal{P}| = 2\}$
     before immediately listing the two singleton indices per user
     $\mathsf{P}_1 = \{2, 3\}, \mathsf{P}_2 = \{1, 3\}, \mathsf{P}_3 = \{1, 2\}$ in Eq. (31).
   - **Mathematical note**: Since $|\mathcal{K}(s_1) \setminus \{k\}| = 2$, requiring
     $|\mathcal{P}| = 2$ yields only $\binom{2}{2} = 1$ subset rather than the two 1-element
     subsets used in Eqs. (31)–(32); the intended subset size is the group coded-caching gain
     $|\mathcal{P}| = K_{(1)}\gamma = 1$ (matching Eqs. (31)–(34)).
   - **Witness & formalized theorems**: `example1_grouping_pktIdx_discrepancy_and_repair`
     (`Papers/arxiv_2501_10854/Examples.lean`) proves both that `packetIndexSet {0, 1, 2} 2 0` has
     cardinality $1 \neq 2$ and that `packetIndexSet {0, 1, 2} 1 k` yields the exact singleton
     index sets of Eqs. (31) and (33), realized interference-free in
     `example1_grouping_tx_realizations` (Eqs. (32) and (34)).

## Source & Attribution

- **Title**: *Achievable DoF Bounds for Cache-Aided Asymmetric MIMO Communications*
- **Author(s)**: Mohammad NaseriTehrani, MohammadJavad Salehi, Antti Tölli
- **Copyright**: Copyright © 2026 Mohammad NaseriTehrani, MohammadJavad Salehi, Antti Tölli (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2501.10854 (`arXiv:2501.10854v3`, 2026-03-11); arXiv cs.IT (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` form an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, lemmas, theorems, worked examples, and numerical DoF separations in the compiled
source (`arXiv:2501.10854v3`, Sections II–IV and Appendices A–B) are formalized inside
`namespace Papers.arxiv_2501_10854` under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`), with zero custom axioms or external megatheorems:

- **System model & high-SNR DoF asymptotics (Section II, Eqs. (1)–(6))**: Formalizes the asymmetric
  MIMO coded-caching network (`AsymMimoNetwork`), subfile placement and combinatorial
  triple-counting identities, delivery schedules (`DeliverySchedule`), per-slot and total delivery
  latency (Eq. (1)), and the high-SNR spatial degrees-of-freedom limit
  $\lim_{\mathrm{SNR} \to \infty} R_{\mathrm{total}}(\mathrm{SNR}) / \log \mathrm{SNR} = K F (1 - \gamma) / \sum_{s \in [S]} f(s)$
  via `Filter.Tendsto` (Eqs. (2)–(5)), instantiated on concrete zero-forced Shannon stream rates
  $\log(1 + g_{k,l}(s) \cdot \mathrm{SNR})$, together with the symmetric MIMO-CC feasibility region
  and discrete optimization problem of Remark 1 (Eq. (6)).
- **min-$G$, Grouping, and Phantom delivery schemes (Section III, Eqs. (7)–(24), Lemma 1, Theorem 2)**:
  Formalizes all three asymmetric MIMO-CC schemes — **min-$G$** (Section III-A, Eqs. (7)–(10)),
  **Grouping** (Section III-B, Eqs. (11)–(14)), and **Phantom** (Section III-C, Eqs. (15)–(24)) —
  proving exact bit and subpacket conservation, optimal symmetric parameter existence, Lemma 1
  (`phantom_dof_lemma`, Eq. (18)), Theorem 2 (`phantom_dof_theorem` and
  `phantom_dof_theorem_nat_slots`, Eq. (20)), and concrete `DeliverySchedule` realizations whose
  high-SNR `sumRate / log SNR` limits converge to `minGDoF`, `groupingDoF`, and `phantomDoF`. As in
  Step 4 and Theorem 2 of the paper, the closed-form Phantom DoF expression assumes that the
  unicast backlog admits a schedule delivering $d(s) = L$ streams per unicast slot
  (`S_UC * L = Z_UC`), realized explicitly via `balancedUnicastUsers` / `balancedUnicastStreams`
  when a user group of size at least $d$ supports $r \le G_k$ streams with $d \cdot r = L$.
- **Linear decodability after subpacket removal (Theorem 1 & Appendix A, Eqs. (25)–(28))**:
  Formalizes round-robin balanced subfile index assignment, arbitrary injective removal of
  $\hat{\beta} - \beta_k$ subpackets per user, the stacked equivalent interference channel
  $\bar{\mathbf{H}}_{\mathcal{P},k}$ over $\mathbb{C}$ (Eq. (25)), and the rank-nullity lower
  bound on $\mathrm{Null}(\bar{\mathbf{H}}_{\mathcal{P},k})$ (Eqs. (26)–(28)). In
  `phantom_theorem1`, all unconditional claims proved in Appendix A ($\beta_k \le G_k$, per-subfile
  nullspace capacity, per-subfile linearly independent nullspace beamformers, and complete
  inter-user interference cancellation) are established directly from `PhantomFeasible`. In the
  zero-interference regime $\hat{\Omega} = t + 1$, full symbol recovery holds unconditionally for
  all full-row-rank channels (`exists_zeroIntf_surjective_realization`). In the interfering regime
  $\hat{\Omega} > t + 1$, the compiled text leaves implicit a generic/non-collinear channel
  subspace requirement across users: full-row-rank channels with aligned row spaces need not admit
  invertible effective channels (`collinear_surjective_not_isUnit_effectiveMimoChannel`), so
  post-nulling zero-forcing recovery is formalized via `IsUnit (effectiveMimoChannel ...)`
  (`phantom_linear_decodability`, `isUnit_effectiveMimoChannel_iff_linearIndependent`) and
  inhabited on explicit non-collinear realizations (`exists_asymmetric_interfering_realization`;
  see `## Formalization Notes`).
- **Worked transmission designs & regime separations (Section IV & Appendix B, Eqs. (29)–(37))**:
  Verifies Example 1 ($K = 10, L = 4, \gamma = 0.2, G_{(1)} = 2, G_{(2)} = 4$) across all three
  schemes — including explicit `{-1, 0, 1}` zero-forcing channel, combiner, and beamformer matrices
  over $\mathbb{C}$ for both multicast and unicast slots (`example1_minG_tx_realization`,
  `example1_grouping_tx_realizations`, `example1_phantom_uc_tx_realization`) — and proves the
  strict DoF regime separations from Tables Ia–Ic ($K = 100, L = 12$) and Table II
  ($K = 500, L = 12$). Statement clarifications noted during formalization are documented in
  `## Formalization Notes`.

## Section-to-Module Mapping

| Paper Section (`arXiv:2501.10854v3`) | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Section II (`SystemModel.tex`, Eqs. (1)–(6), Remark 1) | `Papers/arxiv_2501_10854/SystemModel.lean` | `AsymMimoNetwork`, `DeliverySchedule`, `coded_caching_binomial_identity`, `tendsto_sumRate_div_log_snr`, `tendsto_awgn_sumRate_div_log_snr`, `dof_eq_weighted_streams`, `dof_eq_weighted_symmetric`, `SymMimoFeasible`, `symMimoFeasiblePairs`, `symMimoMaxDoF`, `exists_optimal_symMimoFeasible` |
| Section III-A–C (`DoF.tex`, Eqs. (7)–(24), Lemma 1 (Eq. (18)), Theorem 2 (Eq. (20))) | `Papers/arxiv_2501_10854/Schemes.lean` | `minRxAntennas`, `minGDoF`, `minGOptimalDoF`, `exists_minG_optimal_params`, `minG_bits_conservation`, `minG_dof_eq`, `groupingDoF`, `groupingOptimalDoF`, `exists_grouping_optimal_params`, `grouping_missing_bits_exact`, `grouping_unscaled_bits_iff`, `grouping_dof_eq`, `PhantomFeasible`, `phantomMcPackets_add_phantomUcPackets`, `phantom_dof_lemma`, `phantomDoF`, `phantom_dof_theorem` |
| Section III Schedule Constructions (`DoF.tex`, Eqs. (7)–(24)) | `Papers/arxiv_2501_10854/ScheduleRealizations.lean` | `minGSchedule`, `minGSchedule_dof`, `minGSchedule_tendsto_sumRate_div_log_snr`, `canonicalUserPartition`, `groupingSchedule`, `groupingSchedule_dof`, `groupingSchedule_tendsto_sumRate_div_log_snr`, `phantomSchedule`, `phantomSchedule_dof`, `phantomSchedule_tendsto_sumRate_div_log_snr` |
| Section III-C Theorem 1 & Appendix A (`Proof_Theorem_sbpkt_removal_L_D.tex`, Eqs. (25)–(28)) | `Papers/arxiv_2501_10854/LinearDecodability.lean` | `packetIndexSet`, `balancedSubfileAssign`, `removedSubfileAssign`, `removedSubfileAssign_multiplicity_le`, `equivIntfChannel`, `beamformerNullspace`, `rank_nullity_equivIntfChannel`, `phantom_nullspace_capacity`, `exists_phantom_nullspace_beamformers`, `phantom_theorem1`, `phantom_linear_decodability`, `isUnit_effectiveMimoChannel_iff_linearIndependent`, `exists_zeroIntf_surjective_realization`, `exists_asymmetric_interfering_realization`, `collinear_surjective_not_isUnit_effectiveMimoChannel` |
| Section IV (`SimulationResults.tex`, Tables I–II) & Appendix B (`Examples_Tx_Design.tex`, Example 1, Eqs. (29)–(37)) | `Papers/arxiv_2501_10854/Examples.lean` | `example1Network`, `example1_minG_params`, `example1_minG_tx_realization`, `example1_grouping_params`, `example1_grouping_tx_realizations`, `example1_phantom_params`, `example1_phantom_uc_tx_realization`, `table1a_separation`, `table1bc_separations`, `table2_scalability_separations` |
| Top-level Paper Export | `Papers/arxiv_2501_10854.lean` | Re-exports all five modules above |
