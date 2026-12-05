# Constraint Optimized Multichannel Mixer-Limiter Design (`arXiv:2507.06769v3`)

Lean 4 formalization of the mathematical definitions, propositions, and derivations in Sections II–IV of Yuancheng Luo, Dmitriy Yamkovoy, and Guillermo Garcia, *"Constraint Optimized Multichannel Mixer-limiter Design"* (`arXiv:2507.06769v3`).

## Formalization Notes

1. **Channel-dependent COLA window index in time-domain peak bound (Eqs. (7)–(8), `flexlim_icassp_v3.tex:236-267`)**
   - **Note**: In Eqs. (7) and (8), the overlap-add window `W_n` is indexed by channel `n`, while the accompanying derivation bounds `y(t)` by treating the frame-enveloped output as a single convex combination across frames. When different channels use distinct COLA windows `W_n` with the same hop size `F` and frame length `F + L`, the per-frame mixture constraints `-τ ≤ ∑_n S_n(t) x_{n,k} ≤ τ` do not imply `-τ ≤ y(t) ≤ τ` even when all gains lie in `[0, 1]`.
   - **Formalized counterexample**: `Papers.arxiv_2507_06769.exists_channel_dependent_cola_violation` (`Papers/arxiv_2507_06769/QpMixerLimiter.lean`) constructs a two-channel instance with `F = 1`, `L = 1`, threshold `τ = 1 / 4`, two distinct non-negative COLA windows `W 0` (`![1, 0]`) and `W 1` (`![0, 1]`), and gains `x ∈ [0, 1]` satisfying every frame mixture constraint `-1/4 ≤ ∑_n S_n(t) x_{n,k} ≤ 1/4` at every time sample, yet `|y(2)| = 1 > 1/4 = τ`.
   - **Formalized statement**: `Papers.arxiv_2507_06769.abs_envelopedMixture_le` proves `-τ ≤ y(t) ≤ τ` under the standing design assumption of a shared COLA window `W` across all channels (`∀ n, W n = W`).

2. **Hold-size feasibility condition for dynamics-constrained COLA windows (Eqs. (9), (12), `flexlim_icassp_v3.tex:289-330`)**
   - **Note**: The prose following Eq. (12) states that a feasible attack-hold-release COLA window can always be found for hold sizes `T_R - T_A ≤ ⌊M / F⌋ F` for arbitrary window size `M`. When `M` is not a multiple of `F` (for example, `M = 5`, `F = 2`, `T_A = 1`, `T_R = 5`, where `T_R - T_A = 4 = ⌊5 / 2⌋ · 2`), a shifted COLA window of length `M` cannot satisfy both the constant hold condition on `[T_A, T_R]` and the COLA partition-of-unity condition.
   - **Formalized statement**: `Papers.arxiv_2507_06769.exists_feasible_cola_window` (`Papers/arxiv_2507_06769/QpMixerLimiter.lean`) proves existence of a feasible attack-hold-release COLA window for `M = K * F` (`K ≥ 1`) and `T_R - T_A < K * F`.

3. **Singularity at `∑ w_n = 1` in unconstrained critical-point rate-sum bound (Eqs. (20)–(21), `flexlim_icassp_v3.tex:466-483`)**
   - **Note**: Eq. (21) writes `x_* ≥ 1 ↔ q ≥ -1 ↔ ∑_{n=1}^N w_n ≤ 1`, even though `Q⁻¹` and `q = (1ᵀ w)(1 - 1ᵀ w)⁻¹` in Eq. (20) are singular at `∑_{n=1}^N w_n = 1`.
   - **Formalized statement**: `Papers.arxiv_2507_06769.unconstrainedCriticalPoint_ge_one_iff` (`Papers/arxiv_2507_06769/DistortionObjective.lean`) includes the non-singularity hypothesis `∑ n, w n ≠ 1` and proves the strict bound `∑ n, w n < 1`.

4. **Omitted decision-vector factor in reduced linear term (Eq. (26), `flexlim_icassp_v3.tex:537-547`)**
   - **Note**: Eq. (26) writes the reduced objective after substituting `x = P y` as `f(y) = (1/2) yᵀ Pᵀ Q P y + cᵀ P + d`, omitting the reduced decision vector `y` after `cᵀ P`.
   - **Formalized statement**: `Papers.arxiv_2507_06769.premixedQpObjective_eq` (`Papers/arxiv_2507_06769/VariableReduction.lean`) formalizes the dimensionally consistent identity `qpObjective Q c d (P *ᵥ y) = qpObjective (Pᵀ * Q * P) (Pᵀ *ᵥ c) d y`, where `(Pᵀ *ᵥ c) ⬝ᵥ y = c ⬝ᵥ (P *ᵥ y)`.

5. **Sufficient-only direction of half-space inclusion under occlusion (Eq. (29), `flexlim_icassp_v3.tex:603-613`)**
   - **Note**: The prose preceding Eq. (29) states that `H^{i} ⊆ H^{j}` holds "iff" constraint `i` occludes constraint `j` (`I_o(i, j) = 1`). The converse direction fails in general (for example, when `a_i = a_j`, or when `H^{i} ⊆ H^{j}` with boundary equality `a_i ⬝ᵥ x = τ` at an active vertex `x` of `H^{j}`).
   - **Formalized statement**: `Papers.arxiv_2507_06769.occludes_subset_halfspace` (`Papers/arxiv_2507_06769/OcclusionCulling.lean`) formalizes the sound sufficient direction `occludes a_i a_j τ u → halfspaceBox a_i τ u ⊆ halfspaceBox a_j τ u` for `τ ≥ 0` and `0 ≤ u`.

## Source & Attribution

- **Title**: *Constraint Optimized Multichannel Mixer-limiter Design*
- **Author(s)**: Yuancheng Luo, Dmitriy Yamkovoy, Guillermo Garcia
- **Copyright**: Copyright © 2025 Yuancheng Luo, Dmitriy Yamkovoy, Guillermo Garcia (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2507.06769 (`arXiv:2507.06769v3`); DOI: https://doi.org/10.1109/ICASSP55912.2026.11462289; arXiv cs.SD (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Scope**: Formalizes all mathematical theory in Sections II–IV (Eqs. (1)–(32) and Figure 3) using standard Lean axioms. Section V reports empirical audio-signal simulations and is outside the mathematical scope.

## Section-to-Module Mapping

| Paper Section & Equations | Lean Module | Key Declarations |
| --- | --- | --- |
| Section II: QP mixer-limiter & look-ahead (Eqs. (1)–(6)) | `Papers/arxiv_2507_06769/QpMixerLimiter.lean` | `qpObjective`, `convexOn_qpObjective`, `frameFeasibleSet`, `convex_frameFeasibleSet`, `augmentedFrame`, `frameConstraintSet` |
| Section II: COLA gain envelopes & smoothness kernels (Eqs. (7)–(13)) | `Papers/arxiv_2507_06769/QpMixerLimiter.lean` | `IsColaWindow`, `gainEnvelope`, `envelopedMixture`, `abs_envelopedMixture_le`, `exists_channel_dependent_cola_violation`, `truncToeplitz_smoothness_eq`, `truncToeplitz_smoothness_posSemidef`, `exists_feasible_cola_window` |
| Section III: Distortion objective, Taylor surrogate, Sherman–Morrison inverse & secular eigenvalues (Eqs. (14)–(24)) | `Papers/arxiv_2507_06769/DistortionObjective.lean` | `dbDistortion`, `productGain`, `hasFDerivAt_productGain`, `taylorSurrogate`, `qpObjective_distortion_eq_one_sub_taylorSurrogate`, `shermanMorrisonInv`, `unconstrainedCriticalPoint_ge_one_iff`, `secularFunction`, `eigenvalue_secularFunction_eq_zero`, `exists_neg_and_interlaced_secular_roots`, `distortionQpMatrix_posSemidef_iff` |
| Section IV: Multi-band multi-content pre-mixing variable reduction (Eqs. (25)–(27)) | `Papers/arxiv_2507_06769/VariableReduction.lean` | `vecCol`, `unvecCol`, `mixerMatrix`, `tensorMultibandFeasible_iff_vectorized`, `premixedQpObjective_eq`, `premixed_posSemidef`, `premixed_feasible_lifts`, `singleChannelPremixer`, `multiBandPremixer`, `multiContentPremixer`, `concatenationPremixer` |
| Section IV: Occlusion culling constraint reduction & Figure 3 (Eqs. (28)–(32), Figure 3) | `Papers/arxiv_2507_06769/OcclusionCulling.lean` | `halfspaceBox`, `halfspaceBox_eq_halfspacePolyhedron`, `extremeVertices`, `activeVertices`, `activeVertices_edge_structure`, `activeSlice_eq_convexHull_activeVertices`, `occludes`, `occlusionIndicator`, `occludes_subset_halfspace`, `nonOccludedSet`, `nonOccludedSet_iInter_eq`, `minActiveVertexNorm`, `occludes_minActiveVertexNorm_lt`, `minActiveVertexNorm_ge_not_occludes`, `fig3Constraints_occlusion` |
