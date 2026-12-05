# SCA-LLM: Spectral-Attentive LLM-Based Wireless World Modeling for Agentic Communications (`arXiv:2509.08139v2`)

## Formalization Notes

None.

## Source & Attribution

- **Title**: *SCA-LLM: Spectral-Attentive LLM-Based Wireless World Modeling for Agentic Communications*
- **Author(s)**: Ke He, Le He, Lisheng Fan, Xianfu Lei, Thang X. Vu, George K. Karagiannidis, Symeon Chatzinotas
- **Copyright**: Copyright © 2025 Ke He, Le He, Lisheng Fan, Xianfu Lei, Thang X. Vu, George K. Karagiannidis, Symeon Chatzinotas (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2509.08139 (`arXiv:2509.08139v2`); arXiv cs.IT (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` form an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

This directory formalizes the mathematical definitions, physical channel equations, spectral analysis, neural operator architecture, parameter-efficiency bounds, ablation specializations, and evaluation metrics of `arXiv:2509.08139v2` **under standard Lean axioms** (`propext`, `Classical.choice`, and `Quot.sound`), with no external megatheorem axioms and no unproven conjecture assumptions.

### Mathematical Scope vs. Empirical Simulations

- **Formalized under standard Lean axioms**:
  - Continuous-time OFDM subcarrier waveforms and exact $L^2([0, 1/\Delta f])$ subcarrier orthogonality, 3D spherical arrival direction vectors, velocity-induced Doppler shifts and Cauchy–Schwarz bounds, the 3GPP TR 38.901 geometry-based stochastic channel model (GSCM) multipath sum (Eq. 1), time-division duplexing (TDD) uplink/downlink transpose reciprocity (Eq. 2), uplink pilot reception and least-squares (LS) channel estimation with Frobenius perturbation bounds (Eq. 3), historical/future CSI windows (Eqs. 4–7), and energy-preserving complex-to-real column-major CSI vectorization and batch-subcarrier merging (Eq. 8).
  - First-principles 1-D and 2-D Type-II Discrete Cosine Transform (DCT-II) orthogonality, completeness, orthonormal Hilbert basis construction, exact spectral reconstruction (Eq. A.1), and Parseval energy conservation, together with the proof that Global Average Pooling (GAP) equals normalized `(0, 0)` DC projection and annihilates every non-DC DCT mode whereas multi-spectral 2-D DCT projection preserves and strictly separates oscillatory spectral modes without adding trainable parameters (Section I-A, Section IV-B-2, Appendix A Eqs. A.1–A.6).
  - Global 3-D CSI tensor normalization and de-normalization (Eqs. 9, 19), CSI feature embedding and width-1 1-D convolution equivalence (Eq. 10), radius-1 zero-padded $3 \times 3$ 2-D convolution, Multi-Spectral Channel Attention (`MSCALayer`) and the Spectral Channel Adaptation (`SCAModule`) residual block (Eqs. 11–13), LLM linear-plus-positional embedding (Eqs. 14–15), causal pre-LayerNorm GPT-2 decoder blocks splitting frozen multi-head self-attention and feed-forward weights from trainable LayerNorm parameters (Eq. 16 and Fig. 1), and the dual-projection output head (Eqs. 17–18).
  - End-to-end `SCALLMFramework` composition, positive affine scale-shift equivariance, continuity on non-constant historical CSI tensors, three-way equality of uplink complex, downlink reciprocal complex, and vectorized real Normalized Mean Square Error (NMSE) plus horizon convex decomposition and decibel conversion (`nmseDB`), exact specialization of the Section V-E ablation architectures (`AdapterOnlyPredictor` for `w/o GPT-2` and `DirectGPT2Predictor` for full-fine-tuned `GPT-2`), exact experimental parameter-count verification (`2,049,630` trainable vs. `42,508,800` frozen backbone parameters and `42,677,542` full-fine-tuning parameters, a $> 20\times$ reduction), and a joint intended-domain non-vacuity witness on a concrete $4 \times 4$ MIMO-OFDM GSCM channel over $K = 12$ subcarriers, $L = 24$ historical steps, and $P = 6$ prediction steps.
- **Outside formal scope (external numerical experiments)**:
  - Section V's stochastic QuaDRiGa channel dataset realizations under 3GPP TR 38.901 UMa and UMi NLOS mobility scenarios (13 user velocities from $0\;\mathrm{km/h}$ to $60\;\mathrm{km/h}$ and SNRs in $[0\;\mathrm{dB}, 20\;\mathrm{dB}]$) and empirical training/evaluation NMSE curves across baselines and ablations (Figs. 2–8) are numerical simulations rather than mathematical theorems.

## Module Architecture & Section Mapping

All declarations reside in `namespace Papers.arxiv_2509_08139` and are re-exported by [`Papers/arxiv_2509_08139.lean`](Papers/arxiv_2509_08139/).

| Source Section / Equations (`manuscript.tex`) | Module | Key Declarations |
|:--- |:--- |:--- |
| Section I-C (notations), Section II-A–B, Section III-A Eqs. (1)–(2), Section III-B Eqs. (3)–(7), Section IV Eq. (8), Section V-A ($4 \times 4$ MIMO-OFDM parameters) | [`ChannelModel.lean`](Papers/arxiv_2509_08139/ChannelModel.lean) | `OFDMGrid`, `subcarrierWave`, `subcarrierWave_orthogonality`, `sphericalArrivalDir`, `dopplerShiftOfVelocity`, `abs_dopplerShiftOfVelocity_le`, `RayPath`, `GSCMChannel`, `GSCMChannel.uplinkCSI`, `downlinkCSI`, `reciprocityEquiv`, `pilotReceivedSignal`, `IsOrthogonalPilot`, `lsChannelEstimate`, `pastCSIWindow`, `futureCSIWindow`, `predictDLSeq`, `vecColMajorEquiv`, `csiToRealEquiv`, `sum_sq_csiToRealEquiv`, `mergeSubcarrierBatchEquiv`, `ulaSteeringVec`, `benchmarkOFDMGrid`, `benchmarkGSCMChannel4x4` |
| Section I-A (GAP vs. DCT), Section IV-B-2, Appendix A Eqs. (A.1)–(A.6) | [`SpectralDCT.lean`](Papers/arxiv_2509_08139/SpectralDCT.lean) | `dct1DBasis`, `dct2DBasis`, `dct2DProj`, `sum_dct1DBasis_mul`, `sum_dct2DBasis_mul`, `orthonormal_normDCT2DBasis`, `normDCT2DOrthonormalBasis`, `eq_sum_dct2DProj_smul_dct2DBasis`, `norm_sq_eq_sum_dct2DProj_sq`, `dct2DFullEquiv`, `globalAvgPool2D`, `globalAvgPool2D_eq_dct2DProj_dc`, `globalAvgPool2D_dct2DBasis_eq_zero_of_ne_dc`, `gap_discards_nonDC_while_dct2DProj_preserves`, `adaptiveAvgPool2D`, `multiSpectralDescriptor`, `MSCALayer`, `scaDefaultFreqs32x7x7`, `exists_msca_32_4_7_7_separates_gap_blind_mode` |
| Section IV-A Eq. (9), Section IV-B Eqs. (10)–(13), Section IV-C Eqs. (14)–(16), Section IV-D Eqs. (17)–(18), Section IV-E Eq. (19), Fig. 1 (`figs/proposed_method.pdf`), Section V-B | [`AdapterAndLLM.lean`](Papers/arxiv_2509_08139/AdapterAndLLM.lean) | `tensorMean`, `tensorVar`, `tensorStd`, `normalizeTensor`, `denormalizeTensor`, `normalizeTensor_standardization`, `denormalizeTensor_normalizeTensor`, `normalizeTensor_affine`, `CSIEmbeddingLayer`, `Conv2D3x3Same`, `SCAModule`, `LLMEmbeddingLayer`, `GPT2FrozenBlockCore`, `GPT2TrainableBlockLN`, `GPT2DecoderBlock`, `GPT2Backbone`, `evalGPT2Stack`, `evalGPT2Stack_causal_congr`, `OutputHead`, `exists_sca_llm_experimental_parameter_budget` |
| Section IV end-to-end pipeline (Fig. 1), Section V-A–C (NMSE, dB scale, parameter efficiency), Section V-E (ablation architectures `w/o GPT-2` and `GPT-2`) | [`FrameworkAndEvaluation.lean`](Papers/arxiv_2509_08139/FrameworkAndEvaluation.lean) | `SCALLMFramework`, `SCALLMFramework.forwardReal_affine`, `SCALLMFramework.continuousAt_forwardReal`, `SCALLMFramework.nmseComplexUL_predictULBatch_eq_nmseReal`, `SCALLMFramework.nmseComplexUL_predictDLBatch_eq_nmseReal`, `SCALLMFramework.nmseComplexUL_predictULSubcarriers_eq_nmseReal`, `nmseReal`, `nmseComplexUL`, `nmseStep`, `nmseReal_eq_sum_stepEnergySq_mul_nmseStep`, `nmseDB`, `AdapterOnlyPredictor`, `DirectGPT2Predictor`, `exists_sca_llm_experimental_budget_vs_fft`, `exists_sca_llm_nonvacuous_gscm_4x4` |
