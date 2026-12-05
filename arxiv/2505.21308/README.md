# Formalization of `arXiv:2505.21308`

Lean 4 (`v4.36.0`) formalization of the mathematical foundations, dissipative state-preparation
constructions, and structural theorems in:

> Lin Lin, *Dissipative Preparation of Many-Body Quantum States: Towards Practical Quantum
> Advantage*, `arXiv:2505.21308` (2025), DOI `10.1063/5.0283315`.

## Source & Attribution

- **Title**: *Dissipative Preparation of Many-Body Quantum States: Towards Practical Quantum Advantage*
- **Author(s)**: Lin Lin
- **Copyright**: Copyright © 2025 Lin Lin (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2505.21308 (`arXiv:2505.21308`); DOI: https://doi.org/10.1063/5.0283315
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Package Structure

All declarations live inside `namespace Papers.arxiv_2505_21308` and are re-exported by the
root module `Papers/arxiv_2505_21308.lean`:

- `Papers/arxiv_2505_21308/Defs.lean`: GKSL Lindbladian (Eq. `(1)`), continuous-time
  semigroup `e^{t ℒ}` (Eq. `(2)`), block-encoding norm `‖ℒ‖_be`, coherent post-measurement state
  preparation (§2.3, Eqs. `(11)`–`(12)`), mixing time `τ_mix(η)` (Eq. `(14)`), and Gibbs density
  matrix `σ_β` (Eq. `(16)`) bridged to `TauCeti`'s `Matrix.gibbsState`.
- `Papers/arxiv_2505_21308/Stinespring.lean`: Dilated Hamiltonian `H̃` (Eq. `(4)`), dilation
  unitary `U_D = e^{-i H̃ √Δt}`, single- and multi-ancilla Stinespring quantum channels
  (Eqs. `(5)`, `(8)`), Kraus representation, CPTP preservation, trace-norm contractivity, and
  second-order Taylor error bound.
- `Papers/arxiv_2505_21308/Simulation.lean`: Unconditional Lie–Trotter proof of CPTP
  preservation and trace-norm contractivity of `e^{t ℒ}`, single-step `O((Δt)²)` and iterated
  `O(T Δt)` simulation error bounds (Eqs. `(6)`–`(7)`), and `p`-th order Stinespring error bound
  `O(T (Δt)^p)` (Eq. `(8)`).
- `Papers/arxiv_2505_21308/GroundState.lean`: Spectral eigenprojectors, frequency-domain and
  time-domain jump operators (Eqs. `(17)`–`(18)`), exact Fourier-inversion equivalence,
  ground-state stationarity under `∀ ω ≥ 0, f̂(ω) = 0` (Eq. `(19)`), and the concrete `2 × 2`
  counterexample `groundState_not_fixed_point_of_vanish_pos` for the strict `ω > 0` condition
  at `main.tex:405`.
- `Papers/arxiv_2505_21308/ExcitedState.lean`: Symmetry-sector commutation and invariance,
  shifted squared Hamiltonian `(H - μ I)²` (Eq. `(26)`), and the newly proposed
  spectral-projection jump operator `P_μ(H) ∫ f(s) e^{iHs} A e^{-iHs} ds` (Eqs. `(27)`–`(29)`)
  with Fourier representation, eigenbasis expansion under a spectral gap `Δ`, target
  excited-state stationarity, low-energy dark-state stationarity, and exact `ran(P_μ(H))`
  invariance.
- `Papers/arxiv_2505_21308/LocalityAndGibbs.lean`: Frustration-free parent Hamiltonian
  `∑_j K_j† K_j` (Eq. `(20)`), pure-state dissipator stationarity converse, canonical
  `k`-locality and quasi-locality via `TauCeti.QuantumSpin.inclusion`, 1D TFIM (Eq. `(21)`),
  exponential truncation bound (Eq. `(22)`), spin-chain quasi-local operator, classical detailed
  balance, frequency-dependent jump operator `K(ω)` (Eq. `(23)`), continuous-frequency
  Lindbladian (Eq. `(24)`), quantum KMS detailed balance, Gibbs stationarity, and equivalence
  to Hilbert–Schmidt Hermiticity of the similarity-transformed superoperator
  `σ^{-1/4} ℒ(σ^{1/4} · σ^{1/4}) σ^{-1/4}` (§3.3).
- `Papers/arxiv_2505_21308/SingularVectors.lean`: Gram Hamiltonian `T† T` (Eq. `(30)`),
  variational ground singular vector theorem bridged to `PaperLib`'s `Matrix.OrderedSVD.singVal`,
  isometric unitary block encodings with `α ≥ ‖T‖`, QSVT even singular value transformation
  Eq. `(31)`, and general non-normal matrix eigenpair reduction via `Ξ = A - λ I` (§3.5).
- `Papers/arxiv_2505_21308/Witnesses.lean`: Unconditional non-degenerate concrete witnesses
  inhabiting every paper-local predicate, structure, and main theorem family.

## Source-to-Lean Correspondence

| Source Reference (`main.tex`) | Mathematical Content | Lean 4 Declarations (`Papers.arxiv_2505_21308.*`) |
| --- | --- | --- |
| §2.1, Eq. `(1)` (`main.tex:256–258`) | GKSL Lindbladian `ℒ(ρ) = -i[G,ρ] + ∑_j (K_j ρ K_j† - ½{K_j† K_j, ρ})` | `lindbladian`, `lindbladianDual`, `trace_lindbladian`, `isHermitian_lindbladian`, `lindbladianDual_one` |
| §2.1, Eq. `(2)` (`main.tex:260–262`) | Continuous-time Lindblad semigroup `e^{t ℒ}` | `lindbladFlow`, `lindbladFlow_add`, `hasDerivAt_lindbladFlow`, `isDensityMatrix_lindbladFlow`, `traceNorm_lindbladFlow_le` |
| §2.2, Eqs. `(4)`–`(5)` (`main.tex:281–291`) | Dilated Hamiltonian `H̃`, unitary `U_D = e^{-i H̃ √Δt}`, Stinespring channel `Φ` | `dilatedHamiltonian`, `stinespringUnitary`, `stinespringChannel`, `isDensityMatrix_stinespringChannel`, `traceNorm_stinespringChannel_le` |
| §2.2, Eqs. `(6)`–`(7)` (`main.tex:293–299`) | Single-step `O((Δt)²)` and iterated `O(T Δt)` simulation error bounds | `exists_stinespringChannel_taylor_bound`, `exists_stinespringChannel_single_step_error`, `exists_stinespringChannel_iter_error` |
| §2.2, Eq. `(8)` (`main.tex:306–309`) | Multi-ancilla `p`-th order Stinespring channel & `O(T (Δt)^p)` bound, `‖ℒ‖_be` | `generalStinespringChannel`, `generalStinespringChannel_eq_kraus`, `highOrder_stinespring_iter_error`, `lindbladianBlockEncodingNorm` |
| §2.3, Eqs. `(9)`–`(14)` (`main.tex:329–354`) | Fixed-point characterization, coherent post-measurement state & success prob., mixing time `τ_mix(η)` | `lindbladFlow_eq_self_iff`, `coherentPostMeasState`, `coherentSuccessProb`, `mixingTime`, `mixingTime_antitone` |
| §2.3, Eq. `(16)` (`main.tex:379–381`) | Gibbs density matrix `σ_β = e^{-β H} / Tr(e^{-β H})` & KMS bridge | `gibbsPartitionFunction`, `gibbsDensityMatrix`, `posDef_gibbsDensityMatrix`, `isDensityMatrix_gibbsDensityMatrix`, `trace_gibbsDensityMatrix_mul_eq_gibbsState` |
| §3.1, Eqs. `(17)`–`(19)` (`main.tex:402–419`) | Frequency/time-domain jump operators, Fourier equivalence, ground-state stationarity | `freqJumpOperator`, `timeJumpOperator`, `timeDomainFilter`, `timeJumpOperator_eq_freqJumpOperator`, `fourier_timeDomainFilter_eq`, `lindbladian_groundState_eq_zero`, `groundState_not_fixed_point_of_vanish_pos` |
| §3.2, Eqs. `(20)`–`(22)` (`main.tex:434–455`) | Pure-state annihilation, frustration-free `∑_j K_j† K_j`, `k`-locality, 1D TFIM, quasi-locality | `parentHamiltonian`, `parentHamiltonian_mulVec_eq_zero_iff`, `dissipator_pureState_expectation`, `exists_smul_of_sum_dissipator_pureState_eq_zero`, `IsKLocal`, `IsKLocal.conjTranspose_mul_self`, `tfim1DHamiltonian`, `isKLocal_tfim1D_terms`, `latticeBall`, `latticeBall_sub_one_contradicts_examples`, `IsQuasiLocal`, `quasiLocal_truncation_bound`, `isQuasiLocal_expDecaySiteSum` |
| §3.3, Eqs. `(23)`–`(25)` (`main.tex:474–500`) | Classical DBC, `K(ω)`, CKG & DLL Lindbladians, KMS DBC, Gibbs stationarity, Hermitian similarity | `SatisfiesClassicalDBC`, `classicalDBC_mulVec_eq_zero`, `freqDependentJump`, `freqDependentJump_eq_sum`, `ckgLindbladian`, `kmsInner`, `SatisfiesKMSDBC`, `lindbladian_eq_zero_of_satisfiesKMSDBC`, `gksl_gibbs_eq_zero_of_satisfiesKMSDBC`, `kmsSimilarityTransform`, `satisfiesKMSDBC_iff_isHermitian_kmsSimilarityTransform`, `eigenvalue_im_eq_zero_of_satisfiesKMSDBC` |
| §3.4, Eqs. `(26)`–`(29)` (`main.tex:516–538`) | Symmetry-sector invariance, `(H - μ I)²`, spectral-projection jump operator `P_μ(H) K` | `commute_timeJumpOperator_of_commute`, `lindbladFlow_preserves_symmetrySector`, `squaredHamiltonian`, `timeJumpOperator_squaredHamiltonian_eq_sum`, `squaredHamiltonian_excitedState_fixed_point`, `spectralProjGe`, `spectralProjGe_eq_integral`, `projectedJumpOperator_eq_sum_of_gap`, `projectedFreqJumpOperator_target_fixed_point`, `projectedFreqJumpOperator_lowEnergy_dark`, `projectedFreqJumpOperator_subspace_invariant` |
| §3.5, Eqs. `(30)`–`(31)` (`main.tex:543–558`) | Ground singular vector via `T† T`, block encoding `α ≥ ‖T‖`, QSVT Eq. `(31)`, non-normal eigenpairs | `gramHamiltonian`, `norm_toEuclideanLin_ge_of_ground_gramHamiltonian`, `smallest_singVal_eq_sqrt_min_eigenvalue`, `groundSingularJump`, `groundSingularVector_fixed_point`, `IsBlockEncoding`, `opNorm_le_of_isBlockEncoding`, `spectralOpNorm_le_of_isBlockEncoding`, `evenSVT`, `exp_gramHamiltonian_eq_evenSVT`, `shiftedMatrix`, `eigenpair_iff_gramHamiltonian_mulVec_eq_zero`, `eigenpair_fixed_point_of_groundSingularJump` |

## Upstream Declarations Reused

- **`CslibFrontier` / `Cslib`**: `Cslib.Quantum.IsDensityMatrix`, `Cslib.Quantum.pureState`,
  `Cslib.Quantum.partialTraceLeft`, `Cslib.Quantum.traceNorm_kraus_le`,
  `Cslib.Quantum.traceDistance_le_one`, `Matrix.traceNorm`, `Matrix.traceNorm_add_le`,
  `Matrix.traceNorm_isometry_conj`, `Matrix.IsHermitian.traceNorm_eq_sum_abs_eigenvalues`.
- **`TauCeti`**: `Matrix.gibbsState`, `TauCeti.QuantumSpin.inclusion`,
  `TauCeti.QuantumSpin.commute_inclusion_inclusion`, `Matrix.PosDef.isUnit_det_sqrt`,
  `Matrix.norm_trace_le_card_mul_l2_opNorm`, `ContinuousLinearMap.exp_add_smul`,
  `ContinuousLinearMap.exp_apply_of_apply_eq_zero`, `Matrix.IsHermitian.trace_exp_pos`.
- **`PaperLib`**: `Matrix.OrderedSVD.singVal`, `Matrix.OrderedSVD.rectDiag`,
  `Matrix.OrderedSVD.exists_svd_factorization`, `Matrix.OrderedSVD.spectralOpNorm`,
  `Matrix.OrderedSVD.spectralOpNorm_eq_opNorm_toEuclideanLin`,
  `Matrix.OrderedSVD.norm_toEuclideanLin_le_spectralOpNorm_mul`.
- **`Mathlib`**: `Matrix.IsHermitian.eigenvectorBasis`, `Matrix.IsHermitian.eigenvalues`,
  `Matrix.exp_diagonal`, `Matrix.exp_conj`, `CFC.sqrt`, `Continuous.fourierInv_fourier_eq`,
  `Real.fourier_eq'`, `Real.fourierInv_eq'`, `MeasureTheory.integral_finsetSum`.

## Formalization Notes

1. **Zero-frequency boundary condition for ground-state stationarity (`main.tex:405`, `arXiv:2505.21308`)**:
   In Section 3.1 (`main.tex:405`), the source states that the frequency-domain filter vanishes
   for strictly positive frequencies (`f̂(ω) = 0` for `ω > 0`) and concludes that the ground
   state `σ = |ψ_0⟩⟨ψ_0|` satisfies `K σ = 0` and is a fixed point of the Lindblad dynamics.
   When `f̂(0) ≠ 0`, the diagonal term `f̂(0) ⟨ψ_0 | A | ψ_0⟩ |ψ_0⟩⟨ψ_0|` need not vanish, so
   `K σ ≠ 0` and the off-diagonal component `⟨ψ_1 | ℒ(σ) | ψ_0⟩` is generically nonzero
   whenever `A` couples `|ψ_0⟩` to an excited state `|ψ_1⟩`. This is proved by the concrete
   `2 × 2` counterexample `Papers.arxiv_2505_21308.groundState_not_fixed_point_of_vanish_pos`
   (with Hermitian `H = diag(0, 1)`, Hermitian `A`, and `f̂(ω) = 1_{ω ≤ 0}`; note that this
   counterexample requires a filter discontinuous at `0`, since any continuous filter—such as the
   Fourier transform of an `L¹` time-domain filter—vanishing on `(0, ∞)` automatically satisfies
   `f̂(0) = 0`). Strengthening the boundary condition to `∀ ω ≥ 0, f̂(ω) = 0` restores both
   `K |ψ_0⟩ = 0` and `ℒ(σ) = 0` (`freqJumpOperator_mulVec_groundState_eq_zero`,
   `lindbladian_groundState_eq_zero`, `lindbladFlow_groundState_eq_self`, and all downstream
   excited-state and singular-vector fixed-point theorems).
2. **Geometric ball radius convention (`main.tex:450`, `arXiv:2505.21308`)**:
   In Section 3.2 (`main.tex:450`), the prose writes that `ℬ_j(r)` consists of sites "within
   distance at most `r - 1` of `j`", while immediately clarifying "`ℬ_j(0) = {j}`, and
   `ℬ_j(1)` includes `j` and its nearest neighbors, and so on." Interpreting the radius
   literally as `d(x, j) ≤ r - 1` contradicts both examples (`ℬ_0(0) = ∅ ≠ {0}` and `ℬ_0(1)`
   omits nearest neighbors at distance `1`), as witnessed by
   `Papers.arxiv_2505_21308.latticeBall_sub_one_contradicts_examples`. To match the intended
   examples `ℬ_j(0) = {j}` and `ℬ_j(1)`, `latticeBall dist Λ j r` is defined as
   `Λ.filter (fun x ↦ dist x j ≤ r)` (with `latticeBall_zero` verifying `ℬ_j(0) = {j}`).
