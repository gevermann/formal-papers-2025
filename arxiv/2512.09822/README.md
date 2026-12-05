# Quantum Algorithm for Estimating Ollivier–Ricci Curvature (`arXiv:2512.09822`)

Lean 4 (`v4.36.0`) formalization of **Nhat A. Nghiem, Linh Nguyen, Tuan K. Do, Tzu-Chieh Wei, and Trung V. Phan**, *"Quantum Algorithm for Estimating Ollivier-Ricci Curvature"* (`arXiv:2512.09822v1`, 2025).

Every definition, classical optimal-transport result, unitary block-encoding primitive, positive-power QSVT construction, CKS matrix-pseudoinversion polynomial, power-method estimator, and end-to-end quantum algorithm in the source preprint (`main.tex`) is formalized in `namespace Papers.arxiv_2512_09822` with zero `sorry`s and zero megatheorem axioms, strictly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Quantum Algorithm for Estimating Ollivier-Ricci Curvature*
- **Author(s)**: Nhat A. Nghiem, Linh Nguyen, Tuan K. Do, Tzu-Chieh Wei, Trung V. Phan
- **Copyright**: Copyright © 2025 Nhat A. Nghiem, Linh Nguyen, Tuan K. Do, Tzu-Chieh Wei, Trung V. Phan (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2512.09822 (`arXiv:2512.09822v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Structure

| Module | Contents |
| :--- | :--- |
| `Papers.arxiv_2512_09822` | Root public re-export umbrella for all submodules |
| `Papers.arxiv_2512_09822.OptimalTransport` | Section 2 optimal transport, Ollivier–Ricci curvature, Birkhoff `p = q` permutation reduction, decomposable/tree Eq. (2.7), and Appendix A (`W₁ = 25/12`, `γ = -13/12`) |
| `Papers.arxiv_2512_09822.BlockEncoding` | Appendix B Definition B.1, Remark B.1, and Lemmas B.1–B.4 (product, tensor product, LCU, Hermitianization, and scaling block encodings) |
| `Papers.arxiv_2512_09822.ChebyshevLifting` | Lemma 3.5 density-matrix block encoding, Hadamard test, diagonal dilation, Halmos dilation, Powers–Størmer bound, and non-commuting Chebyshev lifting |
| `Papers.arxiv_2512_09822.QSVT` | Positive-power Chebyshev polynomial approximation, Lemma 3.2 (`isApproxBlockEncoding_posPower`), and its off-diagonal restricted-support variant |
| `Papers.arxiv_2512_09822.InversionPower` | CKS polynomial matrix pseudoinversion (Lemma B.5), `k`-fold power block encodings, and Lemma 3.6 power method |
| `Papers.arxiv_2512_09822.GeodesicAndTree` | Lemma 3.1 exact dilation carrier, Repaired Lemma 3.3 (`isApproxBlockEncoding_geodesicDist`), Section 3.1 tree estimator, and Theorem 2.1 Part 1 |
| `Papers.arxiv_2512_09822.BalancedAlgorithm` | Lemma 3.4 tensor-sum diagonal identity, permutation projector `Π` via Lemma 3.5, gate-level block encoding of `(p! p β)⁻¹ Π D_P`, and Theorem 2.1 Part 2 |
| `Papers.arxiv_2512_09822.Witnesses` | Compiling counterexamples on unit `P₃` and `K₄`, concrete `p = 3` Eq. (3.23) verification, and unconditional non-degenerate joint non-vacuity witnesses for Theorem 2.1 Parts 1–2 |

## Upstream Carriers Reused

- **`CslibFrontier`**: `SimpleGraph.WeightedGraph`, `SimpleGraph.vertexDist`, `SimpleGraph.walkLength`, `Cslib.Quantum.ket`, `Cslib.Quantum.pureState`, `Cslib.Quantum.partialTraceLeft`, `Cslib.Quantum.measureProb`.
- **`Mathlib`**: `SimpleGraph.IsTree`, `Matrix.unitaryGroup`, `Matrix.IsHermitian.cfc`, `Matrix.doublyStochastic`, `Matrix.mem_doublyStochastic`, `Polynomial.Chebyshev.T`, `EuclideanSpace`, `Matrix.l2_opNorm`.

## Item-by-Item Mapping (`main.tex`)

| Source item (`main.tex`) | Lean declaration(s) in `Papers.arxiv_2512_09822` | Notes |
| :--- | :--- | :--- |
| Eq. (2.2)–(2.6) (`149–159`) | `IsUniformTransportPlan`, `transportCost`, `earthMoverDist`, `exclNeighbors`, `edgeEarthMoverDist`, `ollivierRicci` | Compactness attainment (`exists_isUniformTransportPlan_eq_earthMoverDist`) and LP weak duality (`earthMoverDist_ge_of_dual`) |
| Section 2 Item 3 (`186–190`) | `earthMoverDist_eq_inf_perm`, `edgeEarthMoverDist_eq_inf_perm` | Full Birkhoff reduction for `p = q` via `Matrix.doublyStochastic` |
| Section 2 Item 4 & Eq. (2.7) (`193–196`) | `transportCost_of_decomposable`, `earthMoverDist_of_decomposable`, `vertexDist_tree_three_edge`, `edgeEarthMoverDist_isTree`, `ollivierRicci_isTree` | Exact closed form for decomposable costs and weighted trees |
| Theorem 2.1 Part 1 (Tree, `203–207, 270–356`) | `tree_quantum_wasserstein_estimate`, `tree_quantum_orc_estimate`, `tree_quantum_wasserstein_end_to_end`, `tree_quantum_wasserstein_nonvacuous` | Repaired normalization (`1/√p`), off-diagonal Lemma 3.3, explicit query count `2 * posPowerM κ₄ ε_d` |
| Theorem 2.1 Part 2 (`p = q`, `208–214, 523–578`) | `projectedSum_spectral_identity`, `balancedInvBlockEncoding`, `balanced_quantum_wasserstein_end_to_end`, `balanced_quantum_wasserstein_inversion_error`, `balanced_quantum_orc_estimate`, `balanced_quantum_wasserstein_nonvacuous` | Wired end-to-end to `powBlockEncoding (balancedInvBlockEncoding ...)` under sharp `0 < W₁(x, y)` |
| Lemma 3.1 (`233–245`) | `geodesicFourthPowerMatrix`, `geodesicFourthPowerBlockEncoding`, `isExactBlockEncoding_geodesicFourthPower` | Unconditional exact diagonal dilation; downstream theorems take any `ε₀`-approximate `U₄` |
| Lemma 3.2 (`247–252`) | `posPowerBlockEncoding`, `isApproxBlockEncoding_posPower`, `l2_opNorm_diagProj_mul_posPower` | Explicit binomial-Chebyshev QSVT polynomial (`O(κ log(1/ε))` calls) |
| Lemma 3.3 (`254–265`) | `geodesicDistMatrix`, `offDiagProj`, `geodesicDistBlockEncoding`, `isApproxBlockEncoding_geodesicDist` | Repaired via `offDiagProj` and true off-diagonal condition number `κ₄` (see Formalization Notes) |
| Section 3.1 (`270–356`) | `treeNeighborState`, `norm_treeNeighborState_eq_one`, `treeNeighborOverlap_eq`, `edgePairOverlap_eq`, `hadamardTestUnitary`, `measureProb_hadamardTest` | Repaired unit state `|φ_x⟩` and Hadamard-test overlap readout |
| Lemma 3.4 & Eqs. (3.18)–(3.25) (`369–445`) | `colBlockMatrix`, `sumTensorDiagMatrix`, `sumTensorDiagMatrix_eq_diagonal`, `sumTensorDiagMatrix_fin3_eq`, `basePIndexEquiv`, `permProj` | Exact diagonal tensor-sum identity for arbitrary `p` and concrete `p = 3` Eq. (3.23) check |
| Section 3.2 block encodings (`447–523`) | `colSwapPerm`, `colBlockEncoding`, `isApproxBlockEncoding_colBlockEncoding`, `sumTensorDiagBlockEncoding`, `isApproxBlockEncoding_sumTensorDiag`, `projectedSumBlockEncoding`, `isApproxBlockEncoding_projectedSum` | Gate-level extraction of `D_k`, LCU assembly of `(p β)⁻¹ D_P`, and product `(p! p β)⁻¹ Π D_P` |
| Lemma 3.5 (`515–519`) | `densityMatrixBlockEncoding`, `isExactBlockEncoding_densityMatrix`, `permBellState`, `partialTraceLeft_pureState_permBellState`, `isExactBlockEncoding_permProj` | Exact unitary block encoding of `ρ = Tr_A |Φ⟩⟨Φ|` applied to `(p!)⁻¹ Π` |
| Lemma 3.6 (`528–536`) | `powBlockEncoding`, `IsExactBlockEncoding.pow`, `IsApproxBlockEncoding.pow`, `powerMethod_rayleigh_error`, `powerMethod_approx_error`, `shiftedBlockEncoding`, `powerMethod_hermitian_error` | PSD and general Hermitian contraction power-method error bounds |
| Appendix A (`601–657`) | `fig1DistMatrix`, `fig1_earthMoverDist`, `fig1Graph`, `fig1Graph_edgeEarthMoverDist`, `fig1Graph_ollivierRicci` | Exact `W₁(x, y) = 25/12` and `γ(x, y) = -13/12` on the 10-vertex graph of Fig. 1 |
| Definition B.1 & Remark B.1 (`663–696`) | `IsExactBlockEncoding`, `IsApproxBlockEncoding`, `exactBlockEncoding_action`, `approxBlockEncoding_overlap_error`, `isExactBlockEncoding_self`, `IsExactBlockEncoding.pad`, `isExactBlockEncoding_pauliZ_one` | Spectral (`L²`) norm block-encoding calculus |
| Lemma B.1 (`700–703`) | `prodBlockEncoding`, `IsExactBlockEncoding.prod`, `IsApproxBlockEncoding.prod`, `conjBlockEncoding`, `IsExactBlockEncoding.conj`, `IsApproxBlockEncoding.conj` | Exact and approximate operator product and unitary conjugation |
| Lemma B.2 (`705–707`) | `tensorBlockEncoding`, `IsExactBlockEncoding.tensor`, `piTensorBlockEncoding`, `IsExactBlockEncoding.piTensor`, `piTensorMatrix_norm_single_sub` | Binary and `m`-fold tensor product block encodings |
| Lemma B.3 (`709–712`) | `statePrepUnitary`, `selectUnitary`, `weightedLcuBlockEncoding`, `lcuBlockEncoding`, `IsExactBlockEncoding.lcu`, `IsApproxBlockEncoding.lcu`, `hermitianizeBlockEncoding`, `IsApproxBlockEncoding.hermitianize` | Weighted and uniform LCU block encodings with Hermitianization |
| Lemma B.4 (`714–717`) | `ryUnitary`, `scaleBlockEncoding`, `IsExactBlockEncoding.scale`, `IsApproxBlockEncoding.scale` | `R_Y(2 arccos(1/p))` scaling block encoding |
| Lemma B.5 (`733–735`) | `hermPseudoinv`, `mul_hermPseudoinv_mul`, `hermPseudoinv_mul_hermPseudoinv`, `hermPseudoinv_mul_eq_one_of_nonsingular`, `mul_cksFullPoly_eq`, `pseudoinvBlockEncoding`, `isApproxBlockEncoding_pseudoinv`, `kappa_le_two_mul_cksNorm` | Self-contained CKS odd Chebyshev polynomial matrix pseudoinversion |

## Formalization Notes

During formalization of `arXiv:2512.09822v1`, four local discrepancies were observed in the compiled source (`main.tex`). Each is witnessed by a compiling public theorem under standard Lean axioms and repaired cleanly so all downstream results hold in full.

1. **Singularity of Eq. (3.1), condition-number formula, and factor `1/2` in Lemma 3.3 (`main.tex:213, 237, 250–265`, `arXiv:2512.09822v1`)**:
   - Because `d_G(v, v) = 0`, every diagonal basis vector `|v, v⟩` lies in the kernel of Eq. (3.1) (`geodesicFourthPowerMatrix`), so the strict lower bound `I / κ_M ≤ M / γ` required by Lemma 3.2 (`main.tex:250`) fails for every `κ_M > 0`. This is witnessed by `Papers.arxiv_2512_09822.geodesicFourthPowerMatrix_singular`.
   - Furthermore, the condition-number expression `κ = min_{i,j,q,k} { d_G(x_i,x_j) / d_G(x_k,x_q) }` in `main.tex:213, 264` is inverted (at most `1` on off-diagonal pairs, rather than `≥ 1`) and omits the fourth power of Eq. (3.1). On the unit 3-vertex path `P₃`, `Papers.arxiv_2512_09822.literal_kappa_ne_conditionNumber` proves that the literal off-diagonal ratio attains `1/2 < 1`, whereas the true off-diagonal condition number of Eq. (3.1) is `κ₄ = 16`.
   - Finally, applying Lemma 3.2 (`c = 1/4`) produces an additional factor `1/2` (`(2 α^{1/4})⁻¹`).
   - **Repair**: `geodesicDistBlockEncoding` multiplies `posPowerBlockEncoding` (`c = 1/4`) by the exact off-diagonal projector `offDiagProjBlockEncoding`, and `isApproxBlockEncoding_geodesicDist` proves an `ε`-approximate block encoding of `(2 α^{1/4})⁻¹ • geodesicDistMatrix W` using the true off-diagonal condition number `κ₄` (`∀ u ≠ v, κ₄⁻¹ ≤ d_G(u,v)⁴ / α ≤ 1`).

2. **State normalization in Section 3.1 Eq. (3.10) (`main.tex:297`, `arXiv:2512.09822v1`)**:
   - The state `(1 / √(p + 1)) |x⟩ ⊗ ∑_{i=1}^p |x_i⟩` in `main.tex:297` sums over `p = |𝒩_x \ {y}|` excluded neighbors (not `p + 1`), so its squared norm is `p / (p + 1) ≠ 1`. This is witnessed by `Papers.arxiv_2512_09822.rawTreeState_norm_sq_ne_one`.
   - **Repair**: `treeNeighborState` uses the exact normalization `1 / √p` (`norm_treeNeighborState_eq_one`), yielding exact overlap `treeNeighborOverlap_eq` and end-to-end estimation `tree_quantum_wasserstein_end_to_end`.

3. **Scaling typo `1 / ((p + 1)! α^{1/4})` in Section 3.2 (`main.tex:527`, `arXiv:2512.09822v1`)**:
   - Line `527` writes `1 / ((p + 1)! α^{1/4}) Π D_P`, whereas lines `523` and `540` write the correct factor `1 / (p! p α^{1/4})`. `Papers.arxiv_2512_09822.factorial_mul_ne_succ_factorial` verifies `p! * p ≠ (p + 1)!` for every `p : ℕ`.
   - **Repair**: `projectedSumMatrix` and `isApproxBlockEncoding_projectedSum` use the exact scaling `(p! p β)⁻¹` (with `β = 2 α^{1/4}` from Repaired Lemma 3.3).

4. **Zero-distance edge case in Section 3.2 (`main.tex:444, 527, 540`, `arXiv:2512.09822v1`)**:
   - When `𝒩_x \ {y}` and `𝒩_y \ {x}` share all vertices so that `W₁(x, y) = 0`, the optimal permutation has eigenvalue `0` and merges into `ker(Π D_P)` alongside the non-injective basis states; the Moore–Penrose pseudoinverse then maps it to `0` rather than `∞`, so the minimum positive eigenvalue of `Π D_P` does not equal `W₁(x, y) / (p! β)`. On unit `K₄` (`x = 0, y = 1`, `p = q = 2`, common neighbors `{2, 3}`), `Papers.arxiv_2512_09822.k4_minPosEigenvalue_ne_wasserstein` proves `W₁(0, 1) = 0` (`γ(0, 1) = 1`), whereas every positive eigenvalue of `projectedSumMatrix` equals `(2 β)⁻¹ ≠ 0`.
   - **Repair**: `projectedSum_spectral_identity` and `balanced_quantum_wasserstein_end_to_end` include the sharp positivity hypothesis `0 < edgeEarthMoverDist W x y`.

## Scope & Modeling Notes

- **Asymptotic circuit-depth and shot-complexity abstraction**: The asymptotic circuit-depth and shot-complexity bounds (`O(log N ...)`, `O(log p)`, `O(log(p log p))`, `O(1/ε)`) stated in Theorem 2.1, Lemma 3.1, Lemma 3.3, Lemma 3.6, and Lemmas B.1–B.5 are formalized via explicit unitary block-encoding constructions, explicit polynomial query degrees (e.g., `2 * posPowerM κ₄ ε_d` calls in Lemmas 3.2–3.3, `2 * m₀ + 1` calls in Lemma B.5, `k`-fold powers in Lemma 3.6, and single-call product, tensor, LCU, and scaling compositions in Lemmas B.1–B.4), and non-asymptotic accuracy guarantees rather than a formal gate-depth or shot-complexity cost model.
- **CKS `L¹` subnormalization factor in Lemma B.5 (`isApproxBlockEncoding_pseudoinv`)**: The matrix-pseudoinversion block encoding (`pseudoinvBlockEncoding`, `isApproxBlockEncoding_pseudoinv`) uses the CKS odd Chebyshev polynomial `L¹` subnormalization factor `(cksNorm b m₀)⁻¹ = Ω((κ log(κ/ε))⁻¹)` (with `κ ≤ 2 * cksNorm b m₀` proved in `kappa_le_two_mul_cksNorm`) rather than `κ⁻¹`.
- **Explicit non-asymptotic dependencies in Theorem 2.1 Part 2 (`main.tex:210, 536, 542, 575`)**: The informal summary bound in `main.tex:210` suppresses the spectral-gap factor `1 / Δ` (Step 5, `main.tex:575`), the pseudoinversion condition number `κ_A` (`main.tex:536`), and the rescaling amplification `p! β` (`main.tex:542`). Accordingly, `balanced_quantum_wasserstein_end_to_end` and `balanced_quantum_wasserstein_inversion_error` state the exact non-asymptotic bounds with explicit dependencies on `κ₄`, `p`, `p!`, `β`, `κ_A`, `L`, `Δ_inv`, `γ`, `ε_d`, `ε_inv`, and `δ_meas`.
- **Input block-encoding parameterization for Lemma 3.1 (`main.tex:233–245`)**: Lemma 3.1 cites Appendix D of the unpublished preprint `[nghiem2025quantum]` without specifying an input data-access oracle inside `main.tex`. Accordingly, we prove the unconditional exact diagonal unitary dilation `isExactBlockEncoding_geodesicFourthPower` (witnessing the Eq. (3.1) carrier) and parameterize Lemma 3.3 (`isApproxBlockEncoding_geodesicDist`) and Theorem 2.1 Parts 1–2 (`tree_quantum_wasserstein_end_to_end`, `balanced_quantum_wasserstein_end_to_end`) by an arbitrary `ε₀`-approximate unitary block encoding `U₄` of Eq. (3.1). Both theorems are jointly inhabited on concrete non-degenerate graphs in `tree_quantum_wasserstein_nonvacuous` (5-vertex asymmetric weighted tree) and `balanced_quantum_wasserstein_nonvacuous` (6-vertex weighted non-tree graph with a 4-cycle, `W₁ = 2 > 0`, `Δ_inv > 0`, non-eigenstate `ψ₀`, and `k_pm = 1`).
