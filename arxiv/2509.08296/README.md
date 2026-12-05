# Dynamical Quantum Multigraphs (`arXiv:2509.08296v1`)

Lean 4 formalization of Kassahun H. Betre and Nathan Lewis, *Dynamical Quantum Multigraphs*
(`arXiv:2509.08296v1`, `DynamicalQuantumMultigraphs.tex`).

## Source & Attribution

- **Title**: *Dynamical Quantum Multigraphs*
- **Author(s)**: Kassahun H. Betre, Nathan Lewis
- **Copyright**: Copyright © 2025 Kassahun H. Betre, Nathan Lewis (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2509.08296 (`arXiv:2509.08296v1`); arXiv math-ph (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Mathematical scope**: All analytical definitions, constructions, numbered lemmas and definitions
  (Definitions 2.1–2.4 and Lemmas 3.1–3.3), derived operator and thermodynamic identities, Markov
  chain detailed-balance and $S_N$-lumpability theorems, Erdős–Rényi–Gilbert `G(Fin N, p)`
  equivalences, Pólya–Redfield cycle-index formulas, Ising ground-state classifications, and
  analytical benchmark examples (Figures 1–6, 9, and 10) in Sections 2–4 are formalized inside
  `namespace Papers.arxiv_2509_08296`. Several source formulas exhibiting minor sign, index,
  prefactor, normalization, or summation-bound discrepancies are formalized in corrected form
  alongside compiling counterexamples; see [Formalization Notes](#formalization-notes).
- **Non-theorem simulation & discussion boundary**: Empirical Monte Carlo simulation runs,
  autocorrelation-time estimates, multiple-histogram extrapolations, and plotted simulation curves in
  Sections 4.1–4.2 and Appendix A (Figures 7–8, 11–14, and 15), along with qualitative
  universality-class conjectures and future-work discussion in Section 5, are outside the scope of
  mathematical formalization.

## Module Map

### Paper Modules (`Papers/arxiv-2509.08296.lean`)

1. [`Papers/arxiv-2509.08296/LabeledMultigraphs.lean`](Papers/arxiv_2509_08296/LabeledMultigraphs.lean) —
   Classical directed/undirected multigraph counts, simple-graph equivalence
   `simpleGraphEquivConfig`, `Equiv.Perm (Fin N)` actions, classical automorphism groups
   `simpleGraphAutSubgroup`, orbit-stabilizer counting (`sum_orbit_card_simpleGraph`), the Fig. 1
   adjacency-matrix and automorphism benchmark (`fig1_classicalGraphs_benchmark`), and the quantum
   Hilbert spaces `DirQuantumSpace` ($\mathcal{H}_{\mathrm{tot}}$) and `UndirQuantumSpace`
   ($\mathcal{H}_{\mathrm{MG}}$) with tensor-product equivalence `edgePiTensorEquiv`
   (Section 2.1–2.3, Fig. 1).
2. [`Papers/arxiv-2509.08296/Symmetrization.lean`](Papers/arxiv_2509_08296/Symmetrization.lean) —
   Edge-inversion count `edgeInversionCount`, permutation-sign parity
   `neg_one_pow_edgeInversionCount`, unitary $S_N$-representations `dirPermOp`, `symPermOp`, and
   `antisymPermOp`, quantum automorphism subgroups `dirQuantumAut`, `symQuantumAut`, and
   `antisymQuantumAut` (with `antisymQuantumAut_eq_sym`), and the Fig. 2 (Left) and Fig. 3 (Left)
   permutation benchmarks `fig2_dirPerm_benchmark` and `fig3_left_antisymPerm_benchmark`
   (Section 2.2–2.3, Figs. 2–3).
3. [`Papers/arxiv-2509.08296/LadderOperators.lean`](Papers/arxiv_2509_08296/LadderOperators.lean) —
   One-particle ladder operators `singleRaise` and `singleLower`, matrix entries, commutator and
   anticommutator identities (`singleAnticomm_matrix_entry`, `singleComm_matrix_entry`) with a
   counterexample to Eq. (264), promoted local edge operators `localEdgeOp` (Eq. 269), multi-edge
   ladder operators `dirRaise`/`dirLower` and `undirRaise`/`undirLower`, distinct-edge and
   same-edge (anti)commutators (`dirAnticomm_ne_edge`, `dirAnticomm_same_edge_entry`,
   `dirComm_same_edge_entry`, `undirAnticomm_same_edge_entry`, `undirComm_same_edge_entry`) with an
   $N = 2, D = 2$ counterexample `dirAnticomm_eq276_counterexample` to Eq. (276), ground states,
   basis generation (`dirKet_eq_prod_dirRaise_groundState`, `undirKet_eq_prod_undirRaise_groundState`),
   and $S_N$-conjugation covariance (`dirPermOp_conj_dirRaise`, `dirPermOp_conj_dirLower`)
   (Section 2.4).
4. [`Papers/arxiv-2509.08296/OccupationAndOperators.lean`](Papers/arxiv_2509_08296/OccupationAndOperators.lean) —
   Occupation graph basis bijection `configEquivWeakPartition`, Stirling-number counting identity
   `sum_choose_mul_factorial_mul_stirlingSecond`, automorphism intersections
   `symQuantumAut_undirKet_eq_iInf` and `dirQuantumAut_dirKet_eq_iInf` (Eq. 422), worked occupation
   and $(L^+_{12})^3 = 0$ benchmarks (`fig2RightConfig_occupationSets_benchmark`,
   `undirRaise_cube_example_eq424`, Eqs. 424–427), one-particle indicator and number operators
   `edgeIndicator` and `edgeNumberOp` (Definition 2.1), and subgraph ladder, indicator, and
   occupation number operators `subgraphRaise`, `subgraphLower`, `subgraphIndicator`, and
   `subgraphNumberOp`, which specialize multigraph subgraphs to simple edge sets
   (`Finset (UndirEdge N)` / `SimpleGraph (Fin N)`) (Section 2.5–2.6, Definitions 2.2–2.4).
5. [`Papers/arxiv-2509.08296/UnlabeledProjectors.lean`](Papers/arxiv_2509_08296/UnlabeledProjectors.lean) —
   Identical-particle review (`ParticleQuantumSpace`, Bosonic weak-composition count, Pauli
   exclusion, Fermionic count), unlabeled projectors `symProjector` ($\mathcal{S}$) and
   `antisymProjector` ($\mathcal{A}$), coset expansion, Fig. 4 ($D_4$) benchmark, and
   Lemmas 3.1–3.3 with counterexamples on unprojected states and symmetric graphs
   (Section 3.0–3.1, Figs. 3–4).
6. [`Papers/arxiv-2509.08296/UnlabeledMultigraphs.lean`](Papers/arxiv_2509_08296/UnlabeledMultigraphs.lean) —
   Unlabeled projected operators `unlabeledOp`, conjugation-averaging characterization, single-edge
   and subgraph ladder projections (`unlabeledOp_undirRaise`, `unlabeledOp_subgraphRaise`) with
   counterexample to the $1/N!$ prefactor in Eq. (656), vertex-family averaging
   `unlabeledOp_vertexFamily`, `vertexDegreeOp`, handshaking identity, and the Fig. 5 star/triangle
   benchmark (Section 3.2, Fig. 5).
7. [`Papers/arxiv-2509.08296/EnsembleAndMetropolis.lean`](Papers/arxiv_2509_08296/EnsembleAndMetropolis.lean) —
   Occupation-diagonal Hamiltonians `singleEdgeHam`, `freeMultigraphHam`, `graphClassHam`, and
   `generalDiagHam`, complement automorphism invariance, canonical partition sums and Boltzmann
   distributions (`labeledPartitionFn`, `unlabeledPartitionFn`), labeled Metropolis detailed balance
   (Eq. 794), and orbital Metropolis MCMC (`orbitalMetropolisStep`, `orbitalLabeledProb`,
   $S_N$-lumping to `orbitalUnlabeledStep`, Eq. 800) with `N = 3, β = 0` counterexamples to
   line 803 and Eq. (805) (Section 4.0).
8. [`Papers/arxiv-2509.08296/PolyaEnumeration.lean`](Papers/arxiv_2509_08296/PolyaEnumeration.lean) —
   Self-contained cycle-index polynomial `cycleIndex` and two-color Pólya–Redfield orbit
   enumeration (`polya_enumeration`, `polya_enumeration_bool`,
   `sum_range_natCard_bool_orbit_eq_cycleIndex`) built on
   `PaperLib.GroupTheory.GroupAction.WeightedBurnside` and `TauCeti.GroupTheory.Perm.Partition`
   (supporting Section 4.1, Eqs. 863 & 867).
9. [`Papers/arxiv-2509.08296/FreeDynamics.lean`](Papers/arxiv_2509_08296/FreeDynamics.lean) —
   Rescaled free Hamiltonian `freeGraphEnergy`, unique $K_N$ ground state, closed-form partition
   sum `labeledPartitionFn_freeGraphEnergy_eq_pow`, analyticity (`AnalyticOnNhd` and `ContDiff`),
   thermodynamic functions `freeEnergyPerVertex`, `internalEnergyPerVertex`, and
   `specificHeatPerVertex` with `J = 2 / (N - 1)` thermodynamic limits, distributional equivalence
   to Erdős–Rényi–Gilbert `G(Fin N, p)` and subgraph inclusion expectations, largest connected
   component `largestCompFrac` and susceptibility `largestCompSusceptibility`, Burnside and
   Pólya–Redfield cycle-index evaluation of $Z^u_N$, and counterexamples to Eq. (829), line 833,
   Eq. (839), and Eq. (841) (Section 4.1).
10. [`Papers/arxiv-2509.08296/IsingHamiltonian.lean`](Papers/arxiv_2509_08296/IsingHamiltonian.lean) —
    Quantum Ising multigraph Hamiltonian `isingMultigraphHam`, $N = 3$ expansion, angle counts
    `angleCount`, 2-walk and adjacency-matrix square formulas, line-graph edge identity
    `Nat.card G.lineGraph.edgeSet = angleCount G`, $N = 5$ line-graph neighbor benchmark
    `fig6_five_neighbor_edge_count` (Fig. 6), rescaled $D = 2$ Ising energy `isingGraphEnergy`,
    algebraic recastings (Eqs. 915–916), and free-theory reduction at $E_0 = -E_1$ (Sections 4.0 &
    4.2, Fig. 6).
11. [`Papers/arxiv-2509.08296/IsingGroundStates.lean`](Papers/arxiv_2509_08296/IsingGroundStates.lean) —
    Exact ground-state theorems across all parameter regimes: ferromagnetic $E_0 < 0$ ($K_N$ and
    mirror $\{\top, \bot\}$ at $E_0 = E_1$), angle-free boundary $E_0 = 0 < E_1$ (maximum degree
    $\le 1$ and exact $\lfloor N/2 \rfloor + 1$ unlabeled degeneracy), and antiferromagnetic
    Cauchy–Schwarz regularity bound ($0 < E_0, E_1$) with optimal edge-imbalance minimization
    around `antiferroOptimalEdgeCount` ($n_0^* - n_1^*$ increasing in $\Delta E$, and balanced
    `|2 n₀ - C(N, 2)| ≤ 1` minimization at $E_0 = E_1$) (Section 4.2, line 918).
12. [`Papers/arxiv-2509.08296/IsingSevenGroundStates.lean`](Papers/arxiv_2509_08296/IsingSevenGroundStates.lean) —
    Complete `N = 7`, `E₁ = 1` Fig. 9 ground-state classification (`fig9_seven_ground_states_summary`)
    across `E₀ < 0` ($K_7$), `E₀ = 0` (`4` unlabeled states), `E₀ = 1/2` ($28 J$ attained iff
    `Gᶜ.IsRegularOfDegree 2`, witnessed by $C_7^c$ and $(C_3 \sqcup C_4)^c$), and `E₀ = 1`
    ($43 J$ attained iff degree sequence `(3^6, 2)` or `(3^6, 4)`, with exact count `8` unlabeled
    ground states in `card_unlabeled_groundStates_fig9_one`) (Section 4.2, Fig. 9).
13. [`Papers/arxiv-2509.08296/IsingLineGraphSpin.lean`](Papers/arxiv_2509_08296/IsingLineGraphSpin.lean) —
    $2(N - 2)$-regularity of $L(K_N)$ (Fig. 10), line-graph indicator recastings, spin variables
    `edgeSpin`, repaired external field `isingExternalField` ($h = J((N-2)/2)(E_1 - E_0)$) with
    $N = 3$ counterexample to Eqs. (940) and (949), edge magnetization `edgeMagnetization` and
    susceptibilities for labeled and unlabeled ensembles, and the degree-squared energy–magnetization
    relation (Section 4.2, Fig. 10).

### Upstream Carriers Reused

- Reuses canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers including `SimpleGraph`,
  `SimpleGraph.lineGraph`, `SimpleGraph.adjMatrix`, `SimpleGraph.binomialRandom` (`G(Fin N, p)`),
  `EuclideanSpace ℂ`, `PiTensorProduct`, `Nat.stirlingSecond`, `Equiv.Perm.sign`,
  `Equiv.Perm.fullCycleType`, and `MulAction.orbitWeight`.

## Formalization Notes

This note documents mathematical discrepancies observed while formalizing Kassahun H. Betre and
Nathan Lewis, *Dynamical Quantum Multigraphs* (`arXiv:2509.08296v1`,
`DynamicalQuantumMultigraphs.tex`). Every item below is established
under the paper's standing assumptions and is accompanied by both the repaired statement and a
compiling counterexample in Lean 4.

1. **Single-edge and multi-edge ladder operator kernels, matrix transposes, and
   (anti)commutator relations** (`DynamicalQuantumMultigraphs.tex`, lines 242–265, Eqs. 245,
   251–258, 263–264; lines 274–276, Eqs. 275–276)
   - *Source statement*: Eq. (245) prints $L^-\ket{n} = 0$ for $n = 1$; Eqs. (251)–(258) give
     $(L^+)_{nm} = 1$ if $n = m - 1$ and $(L^-)_{nm} = 1$ if $n = m + 1$; Eqs. (263)–(264) print
     $\{L^+, L^-\}_{nm} = 2\delta_{nm} - \delta_{n0} - \delta_{m,D-1}$ and
     $[L^+, L^-]_{nm} = \delta_{n0} - \delta_{m,D-1}$; and Eqs. (275)–(276) print
     $[L^+_{ij}, L^-_{kl}]_{mn} = \delta_{ik}\delta_{jl}(\delta_{n0} - \delta_{m,D-1})$ and
     $\{L^+_{ij}, L^-_{kl}\}_{mn} = \delta_{ik}\delta_{jl}(2\delta_{nm} - \delta_{n0} - \delta_{m,D-1})$.
   - *Discrepancy & repair*: Consistent with the multi-edge lowering rules in Eqs. (290) and (305),
     $L^-\ket{n} = 0$ holds at $n = 0$ (whereas $L^-\ket{1} = \ket{0}$ for $D \ge 2$). In the basis
     $\{\ket{0},\dots,\ket{D-1}\}$, $\langle n \mid L^+ \mid m \rangle = \delta_{n, m+1}$ and
     $\langle n \mid L^- \mid m \rangle = \delta_{n+1, m}$ (the transposes of Eqs. 251–258).
     Because $L^+ L^-$ and $L^- L^+$ are both diagonal, the exact single-edge and same-edge
     multi-edge matrix elements are
     $$\{L^+_e, L^-_e\}_{nm} = \delta_{nm}(2 - \delta_{n0} - \delta_{m,D-1}), \qquad
       [L^+_e, L^-_e]_{nm} = \delta_{nm}(\delta_{m,D-1} - \delta_{n0}).$$
     Moreover, in Eq. (276), the overall Kronecker factor $\delta_{ik}\delta_{jl}$ is false for
     distinct edges $e_1 \neq e_2$: because $L^+_{e_1}$ and $L^-_{e_2}$ commute
     ($[L^+_{e_1}, L^-_{e_2}] = 0$), their anticommutator is
     $$\{L^+_{e_1}, L^-_{e_2}\} = 2\, L^+_{e_1} L^-_{e_2} \qquad (e_1 \neq e_2),$$
     which is nonzero whenever $N \ge 2$ and $D \ge 2$.
   - *Lean verification*: `singleRaise_matrix_entry`, `singleLower_matrix_entry`,
     `singleAnticomm_matrix_entry`, `singleComm_matrix_entry`, `singleComm_eq264_counterexample`,
     `commute_dirRaise_dirLower`, `dirAnticomm_ne_edge`, `undirAnticomm_ne_edge`,
     `dirAnticomm_same_edge_entry`, `dirComm_same_edge_entry`, `undirAnticomm_same_edge_entry`,
     `undirComm_same_edge_entry`, and the $N = 2, D = 2$ counterexample
     `dirAnticomm_eq276_counterexample` (`Papers/arxiv-2509.08296/LadderOperators.lean`).

2. **Annihilation under cross-(anti)symmetrization** (Lemma 3.2,
   `DynamicalQuantumMultigraphs.tex`, lines 614–625)
   - *Source statement*: Lemma 3.2 states $\mathcal{A}\ket{G}^S = 0$ and $\mathcal{S}\ket{G}^A = 0$
     (while the proof on lines 618–624 computes $\mathcal{A}\mathcal{S}\ket{G} = 0$ and
     $\mathcal{S}\mathcal{A}\ket{G} = 0$ for $N \ge 2$).
   - *Discrepancy & repair*: For $N \ge 2$, $\mathcal{A}_S$ annihilates every projected symmetric
     state $\mathcal{S}\psi$ ($\mathcal{A}_S \mathcal{S} = 0$) and $\mathcal{S}_A$ annihilates
     every projected antisymmetric state $\mathcal{A}\psi$ ($\mathcal{S}_A \mathcal{A} = 0$).
     Unprojected labeled computational basis kets $\ket{G}$ need not lie in $\ker \mathcal{A}_S$ or
     $\ker \mathcal{S}_A$.
   - *Lean verification*: `crossAntisymOfSym_mul_symProjector`,
     `crossSymOfAntisym_mul_antisymProjector`, `crossAntisymOfSym_apply_eq_zero`,
     `crossSymOfAntisym_apply_eq_zero`, and the $N = 3, D = 3$ counterexample
     `crossAntisymOfSym_fig3Right_ne_zero` on `fig3RightConfig`
     (`Papers/arxiv-2509.08296/UnlabeledProjectors.lean`).

3. **Norm of projected antisymmetric basis states** (Lemma 3.3,
   `DynamicalQuantumMultigraphs.tex`, lines 627–640)
   - *Source statement*: Lemma 3.3 states that if $^A\braket{G}{G}^A = 1$ for a labeled basis
     state, then $^A\braket{\mathcal{A} G}{\mathcal{A} G}^A = 1/N!$ (in addition, line 633 in the
     idempotence proof prints $\ket{G}^S$ in place of $\mathcal{S}\ket{G}^S$).
   - *Discrepancy & repair*: Because $\mathcal{A}$ is self-adjoint and idempotent and averages with
     weight $1/N!$ over $S_N$, the squared norm of $\mathcal{A}\ket{G}^A$ is
     $$^A\braket{\mathcal{A} G}{\mathcal{A} G}^A = \frac{|\Gamma(\ket{G}^A)|}{N!},$$
     which equals $1/N!$ if and only if $|\Gamma(\ket{G}^A)| = 1$.
   - *Lean verification*: `inner_antisymProjector_undirKet`,
     `inner_antisymProjector_undirKet_eq_inv_factorial_iff`, and `inner_antisymProjector_fig4_ne`
     on the Fig. 4 configuration `fig4CycleConfig` ($N = 4, D = 3$, $|\Gamma| = 8$, where
     $\langle \mathcal{A} G \mid \mathcal{A} G \rangle = 1/3 \neq 1/24$)
     (`Papers/arxiv-2509.08296/UnlabeledProjectors.lean`).

4. **Prefactor and conjugation inverses for unlabeled single-edge ladder projections**
   (`DynamicalQuantumMultigraphs.tex`, lines 654–663, Eqs. 654, 656, 660)
   - *Source statement*: Eq. (656) gives
     $L^\pm = \mathcal{A} L^\pm_{ij} \mathcal{A} = \frac{1}{N!}(L^\pm_{12} + L^\pm_{13} + \dots + L^\pm_{N-1,N})$,
     and Eqs. (654), (660) omit the inverse on the trailing permutation factor ($\pi \cdots \pi$ in
     place of $\pi \cdots \pi^{-1}$).
   - *Discrepancy & repair*: Each undirected edge $e \in \binom{[N]}{2}$ has stabilizer of order
     $2(N-2)!$ in $S_N$ (for $N \ge 2$). Conjugation covariance $\pi_A L^\pm_e \pi_A^{-1} = L^\pm_{\pi(e)}$
     therefore gives
     $$\mathcal{A} L^\pm_e \mathcal{A}
       = \frac{1}{\binom{N}{2}} \left(\sum_{e'} L^\pm_{e'}\right) \mathcal{A}
       = \frac{2(N-2)!}{N!} \left(\sum_{e'} L^\pm_{e'}\right) \mathcal{A},$$
     matching the general subgraph formula in Eq. (662) specialized to a single edge ($|\Gamma| = 2(N-2)!$).
   - *Lean verification*: `unlabeledOp_undirRaise`, `unlabeledOp_undirLower`, and the $N = 3, D = 2$
     counterexample `unlabeledOp_undirRaise_eq656_counterexample` on `undirGroundState 3 2` (where
     $\mathcal{A}\ket{0}^A = \ket{0}^A$ and the prefactor is $1/3 \neq 1/6$)
     (`Papers/arxiv-2509.08296/UnlabeledMultigraphs.lean`).

5. **Unlabeled Boltzmann normalization and orbital Metropolis detailed balance**
   (`DynamicalQuantumMultigraphs.tex`, lines 800–810, Eqs. 801–809)
   - *Source statement*: Line 803 writes the unlabeled state probability as
     $p(G'_u) = \frac{1}{Z^l_N}\frac{|\Gamma(G')|}{N!}e^{-\beta E(G')}$, and Eqs. (801)–(809)
     equate $p(G'_u)/p(G_u)$ to $\frac{|\Gamma(G')|}{|\Gamma(G)|}e^{-\beta(E(G')-E(G))}$ while
     factoring $P(G_u \to G'_u) = g(G_u \to G'_u) A(G \to G')$ with constant $g$ on adjacent
     unlabeled graphs and acceptance ratio $A$ from Eq. (795).
   - *Discrepancy & repair*: By Eq. (787), the unlabeled Boltzmann distribution is
     $p_u(G_u) = e^{-\beta E(G_u)} / Z^u_N$, normalized by $Z^u_N$ rather than $Z^l_N$. The orbital
     Metropolis step Eq. (795) (proposing a uniform single-edge flip with probability $1/\binom{N}{2}$
     and accepting with probability $\min(1, \frac{|\Gamma(G')|}{|\Gamma(G)|}e^{-\beta(E(G')-E(G))})$)
     satisfies detailed balance on *labeled* graphs with respect to the orbital-weighted labeled
     distribution $\tilde{p}(G) = \frac{|\Gamma(G)|}{N!\, Z^u_N} e^{-\beta E(G)}$. Its pushforward
     orbit marginal is $p_u(G_u)$, and $S_N$-lumpability yields the induced transition kernel on
     unlabeled graphs satisfying detailed balance with respect to $p_u$ (Eq. 800).
   - *Lean verification*: `orbitalMetropolisStep_detailed_balance`, `sum_orbitalLabeledProb_fiber`,
     `orbitalUnlabeledStep_detailed_balance`, and the $N = 3, \beta = 0$ counterexample
     `orbitalMetropolis_line803_eq805_counterexample` (showing that line 803 sums to $1/2$ over
     labeled graphs and $1/3$ over unlabeled graphs rather than $1$, and that pairing $p_u$ with
     $c \cdot A_{\mathrm{orb}}$ violates detailed balance between $[\bot]$ and
     $[\mathrm{flipEdge}\ \bot\ e_{01}]$ for every $c \neq 0$)
     (`Papers/arxiv-2509.08296/EnsembleAndMetropolis.lean`).

6. **Free-theory free energy, thermodynamic limit, and subgraph probability identities**
   (`DynamicalQuantumMultigraphs.tex`, lines 829–841, Eqs. 829, 833, 839, 841)
   - *Source statements*:
     1. Eq. (829) prints $f = J\left(\frac{N-1}{2}\right)E_1 - \frac{1}{\beta}\left(\frac{2}{N-1}\right)\ln(1 + e^{\beta J \Delta E})$.
     2. Line 833 states that for $J = 2/(N-1)$, as $N \to \infty$, $u \to \Delta E / 2$.
     3. Eq. (839) writes the sum index over $m = |E_g|$ to $\binom{N}{2}$ with factor $\binom{\binom{N}{2}-|E_g|}{m}$.
     4. Eq. (841) omits $J$ in the exponent, printing $(1 / (e^{-\beta \Delta E} + 1))^{|E_g|}$.
   - *Discrepancies & repairs*:
     1. Dividing $\binom{N}{2}$ by $N$ yields $(N-1)/2$ (matching Eqs. 830–831):
        $$f = J\left(\frac{N-1}{2}\right)E_1 - \frac{1}{\beta}\left(\frac{N-1}{2}\right)\ln\left(1 + e^{\beta J \Delta E}\right)$$
        (the printed factor $2/(N-1)$ agrees only at $N = 3$).
     2. Setting $J = 2/(N-1)$ in Eq. (830) gives $u \to E_1 - \Delta E / 2 = (E_0 + E_1)/2$ as
        $N \to \infty$, which coincides with $\Delta E / 2$ if and only if $E_0 = 0$.
     3. In Eq. (839), $m = |g'|$ counts extra edges chosen in $\binom{[N]}{2} \setminus E_g$, so $m$
        runs from $0$ to $\binom{N}{2} - |E_g|$.
     4. In Eq. (841), the single-edge occupation probability is $p = (1 + e^{-\beta J \Delta E})^{-1}$
        including the coupling factor $J$, matching Eq. (846).
   - *Lean verification*: `neg_log_labeledPartitionFn_div_beta_mul_eq`,
     `tendsto_internalEnergyPerVertex_atTop`, `thermoLimit_internalEnergy_eq_half_sub_iff`,
     `sum_le_labeledBoltzmannProb_eq_sum_range`, `sum_le_labeledBoltzmannProb_eq_pow`, and the
     counterexamples `freeEnergyPerVertex_eq829_counterexample` ($N = 4$),
     `thermoLimit_line833_counterexample` ($E_0 = 1, E_1 = 2$),
     `subgraphIndicator_eq839_counterexample` ($N = 2, g = K_2$), and
     `subgraphIndicator_eq841_counterexample` ($N = 2, J = 2$)
     (`Papers/arxiv-2509.08296/FreeDynamics.lean`).

7. **External magnetic field in the line-graph spin recasting**
   (`DynamicalQuantumMultigraphs.tex`, lines 940–949, Eqs. 940, 949)
   - *Source statement*: Eqs. (940) and (949) express the Ising Hamiltonian in spin variables
     $S_i = 2\mathcal{I}^0_i - 1$ on $L(K_N)$ as
     $H_{\mathrm{Ising}} = \frac{J}{8}(E_0 + E_1)\sum_{ij} S_i L_{ij} S_j - h \sum_j S_j + \mathrm{const}$
     with $h = J\frac{N-2}{2}(E_0 + 3E_1)$.
   - *Discrepancy & repair*: Substituting $\mathcal{I}^0_i = (S_i + 1)/2$ into Eq. (935) (using
     $\sum_j L_{ij} = 2(N-2)$) yields a linear contribution
     $+J\frac{N-2}{2}(E_0 + E_1) - J(N-2)E_1 = -J\frac{N-2}{2}(E_1 - E_0)$ multiplying $\sum_j S_j$.
     Hence the exact external magnetic field is
     $$h = J\frac{N-2}{2}(E_1 - E_0).$$
     In particular, when $E_0 = E_1$ the Hamiltonian is $\mathbb{Z}_2$-symmetric ($h = 0$), and when
     $E_0 = -E_1$ this reduces to $h = J(N-2)E_1$ (matching the free-theory reduction of line 918).
   - *Lean verification*: `isingGraphEnergy_eq_spin_hamiltonian`,
     `isingGraphEnergy_eq_coupling_sub_field`, and the $N = 3, J = 1, E_0 = 1, E_1 = 1$
     counterexample `isingGraphEnergy_eq940_counterexample` ruling out the printed field up to any
     constant energy shift (`Papers/arxiv-2509.08296/IsingLineGraphSpin.lean`).
