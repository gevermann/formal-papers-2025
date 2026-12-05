# Robust Synchronization of Time-Fractional Memristive Hopfield Neural Networks

Formalization in Lean 4 of Yuncheng You, *Robust Synchronization of Time-Fractional Memristive
Hopfield Neural Networks* (`arXiv:2510.20949`).

## Formalization Notes

Formalization notes for Yuncheng You, *Robust Synchronization of Time-Fractional Memristive
Hopfield Neural Networks* (`arXiv:2510.20949`, compiled source
`Robust_synchronization_of_time-fractional_memristive_Hopfield_neural_networks.tex`).

1. **External bias index in eq. (3.2) (line 366)**:
   - **Preprint statement**: In the first component of the vector field $F(g)$ in eq. (3.2),
     the external input of the $i$-th neuron is printed as $J_1$ rather than $J_i$.
   - **Resolution**: Consistent with the governing system eq. (1.1) (line 196),
     `Papers.arxiv_2510_20949.networkVectorField` uses the $i$-th coordinate `params.bias i`
     ($J_i$).

2. **Cauchy–Schwarz dimension factors in eq. (3.13), eq. (3.18), eq. (4.2), eq. (4.12), and eq. (4.11) (lines 458, 488, 539, 616, 620)**:
   - **Preprint statement**: In eq. (3.13) and eq. (3.18), the activation-synaptic contribution
     $\sum_{j=1}^m w_{ij} f_j(u_j)$ is bounded in terms of $\beta$ without a $\sqrt{m}$ factor,
     which propagates into $B_\alpha$ in eq. (4.2) (line 539). Similarly, in Corollary 4.2
     (eq. (4.12) line 620 and eq. (4.11) line 616), $\sum_{j=1}^m w_{ij} f_j(u_j)$ and
     $\sum_{\ell=1}^m (w_{i\ell} - w_{j\ell}) f_\ell(u_\ell)$ are bounded by $\beta W$ and
     $2\beta W$ rather than $m \beta W$ and $2 m \beta W$.
   - **Witness & resolution**: For $m = 2$, taking $w_{0\ell} = 1$, $w_{1\ell} = -1$ ($W = 1$),
     and $f_\ell(u_\ell) = 1$ ($\beta = 1$) gives
     $\sum_{\ell=0}^1 (w_{0\ell} - w_{1\ell}) f_\ell(u_\ell) = 4 = 2 m \beta W > 2 = 2 \beta W$,
     verified in `Papers.arxiv_2510_20949.erratum_fixedWeight_synaptic_gap_two_neurons`.
     Accordingly, `FmHHNNParams.lyapunovRhs`, `FmHHNNParams.absorbingRadiusSq`,
     `FmHHNNParams.syncNumerator`, `FmHHNNParams.fixedWeightAbsorbingRadiusSq`, and
     `FmHHNNParams.fixedWeightSyncThreshold` include the exact $\sqrt{m}$ and $m$ factors.

3. **Boundedness of initial synaptic weights $w^0$ in Theorem 3.2 (lines 481–510)**:
   - **Preprint statement**: Theorem 3.2 states that the ball $B_\alpha^* \subset \mathbb{R}^{m+1}$
     in the $(u, \rho)$-coordinates is an absorbing set in the sense that for any bounded subset
     $B \subset \mathbb{R}^{m+1}$, there exists $T_0 > 0$ such that
     $(u(t; g^0), \rho(t; g^0)) \in B_\alpha^*$ for all $t > T_0$ and all $(u^0, \rho^0) \in B$.
   - **Resolution**: In the energy bound eq. (3.16) (line 454), the transient term carries the
     initial synaptic weight norm $W_0(w^0) = \bigl(\max_i \sum_{j=1}^m (w_{ij}^0)^2\bigr)^{1/2}$. Thus a
     single uniform entry time $T_0$ holds across all initial states $g^0 = (u^0, w^0, \rho^0)$
     lying in any bounded subset $B \subset X = \mathbb{R}^{m(1+m)+1}$ of the full state space
     (where both $(u^0, \rho^0)$ and $w^0$ are bounded), as formalized in
     `exists_absorbing_set_network`, `exists_full_absorbing_set_network`, and
     `globallyDissipative_network`.

4. **Prefactor $\sqrt{\Gamma(\alpha)}$ and non-degeneracy in Theorem 4.1 (eq. (4.2), line 539) and Corollary 4.2 (eq. (4.11), line 616)**:
   - **Preprint statement**: In the step from line 603 to line 604, the factor $\Gamma(\alpha)$
     multiplying $B_\alpha^2 / (a - \frac{1}{2}k\eta^2 + mP)^2$ is omitted when taking square
     roots, resulting in $P_\alpha^*(\varepsilon) = B_\alpha / (m\varepsilon)$ in eq. (4.2)
     (and $\hat{P}_\alpha(\varepsilon)$ in eq. (4.11)), and strict positivity / strict
     antitonicity in $\alpha \in (0, 1)$ (line 545 & line 608) is stated without excluding the
     degenerate zero-heterogeneity case $a^* = k\eta^* = \beta = J^* = 0$.
   - **Witness & resolution**: Since $\Gamma(\alpha) > 1$ for every $\alpha \in (0, 1)$,
     `Papers.arxiv_2510_20949.erratum_syncThreshold_missing_sqrt_gamma` proves
     $P_\alpha^*(\varepsilon) / \sqrt{\Gamma(\alpha)} < P_\alpha^*(\varepsilon)$ whenever
     $0 < a^* + k\eta^* + \beta + J^*$. Both `FmHHNNParams.syncThreshold` and
     `FmHHNNParams.fixedWeightSyncThreshold` retain the $\sqrt{\Gamma(\alpha)}$ prefactor, and
     `syncThreshold_strictAntiOn_alpha` includes the explicit non-degeneracy hypothesis
     $0 < a^* + k\eta^* + \beta + J^*$.

5. **Order specialization $\alpha \in [1/2, 1)$ in Corollary 4.2 (line 633)**:
   - **Preprint statement**: Line 633 writes $L(\alpha)$ with $\sqrt{\pi}$ in place of
     $\Gamma(\alpha)$ for $\alpha \in [1/2, 1)$.
   - **Resolution**: Because $\Gamma(1/2) = \sqrt{\pi}$ and $\Gamma$ is strictly decreasing on
     $(0, 1]$, equality holds at $\alpha = 1/2$ (`fixedWeightAbsorbingRadiusSq_one_half`), while
     for $\alpha \in [1/2, 1)$ one obtains the uniform upper bounds $L(\alpha) \le L(1/2)$
     (`fixedWeightAbsorbingRadiusSq_le_one_half`) and
     $\hat{P}_\alpha(\varepsilon) \le \hat{P}_{1/2}(\varepsilon)$
     (`fixedWeightSyncThreshold_le_one_half`).

## Source & Attribution

- **Title**: *Robust Synchronization of Time-Fractional Memristive Hopfield Neural Networks*
- **Author(s)**: Yuncheng You
- **Copyright**: Copyright © 2025 Yuncheng You (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2510.20949v2 (`arXiv:2510.20949v2`); arXiv math.AP (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Mathematical coverage**: Formalizes all definitions, preliminary fractional calculus lemmas,
  dissipativity and global existence theorems, and robust synchronization theorems across
  Sections 2, 3, and 4 of `arXiv:2510.20949` (`Robust_synchronization_of_time-fractional_memristive_Hopfield_neural_networks.tex`).
- **Discrepancy notes**: Five minor formula/quantifier discrepancies in the preprint are
  documented alongside compiling Lean counterexample witnesses in
  `## Formalization Notes`.

## Module Structure

- `Papers/arxiv-2510.20949.lean`: Root barrel exporting all paper modules.
- `Papers/arxiv-2510.20949/Model.lean`:
  - Section 2 fractional preliminaries: Alikhanov's quadratic Caputo inequality (Lemma 2.1),
    fractional Gronwall inequality (Lemma 2.2), global continuation under dissipative bounds
    (Lemma 2.3), absorbing sets and global dissipativity (Definition 2.4), parameter-scaled
    Young's inequality (eq. (2.10)), and synchronous degree / robust synchronizability
    (Definition 2.5).
  - Section 3 `fmHHNN` state space `NetworkState m`, parameter bundle `FmHHNNParams m`, standing
    dissipativity assumptions `StandingAssumptions p`, vector field `networkVectorField`, Caputo
    solution predicates `IsNetworkSolutionOn` / `IsGlobalNetworkSolution`, and a concrete
    non-degenerate two-neuron witness `sampleTwoNeuronNetwork`.
- `Papers/arxiv-2510.20949/EnergyEstimates.lean`:
  - Local Lipschitz continuity of `networkVectorField`, synaptic weight decay bound, and the
    Lyapunov Caputo differential inequality $D_c^\alpha V(t) + \delta V(t) \le C_2(W_0)$.
- `Papers/arxiv-2510.20949/GlobalDissipativity.lean`:
  - **Theorem 3.1**: unique global Caputo solutions `existsUnique_global_network_solution`
    and `globalNetworkSolution`.
  - **Theorem 3.2**: absorbing ball `absorbingBall`, full-state absorbing set
    `fullStateAbsorbingSet`, ultimate absorption `eventually_in_absorbingBall`, and global
    dissipativity `globallyDissipative_network`.
- `Papers/arxiv-2510.20949/Synchronization.lean`:
  - Pairwise state-gap Caputo equation and quadratic energy bound, coupling threshold
    `FmHHNNParams.syncThreshold` ($P_\alpha^*(\varepsilon)$), antitonicity
    `syncThreshold_antitoneOn_alpha` and strict antitonicity `syncThreshold_strictAntiOn_alpha`
    in $\alpha \in (0, 1)$, and **Theorem 4.1**: `limsup_gap_le_of_nonneg`,
    `limsup_gap_lt_of_gt_syncThreshold`, `synchronousDegree_lt_of_gt_syncThreshold`, and
    `robustSynchronizable_fmHHNN`.
- `Papers/arxiv-2510.20949/FixedWeightDynamics.lean`:
  - State space `FixedWeightState m`, vector field `fixedWeightVectorField`, local Lipschitz
    continuity, Lyapunov energy bound, and unique global Caputo solutions
    `existsUnique_global_fixedWeight_solution` / `globalFixedWeightSolution` for static synaptic
    weights $w_{ij}$.
- `Papers/arxiv-2510.20949/FixedWeightSynchronization.lean`:
  - **Corollary 4.2**: fixed-weight absorbing radius squared
    `FmHHNNParams.fixedWeightAbsorbingRadiusSq` ($L(\alpha)$), threshold
    `FmHHNNParams.fixedWeightSyncThreshold` ($\hat{P}_\alpha(\varepsilon)$), ultimate absorption
    `eventually_in_fixedWeightAbsorbingBall`, robust synchronizability
    `robustSynchronizable_fixedWeight`, and the $\alpha \in [1/2, 1)$ evaluation and upper bounds
    (`fixedWeightAbsorbingRadiusSq_one_half`, `fixedWeightAbsorbingRadiusSq_le_one_half`,
    `fixedWeightSyncThreshold_le_one_half`).

Reusable fractional calculus infrastructure developed for this formalization lives in
`PaperLib/Analysis/FractionalCalculus/{AlikhanovInequality,CaputoContinuation,CaputoODE,CaputoVolterra}.lean`.

## Source-to-Lean Correspondence

| Preprint item (`arXiv:2510.20949`) | Lean declaration (`Papers.arxiv_2510_20949.*`) |
|:--- |:--- |
| Lemma 2.1 (eq. `(2.1)`) | `alikhanov_quadratic_le` |
| Lemma 2.2 (eqs. `(2.2)`–`(2.3)`) | `fractional_gronwall_le`, `fractional_gronwall_lt` |
| Lemma 2.3 (eq. `(2.9)`) | `caputo_global_existence_of_dissipative_bound` |
| Definition 2.4 | `IsAbsorbingSet`, `IsGloballyDissipative` |
| Young's inequality (eq. `(2.10)`) | `young_inequality_scaled`, `young_inequality_quad` |
| Definition 2.5 (eq. `(2.11)`) | `synchronousDegree`, `IsRobustSynchronizable` |
| `fmHHNN` model (eqs. `(1.1)`–`(3.3)`) | `NetworkState`, `FmHHNNParams`, `StandingAssumptions`, `networkVectorField`, `IsGlobalNetworkSolution` |
| Theorem 3.1 | `existsUnique_global_network_solution`, `globalNetworkSolution` |
| Theorem 3.2 (eq. `(3.18)`) | `absorbingBall`, `fullStateAbsorbingSet`, `eventually_in_absorbingBall`, `exists_absorbing_set_network`, `exists_full_absorbing_set_network`, `globallyDissipative_network` |
| Theorem 4.1 (eqs. `(4.2)`–`(4.3)`) | `FmHHNNParams.syncThreshold`, `syncThreshold_antitoneOn_alpha`, `syncThreshold_strictAntiOn_alpha`, `limsup_gap_lt_of_gt_syncThreshold`, `synchronousDegree_lt_of_gt_syncThreshold`, `robustSynchronizable_fmHHNN` |
| Corollary 4.2 (eqs. `(4.11)`–`(4.12)`) | `FmHHNNParams.fixedWeightAbsorbingRadiusSq`, `FmHHNNParams.fixedWeightSyncThreshold`, `eventually_in_fixedWeightAbsorbingBall`, `synchronousDegree_lt_of_gt_fixedWeightSyncThreshold`, `robustSynchronizable_fixedWeight` |
| $\alpha \in [1/2, 1)$ specialization (line 633) | `fixedWeightAbsorbingRadiusSq_one_half`, `fixedWeightAbsorbingRadiusSq_le_one_half`, `fixedWeightSyncThreshold_le_one_half` |
