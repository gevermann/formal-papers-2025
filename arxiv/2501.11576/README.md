# Riemannian Optimization for Holevo Capacity (`arXiv:2501.11576v1`)

Lean 4 formalization of *Riemannian Optimization for Holevo Capacity* by Chengkai Zhu, Renfeng Peng, Bin Gao, and Xin Wang (`arXiv:2501.11576v1`, `quant-ph`, 2025).

## Formalization Notes

The notes below record three mathematical statement discrepancies identified while formalizing Chengkai Zhu, Renfeng Peng, Bin Gao, and Xin Wang, *Riemannian Optimization for Holevo Capacity* (`arXiv:2501.11576v1`, `arxiv_v1.tex`), together with compiling Lean 4 counterexamples on genuine quantum channels and ensembles and the corresponding amended statements.

### 1. Section III, Proposition 1 (`prop:qq_de`), Simplex Riemannian Gradient

- **Source location**: `arXiv:2501.11576v1` (`arxiv_v1.tex`, Section III, Proposition 1, lines 143–152).
- **Source statement**: Under the product Riemannian metric $\langle \dot{m}_0, \dot{m}_1 \rangle_m = \sum_{i=0}^{d_A^2-1} (\dot{p}_i \dot{q}_i + \langle \dot{\psi}_i \mid \dot{\phi}_i \rangle)$ on $\mathrm{T}_p \Delta_+^{d_A^2-1} \times \prod_i \mathrm{T}_{\ket{\psi_i}} \mathrm{S}^{d_A-1}$ (line 124), where $\mathrm{T}_p \Delta_+^{d_A^2-1} = \{\dot{p} \in \mathbb{R}^{d_A^2} : \sum_i \dot{p}_i = 0\}$ and $[\mathrm{Proj}_p(x)]_i = x_i - \sum_{j=0}^{d_A^2-1} x_j / d_A^2$ (line 133), Proposition 1 prints the simplex component of $\mathrm{grad}\,f_{\mathcal{N}}(m)$ as $[\mathrm{grad}\,f_{\mathcal{N}}(m)]_0 = q$ with
  $$q_j = 1 - D(\sigma_j \Vert \sigma) + p_j\Bigl(\sum_{k=0}^{d_A^2-1} p_k D(\sigma_k \Vert \sigma) - 1\Bigr).$$
- **Note**: The printed vector $q$ is the Riemannian gradient under the Fisher–Rao metric $\langle \dot{p}, \dot{q}\rangle_p^{\mathrm{FR}} = \sum_j \dot{p}_j \dot{q}_j / p_j$ (in natural-logarithm units), rather than the Euclidean simplex metric and orthogonal projection $\mathrm{Proj}_p$ defined in lines 124 and 133. In particular, $q$ does not lie in $\mathrm{T}_p \Delta_+^{N-1}$ because $\sum_{j=0}^{N-1} q_j \ne 0$ in general:
  - **Counterexample (`N = 2`, qubit identity channel)**: Taking $\mathcal{N} = \mathrm{id}_2$ (`QuantumChannel.id (Fin 2)`), $p = (1/4, 3/4)$, $|\psi_0\rangle = |0\rangle$, and $|\psi_1\rangle = |1\rangle$ (`qubitBasisEnsemble`), we have $D(\sigma_0 \Vert \sigma) = 2$ and $D(\sigma_1 \Vert \sigma) = \log_2(4/3)$, so $\sum_{j=0}^1 q_j = -1/2 - \frac{1}{4}\log_2(4/3) < 0$. Formalized in [`Counterexamples.lean`](Papers/arxiv_2501_11576/Counterexamples.lean) (`sum_printedProp1SimplexGrad_example_ne_zero`, `printedProp1SimplexGrad_example_ne_rgrad`).
- **Formalized statement**: Under the Euclidean simplex metric and orthogonal projection $\mathrm{Proj}_p$ of Section III, the exact simplex component of $\mathrm{grad}\,f_{\mathcal{N}}(m)$ is
  $$[\mathrm{grad}\,f_{\mathcal{N}}(m)]_0(j) = -D(\sigma_j \Vert \sigma) + \frac{1}{N}\sum_{r=0}^{N-1} D(\sigma_r \Vert \sigma),$$
  which sums to $0$ (`holevoCostRGrad_fst_apply` and `holevoCostRGrad_fst_sum_eq_zero` in [`HolevoGradients.lean`](Papers/arxiv_2501_11576/HolevoGradients.lean)).

### 2. Section III, Corollary 2, Classical-Quantum Channel Simplex Gradient

- **Source location**: `arXiv:2501.11576v1` (`arxiv_v1.tex`, Section III, Corollary 2, lines 238–243).
- **Source statement**: For a classical-quantum channel $\Phi : x \mapsto \rho_x$ and $\rho = \sum_x p_x \rho_x$, Corollary 2 prints
  $$\big[\mathrm{grad}\,f_{\Phi}(p)\big]_x = 1 - D(\rho_x \Vert \rho) + p_x\Bigl(\sum_j p_j D(\rho_x \Vert \rho) - 1\Bigr).$$
- **Note**: In addition to inheriting the Fisher–Rao simplex expression from Proposition 1 rather than the Euclidean simplex metric of Section III, the inner sum prints $D(\rho_x \Vert \rho)$ instead of $D(\rho_j \Vert \rho)$. On the binary classical-quantum channel mapping $0 \mapsto |0\rangle\langle 0|$ and $1 \mapsto |1\rangle\langle 1|$ at $p = (1/4, 3/4)$, the printed coordinates again sum to $-1/2 - \frac{1}{4}\log_2(4/3) < 0$ and disagree with the Euclidean simplex gradient. Formalized in [`Counterexamples.lean`](Papers/arxiv_2501_11576/Counterexamples.lean) (`sum_printedCor1CQGrad_example_ne_zero`, `printedCor1CQGrad_example_ne_cqHolevoRGrad`).
- **Formalized statement**: Under the Euclidean simplex metric and projection of Section III,
  $$\big[\mathrm{grad}\,f_{\Phi}(p)\big]_x = -D(\rho_x \Vert \rho) + \frac{1}{|\mathcal{X}|}\sum_{y \in \mathcal{X}} D(\rho_y \Vert \rho)$$
  (`cqHolevoRGrad_apply` in [`HolevoGradients.lean`](Papers/arxiv_2501_11576/HolevoGradients.lean)).

### 3. Section III, Proposition 3 (`prop:2copy_qq_de`), Tensor-Product Sphere Gradient

- **Source location**: `arXiv:2501.11576v1` (`arxiv_v1.tex`, Section III, Proposition 3, lines 266–274).
- **Source statement**: For quantum channels $\mathcal{N}_{A \to B}, \mathcal{N}'_{A' \to B'}$ and pure-state ensembles $\{p_i, \ket{\psi_i}\}, \{q_j, \ket{\phi_j}\}$, Proposition 3 prints
  $$\mathrm{grad}\,f_{\mathcal{N}\otimes\mathcal{N}'}(\ket{\psi_i}\otimes\ket{\phi_j}) = \mathrm{grad}\,f_{\mathcal{N}}(\ket{\psi_i})\otimes (1 - q_j)\ket{\psi_j} + (1 - p_i)\ket{\psi_i}\otimes \mathrm{grad}\,f_{\mathcal{N}'}(\ket{\phi_j}).$$
- **Note**: Because the joint ensemble probability of $\ket{\psi_i} \otimes \ket{\phi_j}$ is $p_i q_j$ and both $\log_2(\sigma \otimes \sigma') - \log_2(\sigma_i \otimes \sigma'_j)$ and $D(\sigma_i \otimes \sigma'_j \Vert \sigma \otimes \sigma')$ decompose additively across the tensor factors, the prefactor $2 p_i q_j$ splits as $(2 p_i) \cdot q_j$ on the first factor and $p_i \cdot (2 q_j)$ on the second factor, yielding scalar weights $q_j$ and $p_i$ rather than $(1 - q_j)$ and $(1 - p_i)$ (and $\ket{\phi_j}$ in place of $\ket{\psi_j}$ in the first term):
  - **Counterexample (two qubit depolarizing channels $\mathcal{D}_{1/2}^{(2)} \otimes \mathcal{D}_{1/2}^{(2)}$)**: Taking $\mathcal{N} = \mathcal{N}' = \mathcal{D}_{1/2}^{(2)}$ (`qubitDepolHalf`, whose outputs are strictly positive definite everywhere) and $m_1 = m_2$ with weights $(3/8, 5/8)$ and non-stationary unit vectors (`qubitSkewEnsemble`), the single-copy sphere gradient $g_0 = [\mathrm{grad}\,f_{\mathcal{N}}(m_1)]_0$ is nonzero, and at $(i, j) = (0, 0)$ the true product-channel gradient equals $\frac{3}{8}(g_0 \otimes |\psi_0\rangle + |\psi_0\rangle \otimes g_0)$ whereas the printed formula gives $\frac{5}{8}(g_0 \otimes |\psi_0\rangle + |\psi_0\rangle \otimes g_0)$. Formalized in [`Counterexamples.lean`](Papers/arxiv_2501_11576/Counterexamples.lean) (`printedProp2KronSndGrad_example_ne_rgrad`).
- **Formalized statement**:
  $$[\mathrm{grad}\,f_{\mathcal{N}\otimes\mathcal{N}'}(m_1 \otimes m_2)]_{(i, j)} = q_j \bigl([\mathrm{grad}\,f_{\mathcal{N}}(m_1)]_i \otimes \ket{\phi_j}\bigr) + p_i \bigl(\ket{\psi_i} \otimes [\mathrm{grad}\,f_{\mathcal{N}'}(m_2)]_j\bigr)$$
  (`holevoCostRGrad_kronecker_snd_apply` in [`HolevoGradients.lean`](Papers/arxiv_2501_11576/HolevoGradients.lean)), which still satisfies $q_j + p_i \le 2$ and therefore preserves the $2\varepsilon$-stationarity bound on line 275 (`norm_holevoCostRGrad_kronecker_snd_le_two_mul`).

## Source & Attribution

- **Title**: *Riemannian Optimization for Holevo Capacity*
- **Author(s)**: Chengkai Zhu, Renfeng Peng, Bin Gao, Xin Wang
- **Copyright**: Copyright © 2025 Chengkai Zhu, Renfeng Peng, Bin Gao, Xin Wang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2501.11576 (`arXiv:2501.11576v1`); arXiv quant-ph (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Foundations

All formalizable mathematical definitions, constructions, intermediate lemmas, propositions, corollaries, algorithmic descent and complexity properties, and analytical channel formulas across Sections I–IV of `arXiv:2501.11576v1` are formalized and proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero custom axioms, zero `sorry`s, and zero open-conjecture hypotheses (empirical wall-clock timing tables and SDP solver comparisons in Section IV are scoped to the underlying channel models and exact capacity theorems):

- **Sections I–II (Quantum states, entropies, Holevo capacity, and classical capacity)**: Base-2 von Neumann entropy $H(\rho) = -\mathrm{Tr}(\rho \log_2 \rho)$, binary entropy $h_2(p)$, quantum relative entropy $D(\rho \Vert \sigma)$, Donald's identity, tensor-product additivity under Kronecker products, Holevo capacity $\chi(\mathcal{N})$, superadditivity $\chi(\mathcal{N}_1) + \chi(\mathcal{N}_2) \le \chi(\mathcal{N}_1 \otimes \mathcal{N}_2)$, and regularized classical capacity $C(\mathcal{N}) = \lim_{n \to \infty} \frac{1}{n} \chi(\mathcal{N}^{\otimes n})$ established via Fekete's subadditive lemma (`tendsto_classicalCapacity`, `holevoChi_le_classicalCapacity`).
- **Section III (Product manifold geometry, pure-state reduction, Riemannian gradients, and RGD)**:
  - Smooth product manifold $\mathcal{M}_{d_A^2+1} = \Delta_+^{d_A^2-1} \times (\mathrm{S}^{d_A-1})^{d_A^2}$, tangent bundle $\mathrm{T}_m \mathcal{M}_{d_A^2+1}$, product Riemannian metric $\langle \cdot, \cdot \rangle_m$, orthogonal tangent projections, and first-order product retraction $\mathrm{R}_m$.
  - Pure-state ensemble reduction via spectral decomposition, Carathéodory cardinality reduction to at most $d_A^2$ pure states, positive-weight padding onto $\mathcal{M}_{d_A^2+1}$, and exact global attainment $\chi(\mathcal{N}) = -\min_{m \in \mathcal{M}_{d_A^2+1}} f_{\mathcal{N}}(m)$ (`exists_isMinOn_holevoCost`, `holevoChi_eq_neg_sInf_holevoCost`).
  - Trace-entropy Fréchet calculus, Euclidean partial gradients $\partial_p \bar{f}_{\mathcal{N}}$ and $\partial_{\psi_i} \bar{f}_{\mathcal{N}}$, and repaired closed-form Riemannian gradients for general channels (`prop:qq_de`), classical-quantum channels (Corollary 2), and tensor product channels (`prop:2copy_qq_de`, preserving the $2\varepsilon$-stationarity bound on product states).
  - Algorithm 1 (RGD): first-order criticality, depolarizing channel regularization $\mathcal{N}' = (1-\delta)\mathcal{N} + \delta\mathcal{D}$ ensuring global smoothness on $\mathcal{M}_N$, Armijo backtracking stepsize existence, monotone cost decrease, valid Holevo and classical capacity lower bounds at every iterate, and $\mathcal{O}(1/\epsilon^2)$ iteration complexity.
- **Section IV (Analytical capacity benchmarks and channel families)**:
  - $d$-dimensional depolarizing channel $\mathcal{D}_\lambda^{(d)}$ and King's analytical formula (`Eq:holevocap_depo`).
  - Classical-quantum channels $\Phi : \mathcal{X} \to \mathcal{D}(B)$ and Holevo's binary pure-state capacity formula $h_2((1 + |\langle \varphi_0 \mid \varphi_1 \rangle|) / 2)$.
  - Entanglement-breaking channels and rank-one Kraus representation $K_i = |w_i\rangle\langle v_i|$, qubit Pauli channels (including $(p_X, p_Y, p_Z) = (1/7, 1/10, 1/4)$), Wang–Duan qutrit channel $\mathcal{N}_\alpha$ with exact capacity $\chi(\mathcal{N}_\alpha) = 1$, and depolarized composition $\mathcal{D}_\lambda^{(3)} \circ \mathcal{N}_\alpha$.

## Section-to-Module Mapping

| Source section | Lean module | Main declarations |
|:--- |:--- |:--- |
| Umbrella | [`Papers/arxiv-2501.11576.lean`](Papers/arxiv_2501_11576/) | Re-exports all modules below in `namespace Papers.arxiv_2501_11576` |
| Sections I–II (`Eq:classical_cap`, `def:holevo_cap`) | [`QuantumChannels.lean`](Papers/arxiv_2501_11576/QuantumChannels.lean) | `entropy2`, `binEntropy2`, `relEntropy2Real`, `donald_identity`, `entropy2_kronecker`, `relEntropy2Real_kronecker`, `holevoChi`, `holevoChi_add_le_kronecker`, `channelKronPow`, `classicalCapacity`, `tendsto_classicalCapacity`, `holevoChi_le_classicalCapacity` |
| Section III (`Eq:Riemannian_gradient`, `Eq:retraction`, `fig:optim_manifold`) | [`ProductManifold.lean`](Papers/arxiv_2501_11576/ProductManifold.lean) | `OpenSimplex`, `SimplexTangent`, `simplexProj`, `simplexRetract`, `PureStateSphere`, `SphereTangent`, `sphereProjReal`, `sphereRetract`, `HolevoManifold`, `HolevoSearchSpace`, `HolevoTangent`, `holevoInner`, `holevoRGrad`, `holevoRetract` |
| Section III (`Eq:holevo_cap_pure`, pure-state reduction) | [`PureStateReduction.lean`](Papers/arxiv_2501_11576/PureStateReduction.lean) | `holevoCost`, `exists_pure_ensemble_ge`, `exists_pure_ensemble_card_le_sq`, `exists_holevoSearchSpace_ge`, `exists_isMinOn_holevoCost`, `holevoChi_eq_neg_sInf_holevoCost` |
| Section III (`Eq:dir_de`, `Eq:f1_deri`, `Eq:f2_deri`) | [`HolevoCalculus.lean`](Papers/arxiv_2501_11576/HolevoCalculus.lean) | `hasDerivAt_inner_self_apply`, `hasFDerivAt_re_trace_mul_log`, `holevoCostF1`, `holevoCostF2`, `holevoCostAmbient`, `holevoEucGradP`, `holevoEucGradPsi`, `hasDerivAt_holevoCostAmbient_retract` |
| Section III (`prop:qq_de`, Corollary 2, `prop:2copy_qq_de`) | [`HolevoGradients.lean`](Papers/arxiv_2501_11576/HolevoGradients.lean) | `holevoCostRGrad`, `hasDerivAt_holevoCost_retract`, `holevoCostRGrad_fst_apply`, `holevoCostRGrad_snd_apply`, `cqQuantumChannel`, `cqHolevoRGrad`, `cqHolevoRGrad_apply`, `kronHolevoManifold`, `holevoCostRGrad_kronecker_snd_apply`, `norm_holevoCostRGrad_kronecker_snd_le_two_mul` |
| Section III (`alg: RGD`, regularization, complexity) | [`RiemannianDescent.lean`](Papers/arxiv_2501_11576/RiemannianDescent.lean) | `IsCriticalPoint`, `regChannel`, `regChannel_posDef`, `SatisfiesArmijo`, `exists_armijo_stepsize`, `rgdStep`, `rgdIter`, `holevoCost_rgdIter_antitone`, `neg_holevoCost_rgdIter_le_holevoChi`, `rgd_iteration_complexity_bound` |
| Section IV (`Eq:holevocap_depo`, cq channels) | [`DepolarizingAndCQ.lean`](Papers/arxiv_2501_11576/DepolarizingAndCQ.lean) | `depolarizingChannel`, `depolarizingCapFormula`, `holevoChi_depolarizingChannel`, `cqChannel`, `holevoChi_cqChannel_eq`, `entropy2_convex_comb_pureState`, `holevoChi_binaryPureCQChannel` |
| Section IV (entanglement-breaking, Pauli, Wang–Duan) | [`ChannelExamples.lean`](Papers/arxiv_2501_11576/ChannelExamples.lean) | `IsSeparableBipartite`, `IsEntanglementBreaking`, `rankOneKrausChannel`, `isEntanglementBreaking_rankOneKrausChannel`, `pauliChannel`, `pauliBenchmarkChannel`, `wangDuanChannel`, `holevoChi_wangDuanChannel_eq_one`, `depolarizedWangDuanChannel` |
| Section III (discrepancy counterexamples) | [`Counterexamples.lean`](Papers/arxiv_2501_11576/Counterexamples.lean) | `printedProp1SimplexGrad`, `sum_printedProp1SimplexGrad_example_ne_zero`, `printedCor1CQGrad`, `sum_printedCor1CQGrad_example_ne_zero`, `printedProp2KronSndGrad`, `printedProp2KronSndGrad_example_ne_rgrad` |
