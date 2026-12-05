# Quantum Geometry Insights in Deep Learning (`arXiv:2503.02655v1`)

Lean 4 formalization of Noémie C. Combe, *Quantum Geometry insights in Deep Learning*
(`arXiv:2503.02655v1`), proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Formalization Notes

1. **Rank condition for additivity (convexity) of the Wishart cone and CAH cone coincidence (`Theorem 1`, `main.tex`, Section 1.1 line 57 and Section 3.2 lines 342, 389–401; `Theorem 2`, `main.tex`, Section 1.1 lines 66–88 and Section 3.2 lines 421–436)**:
   - **Statement in source**: Theorem 1 asserts for general dimensions $m, n$ that the space $\mathcal{W}_{n,m} = \{ W W^T \mid W \in \mathbb{R}^{n \times m} \}$ forms a convex symmetric cone consisting of all positive semidefinite $n \times n$ matrices of rank at most $\min(n, m)$, arguing in lines 397–401 that the sum $\Sigma_1 + \Sigma_2 = W_1 W_1^T + W_2 W_2^T$ of two elements remains positive semidefinite and hence lies in the space. Likewise, Theorem 2 (`main.tex`, lines 66–88 and 421–436) omits the dimension hypothesis $n \le m$ when asserting that $\mathcal{W}_{n,m}$ forms a convex cone of positive semidefinite matrices coinciding with the Connes–Araki–Haagerup (CAH) cone associated with a finite-dimensional von Neumann algebra.
   - **Note**: While $\mathcal{W}_{n,m} = \{ \Sigma \in \mathrm{PSD}_n(\mathbb{R}) \mid \mathrm{rank}(\Sigma) \le \min(n, m) \}$ holds for all $n, m$, closure under addition fails whenever $1 \le m < n$ because the rank of a sum of two rank-$\le m$ positive semidefinite matrices can exceed $\min(n, m) = m$; in this regime $\mathcal{W}_{n,m}$ is neither convex nor equal to the full positive semidefinite / CAH cone $\mathcal{P}_{\mathrm{CAH}}(M_n(\mathbb{R}))$. For $n = 2, m = 1$, both $\Sigma_1 = \mathrm{diag}(1, 0)$ and $\Sigma_2 = \mathrm{diag}(0, 1)$ lie in $\mathcal{W}_{2,1}$, whereas $\Sigma_1 + \Sigma_2 = I_2$ has $\mathrm{rank}(I_2) = 2 > 1 = \min(2, 1)$ and therefore $\Sigma_1 + \Sigma_2 \notin \mathcal{W}_{2,1}$.
   - **Formalization**: `Papers.arxiv_2503_02655.errataCounterexample_wishartCone_not_add_closed` (`ErrataCounterexamples.lean`) verifies this counterexample for $n = 2, m = 1$. `Papers.arxiv_2503_02655.mem_wishartCone_iff_posSemidef_and_rank_le` (`WishartGeometry.lean`) establishes the exact characterization for all $n, m$, `Papers.arxiv_2503_02655.wishartCone_add_closed_iff` proves that $\mathcal{W}_{n,m}$ is closed under addition if and only if $n \le m$, $n = 0$, or $m = 0$, and `Papers.arxiv_2503_02655.wishartPointedCone` bundles $\mathcal{W}_{n,m}$ as a `PointedCone` in the full-rank regime $n \le m$. For Theorem 2, `Papers.arxiv_2503_02655.wishartCone_eq_cahConeSetReal` and `Papers.arxiv_2503_02655.mem_wishartCone_iff_ofReal_mem_cahConeSetComplex` (`ConnesArakiHaagerup.lean`) add the explicit dimension hypothesis $n \le m$ to establish the coincidence of $\mathcal{W}_{n,m}$ with the real and complex CAH cones.

2. **Typographical notation notes in `Theorem 1` (`main.tex`, lines 56 and 382)**:
   - Line 56 writes $\Sigma = W W^T \sim \mathcal{N}_n(m, I)$ where $W_n(m, I)$ (Wishart distribution, as in line 371 and Theorem 2 line 76) is intended.
   - Line 382 writes $\lambda \Sigma = (\lambda W)(\lambda W)^T$ for $\lambda > 0$ instead of $(\sqrt{\lambda} W)(\sqrt{\lambda} W)^T = \lambda \Sigma$; `Papers.arxiv_2503_02655.smul_mem_wishartCone` formalizes positive homogeneity with $\sqrt{\lambda} W$.

## Source & Attribution

- **Title**: *Quantum Geometry insights in Deep Learning*
- **Author(s)**: Noémie C. Combe
- **Copyright**: Copyright © 2025 Noémie C. Combe (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2503.02655 (`arXiv:2503.02655v1`); arXiv cs.LG (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All definitions, propositions, theorems, and examples in this formalization are proved in Lean 4
under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with no additional
axioms.

The formalization covers all compiled mathematical sections of `arXiv:2503.02655v1`:

1. **Boltzmann Machines and Energy-Based Models (Sections 2 & 3.1.5)**: Partition functions,
   Gibbs-Boltzmann probability measures, the Gibbs variational free energy lower bound
   $\mathcal{F}(q, E) \ge -\log Z(E)$ with unique attainment at $q = p_E$, and visible-layer
   marginal free energy identities.
2. **Optimal Transport and the Monge–Ampère Equation (Section 3.1)**: Empirical data measures,
   pushforward generative models $P_\theta = T_\# P_{\mathrm{latent}}$, Jacobian density pushforward
   via change of variables, and the real Monge–Ampère equation
   $\det(D^2 \phi(x)) = \rho_0(x) / \rho_1(\nabla \phi(x))$ for $C^2$ convex potentials $\phi$.
3. **Wishart Matrices, Wishart Cones, and Monge–Ampère Domain Geometry (Theorem 1 & Section 3.2)**:
   Linear pushforward of $Z \sim \mathcal{N}(0, I_m)$ under $W \in \mathbb{R}^{n \times m}$ yielding
   $\mathcal{N}(0, W W^T)$, the Wishart probability distribution $W_n(m, I)$ with expected
   covariance $\mathbb{E}[\Sigma] = m I_n$, exact positive-semidefinite and rank characterization
   $\mathcal{W}_{n,m} = \{ \Sigma \succeq 0 \mid \mathrm{rank}(\Sigma) \le \min(n, m) \}$, sharp
   convexity criterion ($n \le m$, $n = 0$, or $m = 0$; see `## Formalization Notes` for the $1 \le m < n$ rank behavior),
   transitive $\mathrm{GL}_n(\mathbb{R})$ congruence action on the open positive definite interior
   $\Omega_n$, and the Cheng–Yau barrier $\Phi(\Sigma) = -\log \det \Sigma$ with strictly
   positive-definite Hessian metric and elliptic Monge–Ampère determinant identity.
4. **Connes–Araki–Haagerup (CAH) Cone and Quantum Geometry (Theorem 2 & Section 3.2)**: Standard
   form of finite-dimensional matrix von Neumann algebras $M_n(\mathbb{R})$ and $M_n(\mathbb{C})$
   with modular conjugation $J(A) = A^*$, self-duality under the Hilbert–Schmidt trace pairing,
   modular scaling invariance, and exact coincidence $\mathcal{W}_{n,m} = \mathcal{P}_{\mathrm{CAH}}(M_n(\mathbb{R}))$
   in the full-rank regime $n \le m$.
5. **Renormalization Group (RG) Flow, 2D Ising Model, and RBM Free Energy (Section 4)**:
   Coarse-graining pushforward measures and semigroup composition, Boltzmann entropy
   $\mathscr{S} = k_B \ln m$, Wilson's effective Hamiltonian and partition function invariance
   $Z_{\mathrm{eff}} = Z$, the 2D Ising model on an $L \times L$ lattice with global $\mathbb{Z}_2$
   spin-flip symmetry and $2 \times 2$ block-spin coarse-graining, and the exact algebraic
   marginalization theorem $\exp(-F(v)) = \sum_h \exp(-E(v, h))$ for Restricted Boltzmann Machines.

## Module Map

| File | Summary of Formalized Content |
|:--- |:--- |
| `Papers/arxiv_2503_02655.lean` | Top-level umbrella module re-exporting all submodules. |
| `Papers/arxiv_2503_02655/BoltzmannEnergy.lean` | Partition functions, Boltzmann measures, Gibbs variational free energy theorem, and latent-variable marginal free energy. |
| `Papers/arxiv_2503_02655/MongeAmpereTransport.lean` | Empirical measures, pushforward generative models, Jacobian density change of variables, and the real Monge–Ampère PDE. |
| `Papers/arxiv_2503_02655/WishartGeometry.lean` | Gaussian linear pushforwards, Wishart measure $W_n(m, I)$, Wishart cone PSD/rank characterization, convexity equivalence, and Cheng–Yau Monge–Ampère barrier geometry (`Theorem 1`). |
| `Papers/arxiv_2503_02655/ConnesArakiHaagerup.lean` | Connes–Araki–Haagerup natural positive cone of $M_n(\mathbb{R})$ and $M_n(\mathbb{C})$, Hilbert–Schmidt self-duality, modular invariance, and coincidence with the Wishart cone (`Theorem 2`). |
| `Papers/arxiv_2503_02655/RenormalizationGroup.lean` | RG coarse-graining pushforwards, Boltzmann entropy, Wilson effective Hamiltonian, 2D Ising model on $L \times L$ lattices, and exact RBM free energy factorization (`Section 4`). |
| `Papers/arxiv_2503_02655/ErrataCounterexamples.lean` | Explicit $n = 2, m = 1$ counterexample showing non-closure under addition of $\mathcal{W}_{2,1}$. |

## Building

```bash
lake build
```
