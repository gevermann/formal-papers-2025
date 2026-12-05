# Structure-Preserving Lift & Learn (`arXiv:2507.00301v2`)

Lean 4 formalization of the mathematical theory, lifting transformations, conservation laws,
perturbation bounds, constrained Operator Inference formulations, and discretized PDE benchmark
models from `arXiv:2507.00301v2`, verified under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Formalization Notes

The mathematical arguments and main results of `arXiv:2507.00301v2` hold as intended. During
formalization in Lean 4, two minor equation-level notation omissions in displayed expressions and
one parameter normalization convention were noted and resolved as follows:

1. **Absolute value bars in the middle expression of Eq. (28) (`main.tex`, lines 575–577, Section 3.4)**:
   - *Source text*: Following Proposition 1, lines 575–577 write
     $$|\Delta E_{\text{lift}}(\widehat{\mathbf{q}})| = \frac{1}{2}\widehat{\mathbf{q}}^\top (\widetilde{\mathbf{D}} - \widehat{\mathbf{D}})\widehat{\mathbf{q}} \le \frac{1}{2}\lVert \widetilde{\mathbf{D}} - \widehat{\mathbf{D}} \rVert \lVert \widehat{\mathbf{q}} \rVert^2,$$
     where $\Delta E_{\mathrm{lift}}(\widehat{\mathbf{q}}) = \frac{1}{2}\widehat{\mathbf{q}}^\top(\mathbf{\Phi}^\top\mathbf{D}\mathbf{\Phi} - \widehat{\mathbf{D}})\widehat{\mathbf{q}}$ and $\widetilde{\mathbf{D}} := \mathbf{\Phi}^\top\mathbf{D}\mathbf{\Phi}$.
   - *Formalization note*: Because the symmetric matrix difference $\widetilde{\mathbf{D}} - \widehat{\mathbf{D}}$ need not be positive semidefinite, the quadratic form $\frac{1}{2}\widehat{\mathbf{q}}^\top(\widetilde{\mathbf{D}} - \widehat{\mathbf{D}})\widehat{\mathbf{q}}$ can take negative values while $|\Delta E_{\mathrm{lift}}(\widehat{\mathbf{q}})| \ge 0$. Absolute value bars around the middle expression are omitted typographically, whereas the outer operator-norm inequality $|\Delta E_{\mathrm{lift}}(\widehat{\mathbf{q}})| \le \frac{1}{2}\lVert \widetilde{\mathbf{D}} - \widehat{\mathbf{D}} \rVert \lVert \widehat{\mathbf{q}} \rVert^2$ holds for all symmetric $\mathbf{D}$ and $\widehat{\mathbf{D}}$.
   - *Lean declarations* (`Papers/arxiv-2507.00301/EnergyConservation.lean`):
     - Counterexample to the literal unweighted sign equality on `D = -Matrix.dirichletLaplacian1D 2 1`: `Papers.arxiv_2507_00301.exists_deltaLiftedEnergy_ne_abs`.
     - Verified operator-norm bound: `Papers.arxiv_2507_00301.abs_deltaLiftedEnergy_le_opNorm` and `Papers.arxiv_2507_00301.abs_intrusiveLiftedEnergy_sub_le_opNorm`.

2. **Block weight factor of $2$ in the Klein–Gordon–Zakharov quadratic energy matrix $\mathbf{M}$ (`main.tex`, lines 817–836, Section 4.3, `\label{sec:kgz}`)**:
   - *Source text*: For the six-block real/imaginary Klein–Gordon–Zakharov state $\mathbf{y} = [\mathbf{q}_1^\top, \mathbf{q}_2^\top, \mathbf{p}_1^\top, \mathbf{p}_2^\top, \boldsymbol{\varphi}^\top, \boldsymbol{\phi}^\top]^\top \in \mathbb{R}^{6n}$ evolving under the coupled KGZ FOM and its lifted counterpart in Section 4.3 (`main.tex`, lines 817–836), the printed energy expressions write
     $$E = \frac{1}{2}\mathbf{y}^\top \mathbf{M}\mathbf{y} + \boldsymbol{\phi}^\top(\mathbf{q}_1^2 + \mathbf{q}_2^2) + \sum_{i=1}^n \frac{1}{2}(q_{1,i}^2 + q_{2,i}^2)^2, \qquad E_{\mathrm{lift}} = \frac{1}{2}\mathbf{y}^\top \mathbf{M}\mathbf{y} + \boldsymbol{\phi}^\top \mathbf{w} + \frac{1}{2}\mathbf{w}^\top\mathbf{w}$$
     with $\mathbf{M} = \mathrm{blkdiag}(\mathbf{I}_n - \mathbf{D}, \mathbf{I}_n - \mathbf{D}, \mathbf{I}_n, \mathbf{I}_n, -\mathbf{D}, \mathbf{I}_n)$.
   - *Formalization note*: In the complex-field energy of Guo and Zhuang (*Computers & Mathematics with Applications* 147 (2023), 150–163, cited in Section 4.3.1), the Langmuir wave kinetic/gradient/mass terms $\lVert \psi_t \rVert^2 + \lVert \nabla \psi \rVert^2 + \lVert \psi \rVert^2$ carry coefficient $1$ while the ion terms carry coefficient $\frac{1}{2}$ relative to $\langle \phi, |\psi|^2 \rangle + \frac{1}{2}\lVert |\psi|^2 \rVert^2$. When factored inside $\frac{1}{2}\mathbf{y}^\top \mathbf{M}\mathbf{y}$, the first four diagonal blocks carry a factor of $2$:
     $$\mathbf{M}_{\mathrm{corr}} = \mathrm{blkdiag}(2(\mathbf{I}_n - \mathbf{D}), 2(\mathbf{I}_n - \mathbf{D}), 2\mathbf{I}_n, 2\mathbf{I}_n, -\mathbf{D}, \mathbf{I}_n).$$
     Without this factor of $2$, differentiating the unweighted functional along the KGZ FOM leaves the nonzero residual $(\boldsymbol{\phi} + \mathbf{q}_1^2 + \mathbf{q}_2^2)^\top(\mathbf{q}_1 \odot \mathbf{p}_1 + \mathbf{q}_2 \odot \mathbf{p}_2)$.
   - *Lean declarations* (`Papers/arxiv_2507_00301/KleinGordonZakharovFOM.lean` and `KleinGordonZakharovROM.lean`):
     - Closed-form 2D periodic trajectory on `ZMod 2 × ZMod 2` with `D = -Matrix.periodicLaplacian2D 2` demonstrating non-conservation of the unweighted expressions (`4 + 4 tanh⁴ t` at `t = 0` vs `t = 1`): `Papers.arxiv_2507_00301.kgzPrintedFOMEnergy_kgzSoliton_one_ne_zero` and `Papers.arxiv_2507_00301.kgzPrintedLiftedEnergy_kgzSoliton_one_ne_zero` (with general residual derivative `Papers.arxiv_2507_00301.hasDerivAt_kgzPrintedFOMEnergy`).
     - Exact conservation with $\mathbf{M}_{\mathrm{corr}}$ (`kgzBlockMatrix`) for the FOM, lifted FOM, and structure-preserving Lift & Learn ROM: `Papers.arxiv_2507_00301.kgzFOMEnergy_conserved`, `Papers.arxiv_2507_00301.kgzLiftedFOMEnergy_conserved`, and `Papers.arxiv_2507_00301.kgzPerturbedLiftedEnergy_conserved`.

3. **Normalized lifting scaling parameters ($\kappa = 1$, $\bar{\kappa} = 1$) in Proposition 1 (`Defs.lean` and `EnergyConservation.lean`)**:
   - *Source text*: Sections 3.2–3.4 (`main.tex`, Proposition 1, `\label{eq:pertrubed_energy}`) introduce free scalar lifting parameters $\kappa, \bar{\kappa} \in \mathbb{R}$ in $w_1^2 = \kappa^2 g(q)$ and $w_2 = f_{\mathrm{non}}(q) / (\bar{\kappa} w_1)$, with $\frac{1}{\kappa^2}\mathbf{w}_1^\top \mathbf{w}_1$ in $E_{\mathrm{lift}}$.
   - *Formalization note*: `Defs.lean` (`energyQuadW1`, `energyQuadW2`, `liftedFOMEnergy`, `IsLiftedFOMTrajectoryOn`, `IsSpLiftROMHadamardTrajectoryOn`, `IsSpLiftROMKroneckerTrajectoryOn`, `romIntrinsicEnergy`) and `EnergyConservation.lean` (`perturbedLiftedEnergy_conserved` and related lemmas) specialize the free lifting scaling parameters in Proposition 1 to `kappa = 1` and `kappa_bar = 1`.

## Source & Attribution

- **Title**: *Structure-preserving Lift & Learn: Scientific machine learning for nonlinear conservative partial differential equations*
- **Author(s)**: Harsh Sharma, Juan Diego Draxl Giannoni, Boris Kramer
- **Copyright**: Copyright © 2026 Harsh Sharma, Juan Diego Draxl Giannoni, Boris Kramer (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2507.00301 (`arXiv:2507.00301v2`); arXiv cs.LG / cs.NA / math.NA (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Mathematical coverage**: Formalizes the algebraic and ODE structures across Sections 1–4 of
  `arXiv:2507.00301v2`:
  1. Standard Lift & Learn lifting maps, Kronecker/Khatri–Rao quadratic dynamics, and Frobenius-norm
     Operator Inference objectives (Section 2.1), together with an explicit demonstration that
     unconstrained quadratic ROMs can exhibit unbounded FOM energy error growth (Section 2.2).
  2. Space-discretized nonlinear conservative FOMs, PDE-level energy-quadratization maps
     ($w_1 = \sqrt{g(q)}$, $w_2 = f_{\mathrm{non}}(q)/\sqrt{g(q)}$), general $k$-auxiliary-variable
     quadratic lifted FOMs, and block-diagonal column-orthonormal reduction bases (Sections 3.1–3.3).
  3. Structure-preserving Lift & Learn ROMs in both Galerkin-projected Hadamard form and analytical
     Kronecker-operator form, constrained symmetric Frobenius least-squares Operator Inference
     (convexity, existence of symmetric global minimizers, and exact noiseless recovery),
     Proposition 1 (exact conservation of the perturbed lifted FOM energy $\widehat{E}_{\mathrm{lift}}$),
     intrusive projection specialization, Euclidean operator-norm bounds on $|\Delta E_{\mathrm{lift}}|$
     and lifted energy drift, Hamiltonian Operator Inference (Section 3.5), and evaluation metrics
     (Section 4).
  4. Complete FOM, lifted FOM, bidirectional lifting equivalence, structure-preserving ROM, and
     concrete finite-difference Laplacian instantiations for all three PDE families in Sections 2.2,
     3.6, and 4.1–4.3: the 1D and 2D sine–Gordon equations, the 1D nonlinear wave equation with
     exponential nonlinearity, and the coupled 2D Klein–Gordon–Zakharov equations.
- **Empirical boundary**: Empirical MATLAB simulation trajectories, CVX solver timings, and plot
  curves in Figures 2–11 of Section 4 are numerical experiments rather than mathematical statements;
  their underlying space-discretized FOMs, lifted FOMs, nonintrusive ROMs, conservation properties,
  and error/efficacy formulas are formalized here. Minor equation-level formalization notes are
  recorded in `## Formalization Notes`.

## Module Map

| Module | Description |
|:--- |:--- |
| `Papers/arxiv-2507.00301/Defs.lean` | Vector Kronecker and Khatri–Rao products, analytical Hadamard–Kronecker cross-projection operators, column-orthonormal and block-diagonal bases, FOM/ROM predicates, energy functionals, Operator Inference objectives, and error/efficacy metrics. |
| `Papers/arxiv-2507.00301/EnergyConservation.lean` | Nonlinear and lifted FOM energy conservation, Hadamard–Kronecker ROM equivalence, Proposition 1 (`perturbedLiftedEnergy_conserved`), intrusive specialization, Euclidean operator-norm perturbation bounds (`abs_deltaLiftedEnergy_le_opNorm`), and concrete `r = 2` Dirichlet-Laplacian ROM instantiation. |
| `Papers/arxiv-2507.00301/OperatorInference.lean` | Hamiltonian Operator Inference conservation, convexity and global symmetric minimizer existence / uniqueness / noiseless recovery for constrained Operator Inference, and snapshot projection error bounds. |
| `Papers/arxiv-2507.00301/WaveExamples.lean` | 1D and 2D sine–Gordon equations and 1D exponential-nonlinearity wave equation: FOM conservation, bidirectional lifting equivalence, structure-preserving ROM conservation, unconstrained ROM energy drift, and periodic / Dirichlet discrete Laplacian instantiations. |
| `Papers/arxiv-2507.00301/KleinGordonZakharovFOM.lean` | Coupled 6-block Klein–Gordon–Zakharov FOM and 7-block quadratic lifted FOM, bidirectional lifting equivalence, energy conservation, and closed-form 2D periodic trajectory analysis. |
| `Papers/arxiv-2507.00301/KleinGordonZakharovROM.lean` | 7-block structure-preserving Lift & Learn KGZ ROM, Hadamard–Kronecker equivalence, perturbed lifted energy conservation, operator-norm perturbation bound, decoupled Operator Inference objectives, and 2D discrete torus instantiation. |
| `Papers/arxiv-2507.00301.lean` | Top-level public umbrella re-exporting all modules in `namespace Papers.arxiv_2507_00301`. |
