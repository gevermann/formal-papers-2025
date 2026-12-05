# Space-Time Discretization for Barotropic Flow (`arXiv:2512.08841v1`)

Lean 4 formalization of the continuum variational formulation, mimetic space-time spectral element
discretization, algebraic reduction, single-slab and multi-slab solvability, and conservation laws
for inviscid compressible barotropic flow from Mukthesh Mahadev and Marc Gerritsma (2025).

## Source & Attribution

- **Title**: *Space-time discretization for barotropic flow stemming from a multisymplectic variational formulation*
- **Author(s)**: Mukthesh Mahadev, Marc Gerritsma
- **Copyright**: Copyright © 2025 Mukthesh Mahadev, Marc Gerritsma (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2512.08841 (`arXiv:2512.08841v1`); arXiv math.NA (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Analytical scope (Sections 2–6 and Section 7.1)**: Every continuum derivation, mimetic
  spectral-element construction, algebraic block reduction, single-slab solvability (zero-pressure,
  global fixed nonzero pressure in coercive/small-pressure/`N = 0` regimes, and local nonlinear
  pressure-coupled Picard/Banach contraction), inductive multi-slab time-stacked solution
  construction (`IsTimeStackedSolution`), conservation theorem (mass, single-slab and time-stacked
  linear and angular momentum, continuous total energy, and discrete trace-energy balance),
  polytropic equation of state, and non-degenerate continuum and discrete GLL witness is proved
  from first principles. Minor sign, transpose, and trace-jump discrepancies between intermediate
  display equations in `arXiv:2512.08841v1` Sections 5–6 and the variational weak form are repaired
  and documented with compiling counterexamples under `## Formalization Notes` below.
- **Numerical experiments scope (Section 7.2)**: The analytical benchmark parameters (`Table 4`) and
  exact affine/equilibrium and local nonlinear polytropic solutions are formalized; floating-point
  Picard simulation runs, mesh-refinement plots, and figures (which rely on compiled numerical runs
  not present in the source archive) are computational observations outside the analytical proof
  scope.

## Module Map

| Module | Contents |
| :--- | :--- |
| `Papers/arxiv_2512_08841.lean` | Root export module importing all ten paper leaves |
| `Papers/arxiv_2512_08841/LagrangianContinuum.lean` | Continuum kinematics, first-law thermodynamics, Jacobi determinant derivative, Piola–Kirchhoff stress, Euler–Lagrange equations, planar Piola identity, and gauge-pressure weak form (`§2`, `§5.1`) |
| `Papers/arxiv_2512_08841/SpaceTimeBasis.lean` | 1D/2D mimetic nodal and edge histopolant reconstructions, discrete de Rham exactness, algebraic dual bases, and $\mathbb{R}^{2+1}$ tensor-product spectral bases (`§3`, `§4`) |
| `Papers/arxiv_2512_08841/AlgebraicReduction.lean` | Incidence and temporal trace matrices, pressure-weighted mixed edge matrix $\mathbb{M}_{P_w}$, skew-symmetric discrete Piola–Kirchhoff operator $\mathbb{D}_{PK}$, mass matrices $\mathbb{M}_{\rho_0}$ and $\mathbb{M}_{\rho_0}^{-1}$, initial flow-map constraint, and unique zero-pressure solvability of the `6 × 6` system (`§5`) |
| `Papers/arxiv_2512_08841/NonzeroPressureSolvability.lean` | Temporal lifting and discrete antiderivatives, reduced `2 × 2` block-matrix equivalence, and global unique single-slab solvability for fixed nonzero gauge pressure (coercive, small-pressure, and `N = 0` regimes) (`§5.3`) |
| `Papers/arxiv_2512_08841/NonlinearPressureSolvability.lean` | Local single-slab nonlinear pressure-coupled well-posedness via Picard/Banach contraction (`ContractingWith`) for `C^1` and small-stiffness barotropic pressure laws (`§5.3`, `§7.1`) |
| `Papers/arxiv_2512_08841/NonlinearStackedSolvability.lean` | Inductive multi-slab `IsTimeStackedSolution` nonlinear pressure-coupled existence, Jacobian positivity bounds, slab-wise uniqueness, and stacked momentum conservation (`§5.3`, `§5.4`, `§6`, `§7.1`) |
| `Papers/arxiv_2512_08841/ConservationLaws.lean` | Continuous and discrete conservation of mass, linear momentum (single-step and time-stacked), angular momentum (single-step and time-stacked), continuous total energy, and inductive multi-slab `IsTimeStackedSolution` constructors with direct conservation instantiations (`§5.4`, `§6`) |
| `Papers/arxiv_2512_08841/DiscreteEnergy.lean` | Discrete element kinetic energy, boundary trace kinetic energy, spatial $L^2$ trace energy, general `(N, Nt)` work-energy balance, exact `Nt = 1` boundary momentum trace-jump decompositions on `[-1, 1]`, and exact trace-energy conservation for matching traces or $P_w = 0$ (`§6.3`) |
| `Papers/arxiv_2512_08841/PolytropicBenchmarks.lean` | Polytropic ideal-gas EOS, Section 7.1 parameters, nonlinear polytropic single-slab (`existsUnique_nonlinear_polytropic_gll`) and multi-slab (`exists_nonlinear_polytropic_timeStacked_gll`) GLL well-posedness, and non-degenerate continuum, single-slab, and multi-slab (`exists_nontrivial_exp_timeStacked_gll`) GLL joint satisfiability witnesses (`§7`) |
| `Papers/arxiv_2512_08841/ErrataCounterexamples.lean` | Compiling counterexamples for the Section 5–6 source discrepancies documented below |
| `PaperLib/NumericalAnalysis/FiniteElement/MimeticHistopolant/DualBasis.lean` | Reusable paper-independent $L^2([a, b])$ polynomial Gram matrices, symmetric positive-definiteness, algebraic dual bases $\widetilde{\Psi} = \Psi M^{-1}$, and 1D mimetic nodal/edge biorthogonality |

## Formalization Notes

The compiled source `main.tex` (`arXiv:2512.08841v1`) contains five
minor sign, transpose, and trace-jump discrepancies between intermediate display equations in
Sections 4–6 and the variational weak formulation. Each discrepancy is documented with a compiling
standard-Lean-axioms counterexample in
[`ErrataCounterexamples.lean`](Papers/arxiv_2512_08841/ErrataCounterexamples.lean) and repaired faithfully in the
variational formulation:

1. **Omitted transpose on $\mathbb{M}_{P_w}$ in the discrete Piola–Kirchhoff stress operator
   (`main.tex:912,916`, Eq. (25); `main.tex:935-936`, Eq. (26);
   and `main.tex:1031`, `arXiv:2512.08841v1`)**:
   - *Source expression*: The rectangular mixed edge matrix
     $\mathbb{M}_{P_w} = \int_{\mathcal{B}\times T} P_w(\rho_0, J)\, (\Psi_1^\xi)^\top \Psi_1^\eta\,\mathrm{d}(\mathcal{B}\times T)$
     (`main.tex:924`) maps $\eta$-edge cochains to $\xi$-edge cochains. In the cross-component
     stress pairings and the assembled $\mathbb{D}_{PK}$ formula at `main.tex:1031`, the second
     term writes $\mathbb{M}_{P_w}$ instead of $\mathbb{M}_{P_w}^\top$.
   - *Consequence and counterexample*: Because $P_w$ varies in space and time, $\mathbb{M}_{P_w}$
     is generally non-symmetric even under index swap; omitting the transpose breaks skew-symmetry
     and angular-momentum cancellation. `Papers.arxiv_2512_08841.erratum_untransposedPKMatrix_quad_form`
     and `Papers.arxiv_2512_08841.erratum_untransposedPKMatrix_not_skewSymm` verify that for
     $N = N_t = 1$ on $[-1, 1]$ GLL nodes with $P_w(x, y, t) = x$, there exists $u$ with
     $u^\top \mathbb{D}_{PK}^{\mathrm{untrans}} u = 1/9 \neq 0$, whereas the variational operator
     `discretePKMatrix` (using $\mathbb{M}_{P_w}^\top$ in the second term) is exact
     (`spaceTimeRefIntegral_pkStress_matInner`) and skew-symmetric (`transpose_discretePKMatrix`,
     `dotProduct_discretePKMatrix_self`).

2. **Sign of the temporal derivative and final boundary trace terms in Eq. (26)
   (`main.tex:935-936`, `arXiv:2512.08841v1`)**:
   - *Source expression*: Directly substituting the time-derivative pairing and temporal boundary
     trace into Eq. (24) (`main.tex:867`) yields
     $(\mathbb{E}_t^{1,0})^\top \overline{\widetilde{\pi}}_x + \mathbb{D}_{PK}\overline{\varphi}_y -
     \mathbb{N}_\pi^t \widehat{\widetilde{\pi}}_x^t = -\mathbb{N}_\pi^{t_0}\widehat{\widetilde{\pi}}_x^{t_0}$,
     whereas Eq. (26) prints
     $-(\mathbb{E}_t^{1,0})^\top \overline{\widetilde{\pi}}_x + \mathbb{N}_\pi^t \widehat{\widetilde{\pi}}_x^t$
     on the left-hand side.
   - *Consequence and counterexample*: Testing Eq. (26) with the constant vector
     $\mathbf{1}$ produces $\sum \widehat{\widetilde{\pi}}_x^t = -\sum \widehat{\widetilde{\pi}}_x^{t_0}$
     (`Papers.arxiv_2512_08841.paper_literal_momentum_sign_flips_total`), negating total linear
     momentum across every element. `Papers.arxiv_2512_08841.erratum_paper_sign_violates_momentum_conservation`
     exhibits an explicit $N = N_t = 1$ solution whose total momentum jumps from $4$ to $-4$,
     whereas the variational form `IsDiscreteSpaceTimeSolution` preserves total momentum
     (`discrete_linear_momentum_conservation_single`, `discrete_linear_momentum_conservation_stacked`).

3. **Signs on $\mathbb{D}_{PK}$ and temporal trace label in the assembled `6 × 6` discrete system
   (`main.tex:1005-1008`, `arXiv:2512.08841v1`)**:
   - *Source expression*: Rows 3–4 (`main.tex:1005-1006`) print $-\mathbb{D}_{PK}$ in row 3 and
     $+\mathbb{D}_{PK}$ in row 4 (reversed relative to Eq. (24) at
     `main.tex:867`), and rows 5–6 (`main.tex:1007-1008`) print $(\mathbb{N}_\pi^{t^{n+1}})^\top$
     instead of $(\mathbb{N}_\pi^{t_0})^\top$ for the weak initial flow-map constraint
     (`main.tex:977`).
   - *Consequence and counterexample*: `Papers.arxiv_2512_08841.erratum_square_system_stress_sign`
     shows on the identity map $\varphi = X$ under uniform unit pressure $P_w = 1$ ($N = N_t = 1$)
     that the true stress pairing equals $+8$ while the negated block gives $-8$.
     `Papers.arxiv_2512_08841.erratum_final_trace_in_initial_constraint` shows that imposing
     $(\mathbb{N}_\pi^{t^{n+1}})^\top \overline{\varphi} = \widehat{\varphi}^{t_0}$ fails for any
     nontrivial moving solution ($u_0 \neq 0$), whereas `IsDiscreteSpaceTimeSolution` enforces
     $(\mathbb{N}_\pi^{t_0})^\top \overline{\varphi} = \widehat{\varphi}^{t_0}$
     (`weakInitialFlowMap_iff_traceEq`).

4. **Sign and potential factors in continuous energy conservation and omitted boundary jump in
   discrete energy conservation (Section 6.3, `main.tex:1111,1118-1120,1180-1187`,
   `arXiv:2512.08841v1`)**:
   - *Continuum energy identity*: Integrating $\int_{\mathcal{B}\times T} \widetilde{\bm{\pi}} \cdot \partial_t \dot{\bm{\varphi}}$
     by parts against the boundary trace gives $-\int_{\mathcal{B}\times T} \partial_t(\frac{1}{2}\rho_0 \|\dot{\bm{\varphi}}\|^2)$
     (opposite sign relative to the Section 6.3 kinetic-energy change equation at `main.tex:1118-1120`,
     and the middle integral at `main.tex:1118-1119` omits the factor $\frac{1}{2}$). Similarly, using
     $P_W = -\rho_0\,\partial W / \partial J$ (Eq. (2)), the stress power
     satisfies $(P_W - P_{\mathrm{ext}}) J \bm{F}^{-\top} : \dot{\bm{F}} = -\partial_t(\rho_0 W + P_{\mathrm{ext}} J)$
     (opposite sign, with $\rho_0$ and the ambient pressure work $P_{\mathrm{ext}} J$ omitted in
     the Section 6.3 internal-energy change equation at `main.tex:1180-1187`). Both minus signs cancel
     in the sum, establishing exact conservation of
     $\int_{\mathcal{B}} (\frac{1}{2}\rho_0 \|\dot{\bm{\varphi}}\|^2 + \rho_0 W + P_{\mathrm{ext}} J)$
     (`continuous_energy_conservation`).
   - *Discrete boundary jump and counterexample*: At the discrete level, integrating
     $\widetilde{\bm{\pi}} \cdot \partial_t \dot{\bm{\varphi}}$ by parts at `main.tex:1111`
     requires the boundary momentum trace $\widehat{\widetilde{\bm{\pi}}}$ to equal the bulk
     expansion $\widetilde{\bm{\pi}}_h$ at $t = t_0, t_1$; otherwise the discrete $N_t = 1$
     work-energy balance on $[-1, 1]$ retains an exact boundary-trace-jump residual
     (`discrete_trace_energy_change_nt_one`, `discrete_spatial_l2_trace_energy_change_nt_one`).
     `Papers.arxiv_2512_08841.erratum_trace_energy_requires_zero_momentum_jump` constructs a
     non-degenerate ($0 < \det \bm{F} = ((3 + t)/2)^2$ on $[-1, 1]^3$) $N = N_t = 1$ solution of
     `IsDiscreteSpaceTimeSolution` with $\rho_0 = 1$, $P_{\mathrm{ext}} = 1$, polytropic internal
     energy $W = \mathrm{polytropicInternalEnergy}\,1\,1\,2$, exact barotropic gauge pressure
     $P_w = 16 / (3 + t)^4 - 1$, and isotropic expansion $\varphi(x, y, t) = \frac{3 + t}{2}(x, y)$
     for which potential energy changes from $8$ to $17$ while discrete trace kinetic energy jumps
     from $4$ to $25/4$ (spatial $L^2$ trace kinetic energy jumps from $12$ to $75/4$), giving
     unequal total energies ($12 \neq 93/4$ and $20 \neq 143/4$). Exact trace kinetic-energy
     conservation holds when boundary momentum traces match
     (`discrete_trace_energy_conserved_of_matching_traces`) or at zero gauge pressure
     (`discrete_trace_energy_conserved_zero_pressure`).

5. **Minor notational typos in Table 2 (`main.tex:788`) and Section 6.2
   (`main.tex:1075`, `arXiv:2512.08841v1`)**:
   - In Table 2 (`main.tex:788`), the expansion for $V_x^h$ prints
     $k = 0$ and $h_k(\tau)$, whereas `main.tex:695` and the $V_y^h$ row (`main.tex:789-790`)
     specify $k = 1, \dots, N_t$ and the edge basis $e_k(\tau)$ (`psi1TauExpand`).
   - At `main.tex:1075`, the assembled discrete constitutive relation is
     $\mathbb{M}_{\rho_0}^{-1} \overline{\widetilde{\bm{\pi}}} = \mathbb{E}_t^{1,0}\overline{\bm{\varphi}}$
     rather than $\widetilde{\bm{\pi}} = \mathbb{M}_{\rho_0}^{-1}\dot{\bm{\varphi}}$, so the
     vanishing quadratic expression at `main.tex:1077` is
     $\overline{\widetilde{\bm{\pi}}}_y^\top \mathbb{M}_{\rho_0}^{-1}\overline{\widetilde{\bm{\pi}}}_x -
     \overline{\widetilde{\bm{\pi}}}_x^\top \mathbb{M}_{\rho_0}^{-1}\overline{\widetilde{\bm{\pi}}}_y = 0$
     by symmetry of $\mathbb{M}_{\rho_0}^{-1}$ (`discrete_angular_momentum_conservation_single`).
