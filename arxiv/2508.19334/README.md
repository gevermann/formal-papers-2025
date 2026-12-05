# Thermodynamics in a Split Hilbert Space (`arXiv:2508.19334v1`)

Lean 4 formalization of:

- **Title**: *Thermodynamics in a split Hilbert space: Quantum impurity at the edge of the Heisenberg chain*
- **Authors**: Abay Zhakenov, Pradip Kattel, Natan Andrei
- **Preprint**: [`arXiv:2508.19334v1`](https://arxiv.org/abs/2508.19334) (`main.tex`)

## Scope and Verification

All definitions, algebraic identities, analytic integral representations, and thermodynamic theorems are formalized under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) inside `namespace Papers.arxiv_2508_19334`.

- **Exact analytic results**: The finite-$N$ spin-$1/2$ Heisenberg chain with boundary impurity, $U(1)$ magnetization conservation, four-phase classification across $J/g$ and $\gamma$, Bethe Ansatz string configurations and boundary-root scattering cancellations, Cauchy/sech kernel semigroup convolutions and Fourier transforms, derivation of the TBA large-$n$ magnetic-field boundary condition Eq. (S.18) from the pre-TBA integral equation Eq. (S.15) via the convolution operator $[n]$ and scattering kernel $A_{nm}$, complex telescoping shifts, digamma integral identities for tower base energies $E_{\mathrm{str}}, E_{\mathrm{BS}}, E_{\mathrm{hBS}}$, Fourier-space Takahashi operator inversion, stationary IR ($T = 0$) and UV ($T = \infty$) TBA fixed points, UV bulk saddle-point entropy discrepancy, multi-tower Boltzmann-weighted Shannon mixing entropy identity, TBA-derived IR and UV tower impurity entropies across all four phases, universal $S_{\mathrm{imp}}(T \to \infty) = \ln 2$, and TBA-derived split-Hilbert-space asymptotic dimension sum rules $\sum_k 2^N e^{\mathcal{S}_k^{\mathrm{imp}}(T \to \infty)} = 2^{N+1} = |\mathrm{SpinConfig}\,N|$ (including the $\gamma \to \infty$ local-moment fraction limits) are proved in full.
- **Numerical and dynamical protocols**: The truncated TBA grid, asymptotic closure condition, fixed-point update, finite-temperature density matrix $\rho(\beta) = e^{-\beta H}$, Suzuki–Trotter two-site gates, adiabatic projector overlap maximization $\mathrm{Tr}[P(J_{\mathrm{prev}})P(J)] = \sum_{n \in S} p_n(J)$, and Lehmann spectral function $A(\omega)$ nonnegativity and sum rules are formalized mathematically; external ITensor numerical plots (Figs. 1–6) are represented by these exact mathematical definitions and identities rather than external tensor-network runs.

## Module Map

| Module | Contents |
| :--- | :--- |
| [`Papers/arxiv_2508_19334.lean`](Papers/arxiv_2508_19334/) | Root export module re-importing all formalization leaves |
| [`Model.lean`](Papers/arxiv_2508_19334/Model.lean) | Finite-$N$ impurity Heisenberg Hamiltonian, Hermiticity, $S^z$ conservation, impurity rapidity parameter $d = i\gamma$, four-phase classification, and bound-mode scale $E_\gamma$ |
| [`BetheStrings.lean`](Papers/arxiv_2508_19334/BetheStrings.lean) | Open-chain impurity Bethe Ansatz equations, bulk $n$-strings, fused scattering phases $\Theta_n, \Theta_{nm}$, boundary root $\mu_\gamma$, higher-order boundary $m$-strings, and scattering cancellations |
| [`KernelsAndTBA.lean`](Papers/arxiv_2508_19334/KernelsAndTBA.lean) | Cauchy kernels $K_n$, sech kernel $G$, semigroup convolution $K_n * K_l = K_{n+l}$, Fourier transforms, convolution operators $[n]$ and $A_{nm}$, fusion kernels $Y_{m,n}$, TBA large-$n$ asymptotics from the pre-TBA equation, and complex telescoping shifts |
| [`BaseEnergies.lean`](Papers/arxiv_2508_19334/BaseEnergies.lean) | Continuous-width Cauchy kernels, digamma integral representations, string and boundary-string tower base energies $E_{\mathrm{str}}, E_{\mathrm{BS}}, E_{\mathrm{hBS}}$, and Eq. (772) counterexample |
| [`TowerThermodynamics.lean`](Papers/arxiv_2508_19334/TowerThermodynamics.lean) | Fourier-space Takahashi inversion, IR ($T = 0$) and UV ($T = \infty$) TBA fixed points $\eta_n^{T=0}, \eta_n^{T=\infty}$, UV bulk saddle entropy discrepancy, multi-tower Boltzmann + Shannon mixing entropy, TBA-derived tower entropies, and split-Hilbert-space asymptotic dimension sum rules |
| [`NumericsAndSpectra.lean`](Papers/arxiv_2508_19334/NumericsAndSpectra.lean) | Numerical TBA discretization, closure, and iteration; thermal density matrix $\rho(\beta)$, Trotter gates, and adiabatic projector continuation; impurity autocorrelation $C(t)$ and Lehmann spectral function $A(\omega)$ |

## Formalization Notes

During formalization of Abay Zhakenov, Pradip Kattel, and Natan Andrei, *"Thermodynamics in a split Hilbert space: Quantum impurity at the edge of the Heisenberg chain"* (`arXiv:2508.19334v1`, `main.tex`), three minor typographic divergences were noted in the compiled LaTeX source:

### 1. Sign of the bare boundary-root energy term in Eqs. (749), (755), and (772)

- **Location**: `main.tex` (`arXiv:2508.19334v1`), Subsection `Boundary string`, lines 749, 755, and 772.
- **Published expression (line 772)**:
  $$F^{\mathrm{imp}}_{\mathrm{BS}} = 2\pi G * \bigl(K_{2\gamma-1}(0) + K_{3-2\gamma}(0)\bigr) + 4\pi K_1\bigl(i(\gamma - 1/2)\bigr) + \frac{T}{2} \int d\lambda \sum_{v = \pm} G\bigl(\lambda + i v (\gamma - 1)\bigr) \ln[1 + \eta_1(\lambda)].$$
- **Mathematical note**: Per Eq. (S.8) (line 510), an $m$-string has bare energy $-4\pi K_m(\lambda^m)$, and lines 760, 766, and 807 consistently carry the minus sign $-4\pi K_1(i(\gamma - 1/2))$. By contrast, lines 749, 755, and 772 print $+4\pi K_1(i(\gamma - 1/2))$. Retaining $+4\pi K_1(i(\gamma - 1/2))$ on line 772 is inconsistent with line 773 immediately below: at $\gamma = 3/4 \in (1/2, 1)$, $2\pi G * (K_{2\gamma-1} + K_{3-2\gamma})(0) + 4\pi K_1(i(\gamma - 1/2)) > 0$, whereas the true tower base energy $E_{\mathrm{str}}(\gamma) - \frac{2\pi}{\sin(\pi\gamma)}$ on line 773 is strictly negative.
- **Formalization**:
  - Counterexample disproving the un-negated sign at $\gamma = 3/4$: `Papers.arxiv_2508_19334.eq772_unnegated_sign_counterexample` in [`BaseEnergies.lean`](Papers/arxiv_2508_19334/BaseEnergies.lean).
  - Exact proof of line 773 with the corrected $-4\pi K_1(i(\gamma - 1/2))$ sign: `Papers.arxiv_2508_19334.boundaryStringBaseEnergy_mid_eq` in [`BaseEnergies.lean`](Papers/arxiv_2508_19334/BaseEnergies.lean).

### 2. Tower subscript in Eq. (829)

- **Location**: `main.tex` (`arXiv:2508.19334v1`), Subsection `Higher-order boundary string`, line 829.
- **Published expression**:
  $$\mathcal{S}_{\mathrm{BS}}^{\mathrm{imp}}(T \to \infty) = \ln\left(\frac{1}{\lfloor 2\gamma \rfloor (\lfloor 2\gamma \rfloor + 1)}\right), \quad \gamma > 1.$$
- **Mathematical note**: Line 829 appears at the end of the `Higher-order boundary string` subsection (lines 793–830) immediately following line 825 for $\mathcal{S}_{\mathrm{hBS}}^{\mathrm{imp}}(T = 0)$, and evaluates the $T \to \infty$ (UV) limit of line 814 for $F_{\mathrm{hBS}}^{\mathrm{imp}}$. The left-hand side subscript $\mathrm{BS}$ is a typographic slip for $\mathrm{hBS}$ (whereas $\mathcal{S}_{\mathrm{BS}}^{\mathrm{imp}}(T \to \infty)$ was already given on line 787 as $\ln(1/2)$ for $\gamma \in (1/2, 3/2)$ and $\ln\frac{\lfloor 2\gamma \rfloor - 1}{\lfloor 2\gamma \rfloor}$ for $\gamma > 3/2$). This is confirmed by the caption of Fig. 5 (line 1108), which states $S_{\mathrm{imp}}^{\mathcal{T}_{\mathrm{hBS}}} = -\ln 6$ at $J = -5$ ($\lfloor 2\gamma \rfloor = 2$).
- **Formalization**: Formalized with the intended $\mathrm{hBS}$ label in `Papers.arxiv_2508_19334.higherBoundaryStringEntropyUV` and `Papers.arxiv_2508_19334.higherBoundaryStringEntropyUV_eq_log` in [`TowerThermodynamics.lean`](Papers/arxiv_2508_19334/TowerThermodynamics.lean).

### 3. Extra factor of $\pi$ in the truncated convolution kernel at Eq. (S.45)

- **Location**: `main.tex` (`arXiv:2508.19334v1`), Section `Numerical Solution of the TBA Equations`, line 849.
- **Published expression**:
  $$[n]f(\lambda) = \int_{-L}^{L} \frac{n\pi/2}{\pi\bigl((n\pi/2)^2 + (\lambda - \lambda')^2\bigr)} f(\lambda')\,d\lambda'.$$
- **Mathematical note**: The width $n\pi/2$ on line 849 carries an extraneous factor of $\pi$ compared with the paper's main-text definition on line 341 and Eq. (S.7) (lines 502–507), $[n]f(\mu) = \int \frac{1}{\pi}\frac{n/2}{(n/2)^2 + (\mu-\lambda)^2} f(\lambda)\,d\lambda$, which is the unique scaling compatible with $G(\lambda) = \frac{1}{2\cosh(\pi\lambda)}$ (line 839).
- **Formalization**: `Papers.arxiv_2508_19334.tbaBracketOp` in [`NumericsAndSpectra.lean`](Papers/arxiv_2508_19334/NumericsAndSpectra.lean) uses the consistent width-$n/2$ kernel `cauchyKernel n` from lines 341 and 502–507. (Note also that `tbaClosureLogOneAdd` transcribes the printed numerical closure formula at lines 853–855 verbatim.)

## Source & Attribution

- **Title**: *Thermodynamics in a split Hilbert space: Quantum impurity at the edge of the Heisenberg chain*
- **Creators / Authors**: Abay Zhakenov, Pradip Kattel, Natan Andrei
- **Copyright Notice**: Copyright © 2025 Abay Zhakenov, Pradip Kattel, Natan Andrei
- **Preprint Identifier & URL**: `arXiv:2508.19334v1` — <https://arxiv.org/abs/2508.19334>
- **License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`) — <https://creativecommons.org/licenses/by/4.0/> (legal code: <https://creativecommons.org/licenses/by/4.0/legalcode>)
- **Disclaimer of Warranties**: This adapted formalization is provided without warranties of any kind, in accordance with Section 5 of the CC BY 4.0 Public License.
- **Adaptation & Modification Notice**: This directory contains an AI-generated Lean 4 formalization and accompanying documentation adapted from the original LaTeX preprint `arXiv:2508.19334v1` (`main.tex`), translating its definitions, theorems, and proofs into machine-checked Lean 4 code.
- **Non-Endorsement Notice**: Adaptation into Lean 4 does not imply endorsement by Abay Zhakenov, Pradip Kattel, Natan Andrei, or any licensor.
