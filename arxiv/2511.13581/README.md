# `arXiv:2511.13581v1` — Thermodynamics of the Fermi-Hubbard Model through Stochastic Calculus and Girsanov Transformation

Lean 4 formalization of Detlef Lehmann, *"Thermodynamics of the Fermi-Hubbard Model through Stochastic Calculus and Girsanov Transformation"*, `arXiv:2511.13581v1` (Int. Journal of Theoretical Physics 65, 90 (2026)).

Every Lean declaration lives strictly inside `namespace Papers.arxiv_2511_13581`, built on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers.

## Formalization Notes

During formalization of `arXiv:2511.13581v1`, two finite-$k$ forward-Euler discrepancies were identified and verified by machine-checked disproofs and sharp repairs under standard Lean axioms:

1. **One-step ($k = 1$) partition identity (`eq. (2.33)`, `thermodynamics-fermi-hubbard-stochastic-calculus-girsanov-transformation.tex:752,825`, and `Proposition 5.1`, `thermodynamics-fermi-hubbard-stochastic-calculus-girsanov-transformation.tex:2560-2569`, in `arXiv:2511.13581v1`):** With initial condition $G_0 = 0$ and step size $dt = \beta / k$, at $k = 1$ the discrete forward-Euler path integral $\int_0^\beta W(G_t)\,dt$ evaluates to $dt \cdot W(0) = 0$ (`Papers.arxiv_2511_13581.energyW_zero`), making both the Boltzmann weight `Papers.arxiv_2511_13581.mainBoltzmannWeight` and the Itô log-Pfaffian weight `Papers.arxiv_2511_13581.prop51ItoWeight` identically `1` on the $k = 1$ noise space (`Papers.arxiv_2511_13581.integral_mainBoltzmannWeight_k1`, `Papers.arxiv_2511_13581.integral_prop51ItoWeight_k1_real`). By contrast, for every nonempty finite lattice $\Gamma$, $u \neq 0$, and $dt > 0$, $\mathrm{Re}\!\left(\mathrm{Tr}_{\mathcal{F}}(e^{-dt H}) / 4^{|\Gamma|}\right) > 1$ (`Papers.arxiv_2511_13581.one_lt_re_trace_exp_hubbardH_div`), refuting the literal $k = 1$ partition equality in `Papers.arxiv_2511_13581.forwardEuler_k1_partition_counterexample` and explicitly on a 1-site lattice in `Papers.arxiv_2511_13581.forwardEuler_k1_partition_counterexample_fin1`.
2. **Finite-$k$ forward-Euler Gaussian non-integrability (`eq. (2.33)`, `Theorems 4.3–4.4`, `thermodynamics-fermi-hubbard-stochastic-calculus-girsanov-transformation.tex:752,825,1426-1485`, and `Proposition 5.1`, `thermodynamics-fermi-hubbard-stochastic-calculus-girsanov-transformation.tex:2560-2569`, in `arXiv:2511.13581v1`):** The quartic interaction contribution in the forward-Euler trajectory causes the naive real-channel path-integral Boltzmann weights `Papers.arxiv_2511_13581.w1BoltzmannWeight` and `Papers.arxiv_2511_13581.w2BoltzmannWeight` to fail integrability with respect to `Papers.arxiv_2511_13581.reducedGaussianMeasure`: for $k = 2$ whenever $|u|\,dt \ge \sqrt{8}$ (`Papers.arxiv_2511_13581.not_integrable_w1BoltzmannWeight_k2`, `Papers.arxiv_2511_13581.not_integrable_w2BoltzmannWeight_k2`), and for all $k \ge 3$ whenever $u \neq 0$ and $dt > 0$ on any nonempty finite lattice (`Papers.arxiv_2511_13581.not_integrable_w1BoltzmannWeight`, `Papers.arxiv_2511_13581.not_integrable_w2BoltzmannWeight`).
- **Repairs and downstream results formalized:** We prove (a) the exact finite-$k$ `Proposition 5.1` and Main Theorem Girsanov identities explicitly guarded by integrability and nonvanishing denominator (`Papers.arxiv_2511_13581.proposition_5_1_real_boltzmann`, `Papers.arxiv_2511_13581.main_theorem_girsanov_sde_and_boltzmann`); (b) unconditional compact box-cutoff theorems on `noiseBox` / `hubbardPathBox` for arbitrary $k \in \mathbb{N}$ and $R > 0$ across `BoltzmannCutoff.lean`, `GirsanovBridge.lean`, and `MainTheorem.lean` (`Papers.arxiv_2511_13581.main_theorem_girsanov_sde_and_boltzmann_box`, box-cutoff `Theorems 4.3–4.4`, and the $T \to 0$ rescaling laws); (c) the sharp $k = 2$ Gaussian integrability regime $|u|\,dt < \sqrt{8}$ without cutoffs in `TwoStepBoltzmann.lean`; (d) the exact discrete Girsanov identity without Euler truncation (`Papers.arxiv_2511_13581.exactGirsanov_pfqmc_discrete`); and (e) the exact $k \to \infty$ Lie–Trotter PfQMC limits for the partition function, correlation matrix, energy, spin-spin correlations, and pair-pair correlations (`Papers.arxiv_2511_13581.main_theorem_pfqmc_limits`, `Papers.arxiv_2511_13581.main_theorem_pfqmc_real_limits`), as well as the continuous-time general Hubbard–Stratonovich drift conjecture (`Papers.arxiv_2511_13581.main_theorem_general_hs_drift`).

## Figures

All 11 `.png` figures in `arXiv:2511.13581v1` (`section1-bild1.png`, `section1-bild2.png`, `section4p2-bild1.png`, `section4p2-bild2.png`, `section4p3-*-AWS.png`, `section4p4-*.png`) are numerical Monte Carlo simulation plots or benchmark tables rather than mathematical definitions or proof diagrams; the underlying analytical $3 \times 2$ open-boundary bipartite Hubbard witness is formalized directly in `MainTheorem.lean`.

## Module Map

| Module | Contents & Paper Sections |
| :--- | :--- |
| `Papers/arxiv_2511_13581.lean` | Umbrella module re-exporting all 26 submodules |
| `Papers/arxiv_2511_13581/BlockMatrices.lean` | `Spin`, `SpinSite`, `MajoranaIdx`, `subBlock`, `flavorBlock`, `h0Matrix`, `potentialV`, `energyW`, `DG`, `D1G`/`D2G`/`D3G` (§2.3, §3) |
| `Papers/arxiv_2511_13581/FockMajorana.lean` | Fermionic Fock space $\bigwedge \mathbb{C}^{2|\Gamma|}$, CAR algebra, Majorana operators $a_j, b_j$ (§2.1, §5.1) |
| `Papers/arxiv_2511_13581/HubbardStratonovich.lean` | Hubbard Hamiltonian, HS channels $H_1, H_2, H_3$, Lie–Trotter operator convergence, atomistic spectral trace lower bound (§2.1–2.2, §5.2) |
| `Papers/arxiv_2511_13581/MotivatingExample.lean` | 1D $\cosh$ scalar toy model, discrete Wiener process, Donsker & continuous-time Girsanov (§1) |
| `Papers/arxiv_2511_13581/SymmetryRelations.lean` | `RealBlocks` $(\rho, f_a, f_b)$ and Euler-step symmetry reductions (`Theorems 3.1–3.2`) |
| `Papers/arxiv_2511_13581/HalfFilling.lean` | Bipartite partition $\Gamma_A \sqcup \Gamma_B$, Shiba/particle-hole signs, half-filling block vanishing & $u \leftrightarrow -u$ duality (`Theorems 4.1–4.2`) |
| `Papers/arxiv_2511_13581/MatrixCalculus.lean` | Matrix-inverse Taylor expansion, Pfaffian/log-determinant derivatives (`Lemmas 5.1–5.2`, `DG` invariance) |
| `Papers/arxiv_2511_13581/PfaffianRecursion.lean` | Fock trace / Pfaffian / `majoranaCorrMat` Green's function recursion and Wick's theorem (`Theorem 5.1`) |
| `Papers/arxiv_2511_13581/PfaffianQMC.lean` | Path-integral Gaussian noise `hubbardQMCMeasure`, PfQMC partition/correlation weights & $k \to \infty$ convergence (`Theorem 5.2`) |
| `Papers/arxiv_2511_13581/CorrelationWick.lean` | Spin-spin / pair-pair Wick observables, Fock Shiba and particle-hole unitaries (§4.3–4.4) |
| `Papers/arxiv_2511_13581/FockSpinFactorization.lean` | Spin-factorized Fock algebra `spinUpFock`/`spinDownFock` and unitary conjugation on `hsSiteOp1`/`hsSiteOp2` (§4.3–4.4) |
| `Papers/arxiv_2511_13581/ExactPfQMCSymmetries.lean` | Exact finite-$k$ `exactRho`/`exactFa`/`exactFb` block symmetries in $w_1 = 1$ and $w_2 = 1$ PfQMC (§4.3–4.4) |
| `Papers/arxiv_2511_13581/ExactPfQMCPositivity.lean` | Exact real/nonnegative finite-$k$ PfQMC partition weights & strictly positive average denominator (§4.3–4.4) |
| `Papers/arxiv_2511_13581/ExactPfQMCWickReal.lean` | Exact PfQMC antiferromagnetic spin signs ($u > 0$), attractive pairing signs ($u < 0$), and $k \to \infty$ limits (`Theorems 4.3–4.4`) |
| `Papers/arxiv_2511_13581/Correlations.lean` | Discrete reduced-Euler correlations, constant density (`Theorem 4.1`), and zero-temperature path-integral weights (§4.1, §4.3–4.4) |
| `Papers/arxiv_2511_13581/BoltzmannCutoff.lean` | Compact `noiseBox` cutoff integrability/positivity for `Theorems 4.3–4.4`, $T \to 0$ rescaling, and exact PfQMC expectations |
| `Papers/arxiv_2511_13581/TwoStepBoltzmann.lean` | Sharp two-step ($k = 2$) Gaussian integrability threshold $|u|\,dt < \sqrt{8}$ for `Theorems 4.3–4.4` and $T \to 0$ rescaling |
| `Papers/arxiv_2511_13581/UntransformedEvolution.lean` | Discrete matrix evolution $U_{t_k}$ (`Theorem 5.3a`) and channel-covariance commutator identities |
| `Papers/arxiv_2511_13581/UntransformedSDE.lean` | Untransformed discrete SDEs for $G$ and $Z$ (`Theorem 5.3b–c`) and channel-$u$ drift cancellation |
| `Papers/arxiv_2511_13581/StochasticGirsanov.lean` | Discrete multi-step Girsanov measure shift, transformed SDE (`Theorem 5.4`), and effective potential (`Theorem 5.5`) |
| `Papers/arxiv_2511_13581/UntransformedRealSDE.lean` | `hubbardPathBox`, `mainSDETraj`, `mainBoltzmannWeight`, `untransformedSDETraj`, and real-block prefix lifts (§2.3, §5.3–5.4) |
| `Papers/arxiv_2511_13581/GirsanovBridge.lean` | Log-Pfaffian Taylor bridge, guarded `Proposition 5.1`, box-cutoff `Proposition 5.1`, and `exactGirsanov_pfqmc_discrete` |
| `Papers/arxiv_2511_13581/GeneralHSDrift.lean` | Proof of Lehmann's §5.3 general Hubbard–Stratonovich drift conjecture (`main_theorem_general_hs_drift`) |
| `Papers/arxiv_2511_13581/OneStepCounterexamples.lean` | One-step ($k = 1$) `energyW_zero` identity and disproof of literal $k = 1$ `eq. (2.33)` / `Proposition 5.1` partition identity |
| `Papers/arxiv_2511_13581/ForwardEulerCounterexamples.lean` | Finite-$k$ Gaussian non-integrability counterexamples ($k = 2$ with $|u|\,dt \ge \sqrt{8}$ and all $k \ge 3$) |
| `Papers/arxiv_2511_13581/MainTheorem.lean` | Grand-canonical observable/energy limits, Main Theorem packaging, and concrete $3 \times 2$ lattice witness (§2.3, §4.2, §5.3–5.4) |

## Source & Attribution

- **Title:** *Thermodynamics of the Fermi-Hubbard Model through Stochastic Calculus and Girsanov Transformation*
- **Author:** Detlef Lehmann
- **Source:** [arXiv:2511.13581v1](https://arxiv.org/abs/2511.13581) (`arXiv:2511.13581v1`); International Journal of Theoretical Physics 65, 90 (2026)
- **Original Copyright:** Copyright (c) 2025 the author(s)
- **License:** Creative Commons Attribution 4.0 International (CC BY 4.0) — <https://creativecommons.org/licenses/by/4.0/> (legal code: <https://creativecommons.org/licenses/by/4.0/legalcode>)
- **No Warranties (§5):** This adapted work is provided on an "as-is" basis without warranties or representations of any kind; see the CC BY 4.0 legal code.
- **Adaptation Notice:** AI-generated Lean 4 formalization translating and formalizing the mathematical definitions, statements, and proofs of the source paper, including machine-checked counterexamples and sharp repairs for finite-$k$ forward-Euler discretizations. No endorsement by the original author is implied.
