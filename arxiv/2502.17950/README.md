# Formalization of *The regularity of electronic wave functions in Barron spaces* (`arXiv:2502.17950v3`)

Lean 4 formalization of Harry Yserentant's paper establishing that bound-state solutions of the $N$-electron Schrödinger equation with Coulomb interactions lie in the spectral Barron spaces $\mathcal{B}^s(\mathbb{R}^{3N})$ for all $0 \le s < 1$, and that the hydrogen $1s$ ground state shows the limit $s = 1$ cannot be reached in general.

## Source & Attribution

- **Title**: *The regularity of electronic wave functions in Barron spaces*
- **Author(s)**: Harry Yserentant
- **Copyright**: Copyright © 2026 Harry Yserentant (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2502.17950 (`arXiv:2502.17950v3`); DOI: https://doi.org/10.1051/m2an/2026015; ESAIM: M2AN 60 (2026) 689-699
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every formalizable definition, lemma, equation, main regularity theorem, and sharpness example in `paper.tex` (`arXiv:2502.17950v3`, ESAIM: M2AN 60, 2026, 689–699) is proved completely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no external axiomatized theorems and no unproved conjecture assumptions.

Two notes on scope and statements:

1. **Lemma 4.6 hypothesis repair**: Lemma 4.6 (eq. (4.11), `paper.tex:939–951`) omits the nonnegativity hypothesis $0 \le \vartheta$ needed for the cutoff inequality $\|Pf\|_{1,s} \le (1 + \Omega^2)^{-\vartheta/2} \|f\|_{1,s+\vartheta}$. The formalized bound (`norm_highFreqCutoff_schrodingerIterInter_toBs_le`) includes `0 ≤ ϑ`, and `lemma4_5_counterexample_without_nonneg` proves that the unguarded statement fails for every real constant $C$ on the hydrogen ground state. See [Formalization Notes](#formalization-notes).
2. **Prose remark after Lemma 2.3**: The informal commentary in `paper.tex:467–477` noting that a more careful analysis improves the constant in `(2.9)` from $\kappa(\vartheta)$ to $\kappa(\vartheta)/2$ is not proved in the paper or used in the main argument; the exact centered integral evaluation $\pi^2 \kappa(\vartheta)$ is proved in `integral_inv_norm_sq_mul_weight`.

All declarations live inside `namespace Papers.arxiv_2502_17950` and are exported via `Papers/arxiv-2502.17950.lean`.

## Module Map

| Module | Source section / equations | Summary |
| :--- | :--- | :--- |
| `Papers/arxiv-2502.17950/Fourier.lean` | Section 1, eq. (1.4) | Configuration spaces `Vec3 = EuclideanSpace ℝ (Fin 3)` and `ConfSpace N = PiLp 2 (fun _ : Fin N ↦ Vec3)`; unitary Fourier transform `unitaryFourier`, inverse `unitaryFourierInv`, Schwartz equivalences, and `L²` unitary equivalence `unitaryFourierL2`. |
| `Papers/arxiv-2502.17950/BarronSpace.lean` | Section 1, eqs. (1.3)–(1.4) | Weighted $L^1$ spaces `WeightedL1 E s` ($B_s$) and spectral Barron spaces `BarronSpace E s hs` ($\mathcal{B}^s$), uniqueness of Fourier representation, completeness, Schwartz density, uniform continuity, Riemann–Lebesgue decay, and $C^m_0$ regularity for $s \ge m$. |
| `Papers/arxiv-2502.17950/Coulomb3D.lean` | Section 2, Lemmas 2.1–2.3, eqs. (2.1)–(2.11), eq. (4.13) | Riesz potential Fourier pairing (`riesz_fourier_pairing`), convolution formula (`unitaryFourier_rieszPotMul`), 3D Coulomb operator `coulombKernelOp`, weighted $L^1$ bound with constant `kappa ϑ`, divergence and `O(ϑ - 1)` asymptotics (`kappa_isBigO_sub_one`), and `kappa_two_sub_le` ($\kappa(2-s) \le 2/(1-s)$). |
| `Papers/arxiv-2502.17950/InterSpace.lean` | Section 4, eqs. (4.1), (4.7), Lemma 4.3 | Weighted $L^2$ Sobolev spaces `WeightedL2 E s` ($\widehat{H}^s$) and intersection Banach spaces `InterSpace E s` ($X_s = \widehat{H}^1 \cap B_s$) with norm $\|u\|_{2,1} + \|u\|_{1,s}$, completeness (`instCompleteSpaceInterSpace`), and Schwartz density (`denseRange_schwartzToInterSpace`). |
| `Papers/arxiv-2502.17950/MultiParticle.lean` | Section 1, eq. (1.2); Section 3, Lemmas 3.1–3.3, eqs. (3.1)–(3.13) | Equivalence with canonical `CoulombEigenfunction.coulombPotential` (`coulombPotential_eq_paper_form`), electron-wise operators $V_i, \mathcal{K}_i$, nuclear phase shifts $\tau_i(a)$, pairwise orthogonal rotations $Q_{ij}$, total momentum-space Coulomb operator `multiCoulombKernelOp`, commutation $\mathcal{F}(Vu) = \mathcal{K}\mathcal{F}u$, and $N$-particle weighted $L^1$ bound. |
| `Papers/arxiv-2502.17950/CoulombOp.lean` | Section 1, eq. (1.1); Section 4, eqs. (4.2)–(4.6), Lemmas 4.1–4.2 | Fourier-side $H^1$ bridge (`exists_w1p_re_im_of_weightedL2`), Hardy boundedness of $V : H^1 \to L^2$ (`coulombPotOp`, `fourierCoulombOp`), Green multiplier $G(\lambda)$ and iteration operator $T(\lambda)$ (`schrodingerIterOp`), $\widehat{H}^1 \to \widehat{H}^2$ estimate (`norm_schrodingerIterOp_apply_le`), equivalence of weak and momentum-space Schrödinger equations (`isWeakElectronicEigenfunction_iff_isMomentumEigenfunction`), and Schwartz $B_s$ estimate (`norm_barron_schrodingerIterOp_schwartz_le`). |
| `Papers/arxiv-2502.17950/Regularity.lean` | Section 4, Lemmas 4.4–4.6, eqs. (4.8)–(4.14), Main Theorem | Extension of $T(\lambda)$ to $X_0 \to X_s$ (`schrodingerIterInter`, `norm_schrodingerIterInter_toBs_le`), high-frequency cutoff $P$ and equation `(4.9)`, contraction bounds (`norm_highFreqCutoff_schrodingerIterH1_le`, repaired `norm_highFreqCutoff_schrodingerIterInter_toBs_le`), Neumann series membership in $X_0$, Main Theorem (`main_theorem_momentum_regularity`, `main_theorem_momentum_regularity_explicit`, `main_theorem_barron_norm_bound`), and position-space spectral Barron regularity (`main_theorem_barron_regularity`). |
| `Papers/arxiv-2502.17950/HydrogenWave.lean` | Section 1, eqs. (1.5)–(1.6) (lines 231–246); Section 4 (lines 1033–1037) | Hydrogen $1s$ ground state $\psi(x) = e^{-\|x\|}$ (`hydrogenWave3D`) and Fourier transform (`hydrogenHat3D`), exact Gamma formula for weighted $L^1$ norm, exact $(1-s)^{-1}$ residue `8 √(2π)` (`tendsto_one_sub_mul_hydrogen_barronNorm`), membership in $\mathcal{B}^s(\mathbb{R}^3)$ for $0 \le s < 1$, and non-membership in $\mathcal{B}^1(\mathbb{R}^3)$ (`hydrogenWave3D_not_memBarronSpace_one`). |
| `Papers/arxiv-2502.17950/HydrogenWitness.lean` | Section 1 & Section 4 witness; Lemma 4.6 counterexample | Weak and momentum-space electronic Schrödinger eigenfunction proofs for the hydrogen $1s$ ground state ($\lambda = -1/2 < 0$), nonzero instantiation of `main_theorem_barron_regularity` (`main_theorem_barron_regularity_hydrogen_witness`), and compiling counterexample to unguarded Lemma 4.6 (`lemma4_5_counterexample_without_nonneg`). |
| `Papers/arxiv-2502.17950.lean` | — | Top-level module re-exporting all nine submodules. |

## Verification

```bash
lake build
lake exe runLinter --no-build
lake exe module-system 'Papers.arxiv_2502_17950'
lake exe axioms --module 'Papers.arxiv_2502_17950'
```

## Formalization Notes

Notes on statement discrepancies observed while formalizing Harry Yserentant, *The regularity of electronic wave functions in Barron spaces* (`arXiv:2502.17950v3`, ESAIM: M2AN 60, 2026, 689–699, DOI `10.1051/m2an/2026015`, source file `paper.tex`).

### 1. Omitted nonnegativity hypothesis `0 ≤ ϑ` in Lemma 4.6

- **Location**: `paper.tex:939–962`, Lemma 4.6, eq. (4.11).
- **Compiled source statement**: For $u \in X_0$ and $s < 1$,
  $$\|P T(\lambda) u\|_{1,s} \le C_1 \left(\frac{1}{1 + \Omega^2}\right)^{\vartheta / 2} \kappa(2 - (s + \vartheta)) \|u\|_{1,0},$$
  "where $\vartheta < 1 - s$ can be chosen arbitrarily and $C_1$ is the same constant as in `(4.6)` and `(4.8)`" (hence independent of $s$ and $\vartheta$).
- **Discrepancy**: The statement omits the lower bound $0 \le \vartheta$. The proof (`paper.tex:953–962`) invokes the high-frequency weight estimate
  $$\|P f\|_{1,s} \le \left(\frac{1}{1 + \Omega^2}\right)^{\vartheta / 2} \|f\|_{1,s + \vartheta},$$
  which relies on $(1 + \|\omega\|^2)^{-\vartheta / 2} \le (1 + \Omega^2)^{-\vartheta / 2}$ for $\|\omega\| \ge \Omega$. Because $1 + \|\omega\|^2 \ge 1 + \Omega^2 \ge 1$, this inequality requires $-\vartheta / 2 \le 0$, i.e. $0 \le \vartheta$; for $\vartheta < 0$ the inequality reverses.
- **Counterexample**: Under all standing assumptions of the paper ($N = 1$, $K = 1$, $a_1 = 0$, $Z_1 = 1 > 0$, $\lambda = -1/2 < 0$, $\Omega = 1 > 0$, and the nonzero hydrogen $1s$ ground state Fourier transform $u = \widehat{\psi} \in X_0$), setting $\vartheta = -1$ satisfies $\vartheta < 1 - s$ for every $0 \le s < 1$. Because $T(-1/2) u = u$, the left-hand side $\|P T(-1/2) u\|_{1,s}$ diverges to $+\infty$ as $s \to 1^-$, whereas $2 - (s + (-1)) = 3 - s \ge 2$ implies $\kappa(3 - s) \le 2$, so for **every** real constant $C \in \mathbb{R}$ the right-hand side remains uniformly bounded above and `(4.11)` fails strictly for $s$ sufficiently close to $1$.
  - Formalized disproof: `Papers.arxiv_2502_17950.lemma4_5_counterexample_without_nonneg` (named before renumbering) in `Papers/arxiv-2502.17950/HydrogenWitness.lean`.
- **Sharp repair**: Adding the nonnegativity hypothesis `0 ≤ ϑ` restores the proof step and yields `Papers.arxiv_2502_17950.norm_highFreqCutoff_schrodingerIterInter_toBs_le` in `Papers/arxiv-2502.17950/Regularity.lean`.
- **Impact on the Main Theorem**: None. The proof of the Main Theorem (`paper.tex:985–1020`) only applies Lemma 4.6 with $s = 0$ and a positive shift $\vartheta \in (0, 1)$ (specifically $\vartheta = 1/2$ in `exists_interSpace_zero_of_isMomentumEigenfunction`).
