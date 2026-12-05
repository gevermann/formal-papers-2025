# Reflecting Boundary Conditions in Critical Loop Models (`arXiv:2512.10400v3`)

Lean 4 formalization of *Reflecting boundary conditions in critical loop models* by Max Downing, Jesper Lykke Jacobsen, Rongvoram Nivesvivat, Sylvain Ribault, and Hubert Saleur (`diag_bdy.tex`, `arXiv:2512.10400v3`), proved **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Reflecting boundary conditions in critical loop models*
- **Author(s)**: Max Downing, Jesper Lykke Jacobsen, Rongvoram Nivesvivat, Sylvain Ribault, Hubert Saleur
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2512.10400 (`arXiv:2512.10400v3`); arXiv hep-th (2026)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` file are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Conditional Hypotheses

- **Explicit conjecture/preprint hypotheses (not kernel axioms):** Section 4 numerical-bootstrap conjectures (`Papers.arxiv_2512_10400.claim1Conjecture`–`Papers.arxiv_2512_10400.claim4Conjecture`) are formalized as named `Prop` predicates and passed as explicit hypotheses to `Papers.arxiv_2512_10400.claim2_implies_claim1`, `Papers.arxiv_2512_10400.claim4_error_eq_zero`, `Papers.arxiv_2512_10400.claim4_elim_propagates`, and `Papers.arxiv_2512_10400.claim4_top_row_elimination`.

## Scope & Mathematical Status

All definitions, algebraic derivations, analytic shift/modular identities, discrete boundary criteria, conformal-block coefficients, lattice transfer-matrix and `S = 3` Potts triangle constructions, and structural deductions in Sections 1–6 of `diag_bdy.tex` (`arXiv:2512.10400v3`) are formalized **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`):

* **Parameter domains and finite-support scope**: Because `Complex.doubleGamma` in `PaperLib.Analysis.SpecialFunctions.DoubleGamma.Extension` is formalized for real `β : ℝ`, `fieldRenorm`, `bulkThreePointRef`, `bulkToDiagOPE`, `nonDiagDiagOPE`, `diagBulkOPE`, `discTwoPointBulk`, `discTwoPointDiagBulk`, and the associated crossing-symmetry predicates (`IsGeneralCrossingSol`, `IsBulkFixedCrossingSol`, `IsDiagBulkFixedCrossingSol`, `claim1Conjecture`–`claim4Conjecture`) take `β : ℝ` (whereas the numerical tests in Section 4 use complex `β = 0.8 + 0.1i`). Likewise, the Gaussian Poisson-summation identity `deltaSum_pairing` and the discrete annulus modular `S`-transformation identities (`annulusPartition_discrete_right`, `annulusPartition_discrete_both`, `annulusPartition_discrete_diag`) take `0 < β : ℝ` (ensuring uniform Gaussian/theta-series convergence across all `τ : UpperHalfPlane`), and `dualShift_collapse` / `dualShift_collapse_of_nonResonant` are proved for finite-support Fourier combinations (`s : Finset ℤ`). All remaining algebraic, conformal-block, modular-bootstrap, and Temperley–Lieb definitions and theorems (`centralCharge`, `conformalDimBeta`, `kacMomentum`, `loopWeightOfMomentum`, `fieldRenormOneTwo`, `sphereTwoPoint`, `discOnePoint`, `discOnePointPos`, `bdyDegBlock`, `bulkChannelBlock`, `virasoroChar`, `annulusPartition`, etc.) hold over `ℂ`.
* **Section 4 open numerical-bootstrap conjectures (Claims 1–4)**: Claims 1–4 (`diag_bdy.tex`, lines 1157–1473) are explicitly presented in the source paper as unproven conjectures supported by truncated multi-precision numerical checks (`100` decimal digits, `β = 0.8 + 0.1i`, conformal dimension truncation `Δ ≤ 80`). They are formalized as named `Prop` definitions (`claim1Conjecture`–`claim4Conjecture`) alongside exact proofs of their structural deductions (`mem_discTwoPointBdySpectrum_iff_not_excluded`, `claim2_implies_claim1`, `bdyIdentityStructConst_eq_discOnePoint_ratio`, `claim4_error_eq_zero`, `claim4_elim_propagates`, and `claim4_top_row_elimination`). The floating-point deviation tables in Section 4 are numerical experiments rather than mathematical theorems.
* **Section 5 & Section 6 Outlook**: The contractible-loop weight, Temperley–Lieb strand inclusions, central left/right Jones–Wenzl boundary projectors `P_S` (including the explicit `S = 3` formula), transfer matrices `T_1`, `T_S`, `T_{S₁,S₂}` with absorption/reflection properties and `T_2 P_2 ≠ T_2` counterexample, `S = 3` Potts boundary triangle Euler/cluster weights and coupling identities, dilute-phase hexagonal monomer weights `K_c < K_s`, and two-vertex leg-parity equivalence are proved rigorously (`LatticeBoundary.lean`, `DiscTwoPoint.lean`). The heuristic critical scaling-limit trace relations `\lim_{\text{critical}} \mathrm{Tr} T^M` and general-$N$ combinatorial map equivalences are explicitly presented as physics outlook for future work.

## Formalization Notes

* **Anti-invariance of `λ_P` under `β ↦ β⁻¹` (`diag_bdy.tex:705`, `arXiv:2512.10400v3`)**: In Section 3.1 (`sec:scbc`), the prose writes *"Since $\lambda_P$ is invariant under $\beta \to \beta^{-1}$"* when motivating the $V^d_{\langle 2,1\rangle}$ shift equation (`diag_bdy.tex:707`). Under the defining formula (2.4) (`diag_bdy.tex:386`), the factor $\frac{128 P}{\beta - \beta^{-1}}$ flips sign under $\beta \mapsto \beta^{-1}$, so $\lambda_P(\beta^{-1}) = -\lambda_P(\beta)$ (`Papers.arxiv_2512_10400.fieldRenorm_inv`), witnessed by `Papers.arxiv_2512_10400.fieldRenorm_inv_counterexample` at `β = 3/4, P = 1/10`. Because the minus sign is $P$-independent, all ratios $\lambda_{P_1}/\lambda_{P_2}$ are invariant (`Papers.arxiv_2512_10400.fieldRenorm_ratio_inv`), and the resulting shift equation (`diag_bdy.tex:707`) holds as printed.

## Module Map

| File | Contents |
| :--- | :--- |
| `Papers/arxiv_2512_10400.lean` | Root umbrella module re-exporting all formalization submodules. |
| `Papers/arxiv_2512_10400/BulkStructure.lean` | Central charge (`Re c < 13 ↔ Re β² > 0`), conformal dimension, Kac momenta, non-diagonal spectrum/spin `IsNonDiagKac`, loop weights `w(P)`, degenerate fusion `f_P^±`, field renormalization (2.4) & (3.7), sphere 2-point structure constants `B_P` with both shift equations, and non-diagonal boundary dichotomy / analytic vanishing (`f_{(r,∓1)}^± → 0`) (Sections 1, 2, 3.1, 3.2). |
| `Papers/arxiv_2512_10400/DiscOnePoint.lean` | Position-dependent & momentum-space disc 1-point functions (2.7), boundary cosmological constants `μ_σ`, `\bar{μ}_σ`, general Fourier series solution (3.27), Vandermonde/dual-shift collapse, degenerate recurrence (3.31), discrete boundary criterion (3.34), and ZZ/FZZT checks including ZZ as a linear combination of two FZZTs (Sections 2.1, 2.3, 3.3). |
| `Papers/arxiv_2512_10400/ModularBootstrap.lean` | Virasoro characters `χ_P(τ)`, Dedekind eta modular `S`-transformation, annulus partition functions `Z_{σ₁,σ₂}`, partial-sum spectral density convergence (3.41), distributional Poisson-summation identity (3.42) (`deltaSum_pairing`), and exact discrete annulus identities (3.45), (3.46) (Sections 2.3, 3.4). |
| `Papers/arxiv_2512_10400/DiscTwoPoint.lean` | Bulk-to-diagonal (2.10), mixed, and diagonal OPE coefficients (2.11), boundary spectra (2.16) and Section 3.5, leg conservation, `D_{\langle 1,1\rangle}` formula (2.17), Virasoro 4-point conformal blocks (`s`/`t` channels in `z`/`1 - z`) via `PaperLib.Algebra.Virasoro.ConformalBlock`, regularized degenerate block coefficients, crossing predicates, Claims 1–4 as open `Prop` conjectures, and Claim-2 / Claim-4 deductions (Sections 2.1–2.3, 3.1, 3.5, 4, 6). |
| `Papers/arxiv_2512_10400/LatticeBoundary.lean` | Contractible loop weights `n = -2 cos(πβ²)` in dense/dilute phases, Temperley–Lieb central left/right Jones–Wenzl boundary projectors `P_S` (including explicit `S = 3` formula) on `TauCeti.TemperleyLieb`, reflecting transfer matrices `T_1`, `T_S`, `T_{S₁,S₂}` with absorption/reflection properties and `T_2 P_2 ≠ T_2` counterexample, `S = 3` Potts boundary triangle Euler/cluster weights and couplings, and hexagonal weights `K_c < K_s` (Section 5). |
| `Papers/arxiv_2512_10400/formalization.yaml` | Machine-readable formalization provenance and verification manifest (`v0.4`). |

## Reusable Library Support

* `PaperLib.Algebra.Virasoro.ConformalBlock` (`PaperLib/Algebra/Virasoro/ConformalBlock.lean`): universe-polymorphic descending partitions `DescPart` (`descPartLevelEquiv : DescPartLevel N ≃ Nat.Partition N`), Virasoro Verma modules `Verma K c Δ`, Kac–Shapovalov contravariant pairing and Gram matrix `shapovalovMatrix K c Δ N` (with exact level-0/1/2 determinants), and 4-point Virasoro conformal block formal power series `conformalBlockSeries`.

## Verification

```bash
lake build
lake exe runLinter --no-build 'Papers.arxiv_2512_10400.BulkStructure' 'Papers.arxiv_2512_10400.DiscOnePoint' 'Papers.arxiv_2512_10400.ModularBootstrap' 'Papers.arxiv_2512_10400.DiscTwoPoint' 'Papers.arxiv_2512_10400.LatticeBoundary'
lake env .lake/build/bin/module-system 'Papers.arxiv_2512_10400'
```
