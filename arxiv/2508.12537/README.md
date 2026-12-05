# On algebraic structures underlying the rational Kashiwara-Miwa-type models

Lean 4 formalization of Sergey Sergeev, *On algebraic structures underlying the rational Kashiwara-Miwa-type models* (`arXiv:2508.12537v1`).

## Source & Attribution

- **Title**: *On algebraic structures underlying the rational Kashiwara-Miwa-type models*
- **Author(s)**: Sergey Sergeev
- **Copyright**: Copyright © 2025 Sergey Sergeev (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2508.12537 (`arXiv:2508.12537v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This package formalizes all sections and appendices (Sections 2–6 and Appendices A–D) of `arXiv:2508.12537v1` inside `namespace Papers.arxiv_2508_12537`, exported via `Papers/arxiv_2508_12537.lean`:

- **Section 2 & Appendix D** (`Defs.lean`, `Algebra.lean`): Generalized $q$-oscillator algebra $\mathcal{O}_q[\mathcal{K},\mathcal{K}']$ (Definition 2.1), co-product $\Delta$ and coassociativity (Proposition 2.2), Weyl-algebra homomorphisms $\phi_{\omega,\lambda}$ and $\pi_{\omega,\mu}$, six-vertex $RLL$ relation, and the additional representations $\widetilde{\mathbb{F}}$, $\mathbb{N}_n$, $\mathbb{J}_n$, and $\mathbb{A}$.
- **Section 3** (`VForm.lean`): Abstract $\mathbb{V}[\mu]$-form (Definition 3.1), Weyl-type basis action (Proposition 3.2), co-product action, dual basis, intertwining operators $\hat{V}_{\mu,\mu'}$ and $\hat{\overline{V}}_z$, 3-$j$ intertwiner and box construction, and the implication Star-Triangle $\implies$ Yang-Baxter equation.
- **Appendices A–C** (`SpecialFunctions.lean`, `ChiFunction.lean`): Jacobi theta functions $\theta_3, \theta_4, \Theta_3, \Theta_4, H$ and modular transformation, $q$-polynomials $\mathsf{P}_a(\xi)$ (recurrences, generating functions, bilinear Mehler formula `A7`, orthogonality `A8`), and the holomorphic function $\chi(u,z;q)$ with its difference equation and Wronskian identity.
- **Section 4** (`FockSpace.lean`, `FockAsymptotics.lean`, `FockCoproduct.lean`, `FockCG.lean`, `FockWeights.lean`, `FockSTR.lean`): Fock space representation, finite truncations and boundary asymptotics, completeness and orthogonality of the $\mathbb{V}$-basis, Definition 4.1 (`FVdef`), 3-$j$ symbols $\{a,b,c\}$, Clebsch–Gordan coefficients (`FKG`) and circle-integral orthogonality (`FKGn`), Boltzmann weights $V_x(m,m')$ and $\overline{V}_z(m,m')$, summation (`F-sum`), inversion (`myinv`), Fock Star-Triangle relation (`mystst`) for all $m_a, m_b, m_c \in \mathbb{N}$, partition function $\log z_x$, and Section 4.5 intertwining operators.
- **Section 5** (`VGammaRep.lean`, `VGammaSum.lean`, `KashiwaraMiwa.lean`, `KashiwaraMiwaSTR.lean`, `KashiwaraMiwaSTRMain.lean`): Bilateral representation $\pi_{\omega,\mu}^{(\gamma)}$, decomposition $\mathbb{V}_\gamma = \mathbb{F}_+ \oplus \mathbb{F}_-$ (Proposition 5.1), intertwining kernel $V_x^{(\epsilon)}(m,m')$, summation/orthogonality (`V-sum`), projection matrices $\mathcal{P}^{(\epsilon)}$, $\mathbb{V}_\gamma \otimes \mathbb{V}_\gamma$ normalization $M_\gamma$ and $\{a,b,c\}$ expansion, invariant subspaces $\mathbb{V}_s, \mathbb{V}_a$ at $\gamma = i q^\nu$, rational Kashiwara–Miwa weights $\boldsymbol{V}_x(a,b)$ and $\overline{\boldsymbol{V}}_x(a,b)$, generic-$\gamma$ summation and inversion, Star-Triangle relations for $\gamma = i$ and $\gamma = i q^{1/2}$, $\kappa$ shift identity, and partition functions $\log \mathbf{z}(x)$ and $\mathbf{z}_s$.
- **Section 6** (`ModularRep.lean`, `ModularEquiv.lean`, `FaddeevDilog.lean`, `FaddeevIntegral.lean`, `FaddeevIntegralDiff.lean`, `FaddeevIntegralEq.lean`, `FaddeevInversion.lean`, `FaddeevWeights.lean`, `FaddeevSummation.lean`): Faddeev modular double representations $\phi_{\omega,\lambda}$ and $\pi_{\omega,\mu}$, equivalence matrix elements $\Psi(\sigma, x)$ with pole cancellation and second-order spectral zeros (Proposition 6.1), Faddeev's quantum dilogarithm $\varphi(x)$ (infinite-product and integral representations, difference equations, equality of product and integral forms, inversion identity), modular Boltzmann weights $V_\mu(x,y)$ and $\overline{V}_\mu(x,y)$ (dihedral symmetry, primary and dual difference recursions, intertwining), and the hyperbolic modular summation formula (`M-sum`).

## Module Structure

| Module | Paper Scope | Key Public Declarations |
| --- | --- | --- |
| `Papers/arxiv_2508_12537.lean` | Umbrella re-export | Imports all 25 submodules |
| `Defs.lean` | §2.1, App. A–C defs | `qBracket`, `GenQOscillator` (Def. 2.1), `lMatrix`, `sixVertexR`, `theta4`, `theta3`, `thetaH`, `polyP`, `chiFn` |
| `Algebra.lean` | §2.1–2.3, App. D | `coproduct` (Prop. 2.2), `coproduct_coassoc`, `weylHomPhi`, `weylHomPi`, `weylHomPiPrime`, `sixVertex_RLL`, `antiFockHom`, `fockAntiFockHom`, `repAHom` |
| `VForm.lean` | §3.1–3.9 | `IsVFormBasis` (Def. 3.1), `vBasis_hom2_relations` (Prop. 3.2), `VFormAction`, `DualVFormAction`, `VIntertwines`, `SatisfiesVReq`, `threeJIntertwiner`, `boxIntertwiner_intertwines`, `boxR_braid_ybe_of_starTriangle`, `vertexBoxR_ybe_of_starTriangle` |
| `SpecialFunctions.lean` | App. A, App. B | `thetaH_jacobi_transform`, `polyP_rec_first`, `polyP_gen_fun`, `polyP_bilinear_gen_fun` (`A7`), `polyP_orthogonality` (`A8`) |
| `ChiFunction.lean` | App. C | `chiFn_diff_u`, `chiFn_wronskian`, `chiFn_pow_neg_eq` |
| `FockSpace.lean` | §4.1–4.2a | `fockHom`, `fockTruncH`, `fockChi`, `fockKet`, `fockEigEq_iff_opH` |
| `FockAsymptotics.lean` | §4.2b | `fockChi_diff_bound`, `fockKet_truncTypeI_boundary_bound` |
| `FockCoproduct.lean` | §4.2c | `fockS`, `fock_completeness`, `fock_orthogonality`, `IsFockVState` (Def. 4.1), `fockBrace`, `fockBrace_rec`, `fockBraceSeries_eq_fockBrace` |
| `FockCG.lean` | §4.3 | `fockCGKet`, `fockCGBra`, `fockCGKet_vac_em`, `fockCGKet_fep`, `fockCGBra_fem`, `fockCG_diag_inner`, `fockCG_circle_norm` |
| `FockWeights.lean` | §4.4a | `fockSimOp`, `fockV`, `fockV_eq_tsum`, `fockV_one`, `fockV_satisfiesVReq`, `fockVBar`, `fockV_inversion`, `fock_sum` (`F-sum`) |
| `FockSTR.lean` | §4.4b–4.5 | `fockKappa`, `fockSTRFactor`, `fock_star_triangle` (`mystst`), `fockLogZ`, `fockZ_inversion`, `fockZ_crossing`, `fockCl012_intertwines`, `fockSCheck_phi_integral`, `fockSTR_nonvacuous` |
| `VGammaRep.lean` | §5.1–5.3a | `vGammaHom`, `vGamma_vFormAction`, `vGammaK0_vGammaFockVec` (Prop. 5.1), `vGamma_orthogonality`, `vGammaV_eq_tsum`, `vGammaProj_add`, `vGamma_completeness` |
| `VGammaSum.lean` | §5.3b–5.5a | `vGammaV_sum` (`V-sum`), `vGammaProj_mul`, `normMGamma_eq_tsum`, `vGammaBraceSeries_eq_fockBrace`, `vGammaEven`, `vGammaOdd`, `vGammaV_parity_cancel`, `vGammaSum_nonvacuous` |
| `KashiwaraMiwa.lean` | §5.5a | `kmV`, `kmVPrinted`, `kmV_eq_vGammaV_ratio`, `kmV_symm`, `kmV_one`, `kmV_inv_prod`, `kmV_q`, `km_sum`, `km_inversion`, `kmKappa_shift_at_I`, `kmZI_ratio`, `kmZIQh_ratio` |
| `KashiwaraMiwaSTR.lean` | §5.5b (machinery) | `kmVExt`, `kmSTRL`, `km_star_triangle_zero_I`, `km_star_triangle_zero_I_qh`, `kmSTR_lhs_diffeq`, `kmSTR_rhs_diffeq` |
| `KashiwaraMiwaSTRMain.lean` | §5.5b (main) | `km_star_triangle_gamma_I`, `km_star_triangle_gamma_I_qh`, `km_star_triangle_nonvacuous_I`, `km_star_triangle_nonvacuous_I_qh` |
| `ModularRep.lean` | §6.1 | `modQ`, `modQBar`, `modS`, `modEta`, `modRepMF`, `modRepMV` |
| `ModularEquiv.lean` | §6.2–6.3 | `modG`, `modPsi`, `modMatElem_intertwines_MF` (Prop. 6.1), `modMatElem_intertwines_MFBar`, `modPsiNum_pole_zero`, `modMFNorm_second_order_zero`, `mod_coprod_vIntertwines` |
| `FaddeevDilog.lean` | §6.4a | `faddeevDilog`, `faddeevDilog_diff_b`, `faddeevDilog_diff_bInv`, `faddeevDilog_differentiableOn` |
| `FaddeevIntegral.lean` | §6.4b | `faddeevDilogIntegral`, `faddeevDilogIntegrand_integrable`, `faddeevDilogIntegral_differentiableOn` |
| `FaddeevIntegralDiff.lean` | §6.4c | `faddeevDilogIntegral_diff_b`, `faddeevDilogIntegral_diff_bInv` |
| `FaddeevIntegralEq.lean` | §6.4d | `faddeevDilog_eq_integral`, `faddeevDilog_eq_integral_strongCoupling` |
| `FaddeevInversion.lean` | §6.4e | `faddeevDilog_inversion`, `modPhiZeroSq_eq_eta`, `faddeevDilog_inversion_eta` |
| `FaddeevWeights.lean` | §6.4f | `modPhi`, `modV`, `modVBar`, `modV_symm`, `modV_satisfiesVReq`, `modV_satisfiesVReqBar`, `modV_vIntertwines`, `modV_modPhi_nonvacuous` |
| `FaddeevSummation.lean` | §6.4g | `faddeevDilog_eq_hyperbolicGamma`, `modPhi_eq_hyperbolicGamma`, `modV_eq_hyperbolicGamma`, `modV_summation` (`M-sum`), `modV_summation_real`, `modV_summation_nonvacuous` |

## Formalization Notes

Five minor typographical discrepancies in `arXiv:2508.12537v1` (`Notes_on_q-oscillator_algebra_v5.tex`) were identified and resolved with concrete standard-Lean-axioms counterexamples alongside the sharp repaired statements and all downstream proofs:

1. **Section 4.3, 3-$j$ symbol recursion (`Notes_on_q-oscillator_algebra_v5.tex:1296`, `arXiv:2508.12537v1`)**: The printed factor $(1 - a^{2b})$ is a typographical misprint for $(1 - q^{2b})$. Disproved literally at $q_h = 1/2$, $(a, b, c) = (2, 1, 0)$ in `Papers.arxiv_2508_12537.fockBrace_rec_typo_counterexample`; repaired and proved in `Papers.arxiv_2508_12537.fockBrace_rec`.
2. **Section 5.5, rational Kashiwara–Miwa weight `\label{VKM}` (`Notes_on_q-oscillator_algebra_v5.tex:1633`, `arXiv:2508.12537v1`)**: The printed denominator $(q^2 / (\gamma^2 x); q^2)_{m+m'}$ should be $(q^2 \gamma^2 / x; q^2)_{m+m'}$ (and $V_z^{(\pm)}(0,0)$ in the middle equality should be $V_x^{(\pm)}(0,0)$). The two forms coincide at $\gamma = i$ ($\gamma^2 = -1$, proved in `Papers.arxiv_2508_12537.kmV_eq_kmVPrinted_of_sq_eq_neg_one`), but at $\gamma = i q^{1/2}$ the printed denominator violates $\boldsymbol{V}_q(a,b) = 1$, inversion $\boldsymbol{V}_x \boldsymbol{V}_{q^2/x} = 1$, and $\boldsymbol{V}_1(a,b) = \delta_{a,b} / \boldsymbol{S}_a$ (disproved at $q = 1/4, \gamma = i/2, x = 1/2$ in `Papers.arxiv_2508_12537.errata_eq_5_21_counterexample`). The repaired weight `Papers.arxiv_2508_12537.kmV` matches the ratio $V_x^{(\pm)}(2m,2m')/V_x^{(\pm)}(0,0)$ identically (`Papers.arxiv_2508_12537.kmV_eq_vGammaV_ratio`) and satisfies all downstream summation, inversion, and Star-Triangle identities.
3. **Section 6.1, modular representation `\label{MV}` (`Notes_on_q-oscillator_algebra_v5.tex:1813-1824`, `arXiv:2508.12537v1`)**: Dividing by $S(x) = 2\sinh(\pi b x)\sinh(\pi b^{-1} x)$ instead of $2\sinh(\pi b x)$ violates $\mathcal{E}^+\mathcal{E}^- = 1 - q^{-1}\mathcal{K}\mathcal{K}'$ (disproved at $b = 1 + i, x = 1/3$ in `Papers.arxiv_2508_12537.errata_eq_6_7_counterexample`). Using $2\sinh(\pi b x)$—which agrees with eq. `\label{Bev}` at line 1871—restores the exact $q$-oscillator algebra relations (`Papers.arxiv_2508_12537.modRepMV`) and Proposition 6.1 intertwining.
4. **Section 6.4, scalar factor $\phi_0^2$ (`Notes_on_q-oscillator_algebra_v5.tex:1940`, `arXiv:2508.12537v1`)**: The printed identity $(q/\overline{q})^{1/12} = \exp(-i\pi\eta^2/6 - i\pi/12)$ misses a factor of $2$ in the exponent; the exact identity is $(q/\overline{q})^{1/12} = \exp(-i\pi\eta^2/3 - i\pi/6)$. Disproved at $b = 1 + i$ in `Papers.arxiv_2508_12537.errata_eq_6_24_counterexample`; repaired in `Papers.arxiv_2508_12537.modPhiZeroSq_eq_eta`, under which `M-sum` (`Papers.arxiv_2508_12537.modV_summation`) holds with exact constant $1$.
5. **Appendix D.1, $\Delta(\mathcal{E}^+)$ eigenvalue (`Notes_on_q-oscillator_algebra_v5.tex:2348`, `arXiv:2508.12537v1`)**: The printed exponent $q^{+n}$ in the action of $\Delta(\mathcal{E}^+)$ on $|\!|\psi_n\rangle$ should be $q^{-n}$. Disproved at $q = 1/4, n = 1$ in `Papers.arxiv_2508_12537.fockAntiFock_eq_D5_sign_counterexample`; repaired and proved in `Papers.arxiv_2508_12537.fockAntiFock_ePlus_psi`.
