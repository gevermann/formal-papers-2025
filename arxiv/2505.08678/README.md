# Critical Point Localization and Multiplicity Results in Banach Spaces via Nehari Manifold Technique (`arXiv:2505.08678v2`)

## Source & Attribution

- **Title**: *Critical point localization and multiplicity results in Banach spaces via Nehari manifold technique*
- **Author(s)**: Radu Precup, Andrei Stan
- **Copyright**: Copyright © 2026 Radu Precup, Andrei Stan (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2505.08678v2 (`arXiv:2505.08678v2`); DOI: https://doi.org/10.1007/s00030-025-01185-w; NoDEA Nonlinear Differential Equations and Applications
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This directory formalizes in Lean 4 all definitions, lemmas, propositions, theorems, and remarks of Radu Precup and Andrei Stan's paper `arXiv:2505.08678v2` (`bjourdoc.tex`, published in *NoDEA Nonlinear Differential Equations and Applications*, 2026, DOI `10.1007/s00030-025-01185-w`), strictly inside `namespace Papers.arxiv_2505_08678` and exported by [Papers/arxiv-2505.08678.lean](Papers/arxiv_2505_08678/).

All definitions, intermediate propositions, theorems, non-vacuity witnesses, and repair proofs are proved under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with no `sorry`.

### Scope & Proof-Repair Note

- **1D `p`-Laplacian `(h1) + (h2')` theorem (`bjourdoc.tex`, Section 4, Theorem 4.2)**: While the proof in `bjourdoc.tex` (Section 4, proof of Theorem 4.2) relies on the bound `(p - 1) γ^(p - 2) ≤ (p - 1) R^(p - 2)` on `[r, R]` — which holds when `2 ≤ p` (`hypH3_bvpEnergy_of_h2'_two_le`, `theorem_pa2_of_two_le`), fails when `1 < p < 2` (`counterexample_proof_step_h2'_lt_two`), and in fact `(h1)` and `(h2')` cannot hold simultaneously when `2 ≤ p` (`not_hypH1BVP_and_hypH2PrimeBVP_of_two_le`) — the theorem statement (`theorem_pa2`) holds unconditionally under `(h1)` alone for every `1 < p < ∞` via Granas–Leray–Schauder fixed-point index additivity (`theorem_pa2_of_h1`). All downstream multiplicity and oscillation results are formalized in full; see [Formalization Notes](#formalization-notes).
- **Conventions & scope**: Section 2.1 and Section 3 results omit redundant completeness assumptions (`CompleteSpace X`) where the proofs only use normed/reflexive hypotheses, and make explicit the cone pointedness `K ∩ (-K) = {0}` (`IsProperConvexCone`) required for the Krasnosel'skii–Ladyzhenskaya theorem (Theorem 2.3 in `bjourdoc.tex`).

## Module Map

| Module | Paper Section | Key Declarations |
| :--- | :--- | :--- |
| [Papers/arxiv-2505.08678.lean](Papers/arxiv_2505_08678/) | Umbrella | Exports all nine submodules in `Papers.arxiv_2505_08678` |
| [DualityMapping.lean](Papers/arxiv_2505_08678/DualityMapping.lean) | Section 2.1 (Proposition 2.1 `pdm`, eq. (2.1)) | `IsNormalizationFn`, `dualitySetPhi`, `dualityMapPhi`, `pdm_part_a`, `pdm_monotone`, `pdm_strictMono`, `pdm_subsingleton`, `pdm_surjective`, `pdm_demicontinuous`, `pdm_bijective`, `dualityInvPhi`, `nonvacuity_dualityMapping` |
| [BirkhoffKelloggCone.lean](Papers/arxiv_2505_08678/BirkhoffKelloggCone.lean) | Section 2.3 (`Theorem tkl`) | `nonempty_cone_inter_frontier`, `krasnoselskii_ladyzhenskaya_rel`, `krasnoselskii_ladyzhenskaya`, `krasnoselskii_ladyzhenskaya_of_pos_le`, `nonvacuity_krasnoselskii_ladyzhenskaya` |
| [NehariCone.lean](Papers/arxiv_2505_08678/NehariCone.lean) | Section 3 (`lc`, `t1`, `t2`) | `nehariConeAnnulus`, `nehariDualOp`, `nehariFixedPointOp`, `HypH1`, `HypH2`, `HypH3`, `lemma_lc`, `theorem_t1`, `theorem_t1_strict_norm`, `theorem_t2_part1`, `theorem_t2_part2`, `theorem_t2_part3`, `nonvacuity_nehariCone` |
| [OneDimSobolev.lean](Papers/arxiv_2505_08678/OneDimSobolev.lean) | Sections 2.2 & 4 (Sobolev inequality (4.2)) | `unitIntervalOpen`, `w1p0EquivD1p0`, `d1p0ValueL`, `d1p0RepL`, `isCompactOperator_d1p0RepL`, `sobolevEigenvalue`, `sobolevConst`, `norm_d1p0ValueL_le_sobolevConst_mul_norm`, `lpToDualD1p0`, `cIccToDualD1p0` |
| [OneDimPLaplacian.lean](Papers/arxiv_2505_08678/OneDimPLaplacian.lean) | Sections 2.2 & 4 (`J(u)`, `C^1` norm) | `pLaplacianDual`, `continuous_pLaplacianDual`, `contDiff_norm_rpow_div_d1p0`, `isSmoothNorm_d1p0`, `pLaplacianDual_eq_dualityMapPhi`, `nonvacuity_oneDimPLaplacian` |
| [OneDimHarnack.lean](Papers/arxiv_2505_08678/OneDimHarnack.lean) | Sections 2.2 & 4 (Lemma 2.2 `Harnack`, inequality (2.2)) | `d1p0PosPart`, `d1p0RepL_nonneg_of_pLaplacianDual_eq_cIccToDualD1p0`, `d1p0Reflect`, `lemma_harnack`, `lemma_harnack_Ioo`, `tentD1p0`, `nonvacuity_oneDimHarnack` |
| [PLaplacianBVPSetup.lean](Papers/arxiv_2505_08678/PLaplacianBVPSetup.lean) | Section 4 (setup, `(h1)`, `(h2)`, `(h2')`) | `nemytskiiRep`, `bvpDualNemytskii`, `IsWeakBVPSol`, `bvpEnergy`, `contDiff_bvpEnergy`, `bvpSolutionOp`, `harnackPhi`, `bvpCone`, `HypH1BVP`, `HypH2BVP`, `HypH2PrimeBVP`, `nonvacuity_pLaplacianBVPSetup` |
| [PLaplacianBVP.lean](Papers/arxiv_2505_08678/PLaplacianBVP.lean) | Section 4 (`Theorem pa1`) | `bvpSolutionOp_completelyContinuous`, `bvpSolutionOp_mapsTo_bvpCone`, `hypH1_bvpSolutionOp`, `hypH2_bvpSolutionOp_of_pos`, `hypH3_bvpEnergy_of_h2`, `theorem_pa1`, `nonvacuity_theorem_pa1` |
| [PLaplacianBVPMultiplicity.lean](Papers/arxiv_2505_08678/PLaplacianBVPMultiplicity.lean) | Section 4 (`(h2')`, multiplicity, oscillation) | `theorem_pa2_of_two_le`, `not_hypH1BVP_and_hypH2PrimeBVP_of_two_le`, `theorem_pa2_of_h1`, `theorem_pa2`, `counterexample_proof_step_h2'_lt_two`, `remark_nonmultiplicity_h2`, `not_hypH1BVP_pair_of_hypH2BVP`, `theorem_multiplicity_pa2_part1`, `theorem_multiplicity_pa2_part2`, `theorem_multiplicity_pa2_part3`, `remark_oscillation_atTop`, `remark_oscillation_zero`, `nonvacuity_theorem_pa2` |

## Upstream Carriers & Reused Infrastructure

- **Sobolev spaces & 1D analysis (`TauCeti`)**: `TauCeti.W1p0`, `TauCeti.D1p0`, weak derivatives, interval trace/representative API (`TauCeti.Analysis.Sobolev.*`), and `Lp` norm/duality lemmas (`TauCeti.MeasureTheory.Function.Lp.*`).
- **Banach geometry, fixed-point index & `p`-Laplacian bounds (`PaperLib`)**: `Smoothness` (`IsSmoothNorm`), `KadecKlee`, `IsProperConvexCone` (`coneTruncatedBall`, `coneAnnulus`), `TopologicalSpace.isAbsoluteRetractForMetrizable_of_convex` (Dugundji/convex AR), `Dynamics.anrFixedPointIndex` (Granas–Leray–Schauder ANR fixed-point index), `VectorTaylor` / `PLaplacian.Vector` sharp monotonicity/Hölder bounds, and `HammersteinCollocation.Operators`.
- **Standard library (`Mathlib`)**: Banach space geometry, `ContDiff` / Fréchet derivatives, `intervalIntegral`, Arzelà–Ascoli, and `Filter` `liminf`/`limsup` over `EReal`.

## Verification

On a frozen commit, build and audit the full formalization with:

```bash
lake build
lake exe runLinter --no-build
lake exe module-system 'Papers.arxiv_2505_08678'
lake exe axioms --module 'Papers.arxiv_2505_08678'
```

## Formalization Notes

This document records mathematical discrepancies encountered when formalizing Radu Precup and Andrei Stan, *"Critical point localization and multiplicity results in Banach spaces via Nehari manifold technique"* (`arXiv:2505.08678v2`, `bjourdoc.tex`, *NoDEA Nonlinear Differential Equations and Applications*, 2026, DOI `10.1007/s00030-025-01185-w`).

### 1. Intermediate Derivative Bound in the Proof of the `(h1) + (h2')` Theorem (`bjourdoc.tex`, Section 4, Theorem 4.2)

### Statement discrepancy

In the proof of the unlabelled theorem assuming `(h1)` and `(h2')` (`bjourdoc.tex`, Section 4, Theorem 4.2), the authors introduce the auxiliary function
\[
\tilde{h}(\gamma) := \gamma^{p-1} - \int_0^1 f(\gamma w(t))\, w(t)\, dt \qquad (\gamma \in [r, R])
\]
for $w = u / |u|_{1,p} \in K$ with $|w|_{1,p} = 1$, and claim that $\tilde{h}'(\gamma) < 0$ for all $\gamma \in [r, R]$, deducing:
\[
\tilde{h}'(\gamma) \le (p - 1) R^{p-2} - 2 \Psi \min_{s \in [r\phi(\beta), R]} f'(s) < 0,
\]
where $\Psi = \int_\beta^{1/2} \phi(t)^2\, dt$.

While replacing $(p - 1)\gamma^{p-2}$ by $(p - 1) R^{p-2}$ on $[r, R]$ is valid when $p \ge 2$ (where $\gamma \mapsto \gamma^{p-2}$ is nondecreasing), it reverses when $1 < p < 2$: on $(0, \infty)$, $\gamma \mapsto \gamma^{p-2}$ is strictly decreasing, so $(p - 1) R^{p-2} < (p - 1) r^{p-2}$, and condition `(h2')` alone does not prevent $\tilde{h}'(\gamma) > 0$.

Furthermore, when $p \ge 2$, assumptions `(h1)` and `(h2')` are mutually incompatible: testing `tentD1p0` in the Rayleigh quotient gives $1/c_p \le 2(p + 1)$, whereas `(h2')` together with $\Psi < 1/24$ forces $f(r)/r^{p-1} > 9(p - 1) > 2(p + 1) \ge 1/c_p$ (for $p \ge 2$, using $r - r\phi(\beta) > \tfrac{3}{4}r$ and $f(r\phi(\beta)) \ge 0$), contradicting $f(r)/r^{p-1} < 1/c_p$ from `(h1)`. Thus the regime $1 < p < 2$ is the only regime where `(h1)` and `(h2')` hold jointly, and precisely where the monotonicity step in the proof of Theorem 4.2 in `bjourdoc.tex` fails.

### Lean 4 counterexample, structural incompatibility, and repaired proof

All claims below are formalized and proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) in [PLaplacianBVPMultiplicity.lean](Papers/arxiv_2505_08678/PLaplacianBVPMultiplicity.lean):

- **Counterexample (`Papers.arxiv_2505_08678.counterexample_proof_step_h2'_lt_two`)**: At $p = 3/2 \in (1, 2)$, $f(t) = 3000 t$, $\beta = 1/8 \in (0, 1/4)$, $r = 10^{-8}$, $R = 1$, and $w = \text{tentD1p0}(3/2) \in K$ with $|w|_{1,p} = 1$, all standing and local hypotheses of the `(h1) + (h2')` theorem hold simultaneously, yet
  \[
  (p - 1) R^{p-2} = \frac{1}{2} < 5000 = (p - 1) r^{p-2},
  \]
  and $\tilde{h}(\gamma) = \gamma^{1/2} - 250 \gamma$ satisfies $\tilde{h}'(r) = 5000 - 250 = 4750 > 0$, refuting $\tilde{h}'(\gamma) < 0$ on $[r, R]$.
- **Superquadratic incompatibility (`Papers.arxiv_2505_08678.not_hypH1BVP_and_hypH2PrimeBVP_of_two_le`)**: For every $p \ge 2$ and $\beta \in (0, 1/4)$, $0 < r < R$, conditions `HypH1BVP p f β r R` and `HypH2PrimeBVP p f β r R` cannot hold simultaneously.
- **Repaired proof of the theorem statement (`Papers.arxiv_2505_08678.theorem_pa2`)**: Despite the gap in the proof of `(H3)` for $1 < p < 2$, the statement of the unlabelled `(h1) + (h2')` theorem (`bjourdoc.tex`, Section 4, Theorem 4.2) remains **true for all $1 < p < \infty$**. For $p \ge 2$, `Papers.arxiv_2505_08678.theorem_pa2_of_two_le` carries out the original `(H3)` / `theorem_t1_strict_norm` argument; for all $1 < p < \infty$, `Papers.arxiv_2505_08678.theorem_pa2_of_h1` proves existence and shell localization $r < |u|_{1,p} < R$ directly under `(h1)` alone via Granas–Leray–Schauder fixed-point index additivity (`Dynamics.anrFixedPointIndex`) on the open cone balls $V_r \subset V_R \subset K$. Consequently, `Papers.arxiv_2505_08678.theorem_pa2` and all downstream multiplicity and oscillation results (`theorem_multiplicity_pa2_part1`, `theorem_multiplicity_pa2_part2`, `theorem_multiplicity_pa2_part3`, `remark_oscillation_atTop`, `remark_oscillation_zero`) hold in full.
