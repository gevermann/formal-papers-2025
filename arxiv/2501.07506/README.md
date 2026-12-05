# On the Solution of the Harmonic–Divgrad PDEs System (`arXiv:2501.07506v2`)

Lean 4 formalization of Federico Manzoni, *"On the solution of the harmonic-divgrad PDEs system"* (`arXiv:2501.07506v2`), verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero external megatheorems or conditional conjecture hypotheses.

## Source & Attribution

- **Title**: *On the solution of the harmonic-divgrad PDEs system*
- **Author(s)**: Federico Manzoni
- **Copyright**: Copyright © 2026 Federico Manzoni (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2501.07506 (`arXiv:2501.07506v2`); DOI: https://doi.org/10.1007/s10958-026-08676-w; *Journal of Mathematical Sciences* (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and this `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Notes

All five numbered mathematical results of `arXiv:2501.07506v2` (Theorem 2.1, Proposition 3.1, Lemma 3.1, Theorem 3.1, and Theorem 3.2) are formalized faithfully under standard Lean axioms. The following notes record standard explicit manifold conventions and supplementary results proved alongside the paper's statements:

1. **Explicit standard manifold hypotheses in Theorem 2.1 and Theorem 3.2**:
   - Standard tacit assumptions of Riemannian geometry — connectedness (`ConnectedSpace M`), boundarylessness (`[I.Boundaryless]`), and dimension $d \ge 2$ (`1 ≤ d'` for $d = d' + 1$ in the positive-curvature branch of Theorem 2.1 and in Theorem 3.2, since $1$-manifolds have vacuous $2$-plane sectional curvature and $S^1$ is not simply connected) — are stated explicitly in the Lean signatures (`killingHopf_pos`, `killingHopf_trichotomy`, `trivialization_of_positive_spaceForm`, `trivialization_of_positive_spaceForm_finrank`, `trivialization_of_positive_spaceForm_pseudo`).
   - On the round sphere $S^d(1/\sqrt{K})$ itself, Lemma 3.1 (`eq_zero_of_fourthOrderOp_eq_zero`, `ker_fourthOrderOp_eq_zero_iff_notMem_excludedResonanceSet`) and Theorem 3.1 (`trivialization_of_sphereCurvatureMetric`) are formalized for every positive sphere dimension $d = d' + 1 \ge 1$ (including $S^1$ as well as $S^2, S^3, \dots$).
2. **Sharpness of the excluded spectral resonance set $\mathbb{J}$ and supplementary Bochner energy results**:
   - In `Papers/arxiv-2501.07506/CounterexamplesAndSharpness.lean` and `Papers/arxiv-2501.07506/SpectralKernel.lean`, we construct explicit smooth nontrivial solutions of the harmonic–divgrad system on every round sphere $S^{d+1}(1/\sqrt{K})$ for $0 < K$, $0 \le k_2$, and $K + k_2 < 4$ at $k_1 = \frac{(d + 1)K(4 - K - k_2)}{K + k_2} > 0$, using the $\ell = 1$ spherical harmonic $f_K(x) = x_0$ and $X = \frac{2}{K + k_2}\nabla f_K$. By `l1_branch_mem_excludedResonanceSet`, every such point with $k_2 > 0$ lies precisely on the $\ell = 1$ branch of the paper's excluded resonance locus $\mathbb{J}$ (for instance, $(k_1, k_2) = (2, 1)$ on unit $S^2$ satisfies `celestial_two_one_mem_excludedResonanceSet`), confirming that excluding $\mathbb{J}$ in Theorems 3.1–3.2 is necessary.
   - Outside the $(k_1, k_2) \in \mathbb{R}^+ \times \mathbb{R}^+$ domain of Theorems 3.1–3.2 (a boundary direction noted in Section 4), `counterexample_k₁_zero_sphere` shows that nonzero constant functions $(f \equiv c, X = 0)$ solve the system for $k_1 = 0$ and arbitrary $k_2$; `const_and_vec_eq_zero_of_positive_spaceForm_k₁_zero` classifies all $k_1 = 0$ solutions as $(f = \mathrm{const}, X = 0)$ when $K + k_2 > 4$, while `exists_nonconstant_solution_sphere_of_eq_four_k₁_zero` exhibits a non-constant $\ell = 1$ mode at $k_1 = 0, K + k_2 = 4$.
   - In `Papers/arxiv-2501.07506/VectorFieldBochner.lean` and `Papers/arxiv-2501.07506/TrivializationTheorem.lean`, we also include a supplementary Bochner–Yano–Weitzenböck energy trivialization (`trivialization_of_sphereCurvatureMetric_of_four_le`, `trivialization_of_positive_spaceForm_via_bonnetMyers`) establishing $f = 0, X = 0$ directly via Bonnet–Myers whenever $k_1 > 0$ and $K + k_2 \ge 4$ (without requiring connectedness, $k_2 > 0$, or $(k_1, k_2) \notin \mathbb{J}$).

## Mathematical Scope & Summary

All definitions, geometric constructions, intermediate differential identities, spectral arguments, and theorems of `arXiv:2501.07506v2` are formalized on smooth Riemannian and pseudo-Riemannian manifolds (`ChartedSpace`, `IsManifold`, `RiemannianBundle`, `ContMDiffNondegenerateMetric`, `CovariantDerivative`, `leviCivitaConnection`) under standard Lean axioms (Figures 1–2 are visual plots of the excluded curves $\mathbb{J}$ for $d = 2, 3, 4, 5, K = 1$ and are not formalized as graphics):

1. **Space forms and the Killing–Hopf theorem (Section 2, `main.tex:81–122`)**:
   - **Definition 2.1** (`IsSpaceForm`): complete smooth Riemannian manifolds of constant sectional curvature $K \in \mathbb{R}$, instantiated on $\mathbb{R}^d$ ($K = 0$), $S^d(1/\sqrt{K})$ ($K > 0$), and $\mathbb{H}^d(1/\sqrt{-K})$ ($K < 0$).
   - **Theorem 2.1** (`killingHopf_pos`, `killingHopf_zero`, `killingHopf_neg`, `killingHopf_trichotomy`): existence of a smooth surjective Riemannian universal covering $\pi : \tilde{M} \to M$ ($\tilde{g} = \pi^* g$) globally smoothly isometric to $S^d(1/\sqrt{K})$ ($K > 0$, $d \ge 2$), $\mathbb{R}^d$ ($K = 0$), or $\mathbb{H}^d(1/\sqrt{-K})$ ($K < 0$).
2. **The harmonic–divgrad PDE system and covering pullback (Section 3, `main.tex:125–151`, `398–463`)**:
   - **Definition 3.1** (`IsHarmonicDivGradSolution`, `IsRiemannianHarmonicDivGradSolution`, `isHarmonicDivGradSolution_ofRiemannianBundle_iff`): coupled scalar–vector PDE system $[-k_1 + \Delta] f - 2 \nabla^i h_i = 0$ and $[-k_2 + \Delta] h_i + 2 \nabla_i f = 0$ on general smooth pseudo-Riemannian manifolds and its equivalent Riemannian Levi-Civita formulation, together with pullback invariance under local Riemannian isometries and covering descent.
3. **Fourth-order scalar PDE reduction (Section 3, `main.tex:156–234`)**:
   - **Proposition 3.1** (`fourthOrderOp`, `fourthOrder_divergence_eq`, `fourthOrder_scalar_eq`, `fourthOrder_sub_divergence_eq`): constant-curvature Ricci identity $R_{\beta\delta} = K(d - 1)\gamma_{\beta\delta}$, divergence–rough-Laplacian commutation $-\mathrm{div}(\nabla^*\nabla X) = \Delta(\mathrm{div}\, X) + K(d - 1)\,\mathrm{div}\, X$, shifted parameter $\bar{k}_2 = K(d - 1) - k_2$ (`shiftedParam`), and the fourth-order equations $L(\mathrm{div}\, X) = 0$, $L f = 0$, and $L(f - \mathrm{div}\, X) = 0$ for $L := \Delta^2 + (\bar{k}_2 - k_1 + 4)\Delta - k_1 \bar{k}_2$.
4. **Spectral kernel trivialization of $L$ (Section 3, `main.tex:236–267`)**:
   - **Lemma 3.1** (`sphereLaplacianEig`, `fourthOrderCharPoly`, `excludedResonanceSet`, `fourthOrderOp_sphericalHarmonic`, `eq_zero_of_fourthOrderOp_eq_zero`, `exists_nonzero_fourthOrderOp_eq_zero_of_mem_excludedResonanceSet`, `ker_fourthOrderOp_eq_zero_iff_notMem_excludedResonanceSet`): exact spectral equivalence $\mathrm{Ker}(L) = \{0\} \iff (k_1, k_2) \notin \mathbb{J}$ on $S^d(1/\sqrt{K})$ for $(k_1, k_2) \in \mathbb{R}^+ \times \mathbb{R}^+$, proved via Green's symmetry against spherical harmonics and Stone–Weierstrass uniform density.
5. **Trivialization on spheres and positive-curvature space forms (Section 3.1, `main.tex:287–463`)**:
   - **Theorem 3.1** (`trivialization_of_sphereCurvatureMetric`): for every round sphere $S^d(1/\sqrt{K})$ ($d \ge 1$, $K > 0$) and $(k_1, k_2) \in (\mathbb{R}^+ \times \mathbb{R}^+) \setminus \mathbb{J}$, every smooth solution satisfies $f = 0$ and $X = 0$, proved via Proposition 3.1, Lemma 3.1, and the post-identification energy identity (`eq_zero_of_scalar_eq_divergence`).
   - **Theorem 3.2** (`trivialization_of_positive_spaceForm`, `trivialization_of_positive_spaceForm_finrank`, `trivialization_of_positive_spaceForm_pseudo`): extension to all connected, boundaryless $d$-dimensional ($d \ge 2$) positive-curvature space forms via Killing–Hopf lifting and covering descent.

## Module Map

| Module | Contents |
|:--- |:--- |
| `Papers/arxiv-2501.07506/SpaceFormClassification.lean` | Global smooth `RiemannianIsometry` classification of complete, connected, simply connected flat ($K = 0$) and negative-curvature ($K < 0$) space forms. |
| `Papers/arxiv-2501.07506/SpaceFormKillingHopf.lean` | Definition 2.1 (`IsSpaceForm`), canonical model examples ($\mathbb{R}^d$, $S^d(1/\sqrt{K})$, $\mathbb{H}^d(1/\sqrt{-K})$), and Theorem 2.1 (`killingHopf_pos`, `killingHopf_zero`, `killingHopf_neg`, `killingHopf_trichotomy`). |
| `Papers/arxiv-2501.07506/HarmonicDivGradSystem.lean` | Definition 3.1 (`IsHarmonicDivGradSolution`, `IsRiemannianHarmonicDivGradSolution`, exact equivalence), `roughLaplacian` smoothness, and local-isometry pullback / covering descent. |
| `Papers/arxiv-2501.07506/FourthOrderElimination.lean` | Constant-curvature Ricci contraction, divergence / rough-Laplacian commutation, Proposition 3.1 (`fourthOrderOp`, `fourthOrder_divergence_eq`, `fourthOrder_scalar_eq`, `fourthOrder_sub_divergence_eq`), and post-$f = \mathrm{div}\, X$ energy vanishing (`eq_zero_of_scalar_eq_divergence`). |
| `Papers/arxiv-2501.07506/SpectralKernel.lean` | Lemma 3.1: spectral resonance locus $\mathbb{J}$ (`excludedResonanceSet`), `fourthOrderOp_sphericalHarmonic`, kernel trivialization (`eq_zero_of_fourthOrderOp_eq_zero`), exact equivalence (`ker_fourthOrderOp_eq_zero_iff_notMem_excludedResonanceSet`), and concrete resonance/non-resonance witnesses. |
| `Papers/arxiv-2501.07506/TrivializationTheorem.lean` | Theorem 3.1 (`trivialization_of_sphereCurvatureMetric`), Theorem 3.2 (`trivialization_of_positive_spaceForm`, `trivialization_of_positive_spaceForm_finrank`, `trivialization_of_positive_spaceForm_pseudo`), supplementary Bochner energy theorems (`4 ≤ K + k₂`, `k₁ = 0`), and non-vacuity witnesses including the sub-threshold point `(10, 2)` on unit $S^2$. |
| `Papers/arxiv-2501.07506/VectorFieldBochner.lean` | Supplementary matrix trace-square bound, pointwise Bochner and Yano Ricci–divergence identities, sharp $L^2$ rough-Laplacian bound $K \int \|X\|^2 \le \int \langle \nabla^*\nabla X, X \rangle$, and coupled $L^2$ energy estimates. |
| `Papers/arxiv-2501.07506/CounterexamplesAndSharpness.lean` | General round-sphere Laplace–Beltrami scaling identity, explicit $\ell = 1$ spherical-harmonic solutions on the $\ell = 1$ branch of $\mathbb{J}$ (including `(2, 1)` on unit $S^2$), and $k_1 = 0$ boundary modes. |
| `Papers/arxiv-2501.07506.lean` | Umbrella module re-exporting all modules of `Papers.arxiv_2501_07506`. |
