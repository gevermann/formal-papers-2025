# Physics-Informed Kolmogorov-Arnold Networks for Multi-Material Elasticity (`arXiv:2508.16999v1`)

Lean 4 (`v4.36.0`, `module` system) formalization of:

> **Yanpeng Gong, Yida He, Yue Mei, Xiaoying Zhuang, Fei Qin, and Timon Rabczuk**,
> *Physics-Informed Kolmogorov-Arnold Networks for multi-material elasticity problems in electronic packaging*,
> `arXiv:2508.16999v1` (`arXiv:2508.16999v1`), *Applied Mathematical Modelling* **156** (2026), 116793
> (DOI `10.1016/j.apm.2026.116793`, compiled source `PIKAN_manuscritp.tex`).

- **Umbrella target**: `Papers.arxiv_2508_16999` (`Papers/arxiv_2508_16999.lean`)
- **Primary namespace**: `Papers.arxiv_2508_16999` (with reusable Kolmogorov–Arnold network infrastructure in `NeuralNetwork` under `PaperLib.NumericalAnalysis.KolmogorovArnold.Basic` and `PaperLib.NumericalAnalysis.KolmogorovArnold.SplineLayer`)

---

## Source & Attribution

- **Title**: *Physics-Informed Kolmogorov-Arnold Networks for multi-material elasticity problems in electronic packaging*
- **Author(s)**: Yanpeng Gong, Yida He, Yue Mei, Xiaoying Zhuang, Fei Qin, Timon Rabczuk
- **Copyright**: Copyright © 2026 Yanpeng Gong, Yida He, Yue Mei, Xiaoying Zhuang, Fei Qin, Timon Rabczuk (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2508.16999 (`arXiv:2508.16999v1`); DOI: https://doi.org/10.1016/j.apm.2026.116793; Applied Mathematical Modelling 156 (2026) 116793
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` (`## Formalization Notes`) file are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

---

## Scope and Mathematical Coverage

This formalization covers all analytical equations, variational principles, network architectures, boundary-distance constructions, quadrature schemes, interface-penalty comparisons, and multi-material structural benchmark geometries across Sections 2–5 and Appendices A–B of `PIKAN_manuscritp.tex`:

1. **Continuum Elasticity, Deep Energy Method & Admissible Trial Spaces (Section 2, Section 4)**:
   - Infinitesimal Fréchet strain tensor fields on `EuclideanSpace ℝ (Fin d)`, planar displacement magnitude $u_{\mathrm{mag}} = \sqrt{u_x^2 + u_y^2} = \|\mathbf{u}\|_2$, isotropic plane-stress, plane-strain, and 3D Hooke–Lamé constitutive laws, strict positive definiteness of quadratic strain energy density on nonzero symmetric strains, and planar von Mises stress.
   - Variational principle of minimum potential energy ($\mathcal{L}(\mathbf{u}) = \Psi_{\mathrm{in}}(\mathbf{u}) - \Psi_{\mathrm{ex}}(\mathbf{u})$), global optimality of weak virtual-work equilibrium fields with almost-everywhere strain uniqueness, concrete 2D continuum witnesses, and multi-material domain-partition strain energy additivity ($\sum_{i=1}^n \Psi_{\mathrm{in}}^{m_i}$).
   - Euclidean distance function $D(\mathbf{x}) = \min_{\mathbf{y} \in \Gamma_u} \|\mathbf{x} - \mathbf{y}\|$ (`Metric.infDist` attainment on nonempty compact boundaries and exact zero locus on closed boundaries) and Hadamard admissible displacement predictors $\mathbf{u}^{\mathrm{pred}}(\mathbf{x}) = \mathbf{P}(\mathbf{x}) + \mathbf{D}(\mathbf{x}) \odot \mathbf{F}(\mathbf{x}; \boldsymbol{\theta})$ enforcing both full Dirichlet and split-component symmetry boundary conditions identically with zero boundary collocation loss.
2. **Kolmogorov–Arnold Networks, B-Spline Edge Layers & Multi-Material Kink Expressivity (Section 3.1–3.2, Section 4, Appendices A–B)**:
   - Unscaled and scaled-residual KAN layers, exact two-layer $[n, 2n+1, 1]$ Kolmogorov–Arnold superposition realization, intermediate `tanh` range clamping into $(-1, 1)^{N_{l+1}}$ with unbounded final-layer output surjectivity, coordinate normalization $\tilde{\mathbf{x}} = \mathbf{x} / L$ with Fréchet strain scaling, and exact trainable parameter accounting ($N_l N_{l+1}(G + k + 2)$ per layer, matching Table 1 and all Section 5 / Appendix B configurations).
   - Clamped Cox–de Boor B-spline edge activations (`BSpline.clampedBasis`, `BSpline.clampedUniformKnot`), partition-of-unity constant reproduction, compact local-support invariance of single-coefficient updates, and explicit 2D bimaterial elastic strip theorems proving that a single B-spline KAN (`bimaterialStripKANChain`, `bimaterialStripDeepKANChain`) and the `pikanPredictor` instantiation with `P = 0` and `D(x) = (1, 0)` realize the exact global potential-energy minimizer (continuous displacement vanishing on $x_0 = 0$, discontinuous normal strain, continuous normal traction across the interface), whereas no single smooth `tanh`-activated MLP (`NeuralNetwork.ANN`) — either unmasked or masked via `scalarAdmissibleDisp 0 (fun z ↦ z 0)` — can represent the kinked equilibrium displacement.
   - Relative-loss early-stopping criterion, strict depth parameter hierarchies, non-nestedness of uniform B-spline knot grids ($G = 2$ vs. $G = 3$), and non-monotonicity of discrete relative $L_2$ approximation error under uniform grid refinement (Appendix B).
3. **Planar Mesh Quadrature & Discrete Error Metrics (Section 3.3, Section 5)**:
   - Planar triangle centroid quadrature versus Delaunay median-dual vertex quadrature (`Polygon.signedArea`): proof that connecting a triangle's centroid to its three edge midpoints partitions the triangle into three corner quadrilaterals each of exact area $\frac{1}{3}|T|$, total control-area conservation across arbitrary triangulations, affine exactness of both schemes, exact $\frac{1}{3}$ quadratic error ratio in favor of centroid quadrature on homogeneous quadratics, and zero centroid error versus $\frac{1}{3}(\psi_1 - \psi_2)$ Delaunay interface bias on a two-material split square, alongside composite 2D trapezoidal, Simpson, and Monte Carlo quadrature rules and guarded pointwise/relative/$L_2$ error metrics.
4. **Multi-Material Structural Benchmarks & CENN Comparison (Sections 5.1–5.4)**:
   - **Cantilever beams (Section 5.1)**: exact clamped distance $D(x, y) = x$, straight, wavy (two circular arcs of radius $\sqrt{85}$ proved point-reflection antisymmetric about $(4, 1)$, $C^1$-smooth with common slope $-2/9$ at $x = 4$, and splitting $[0, 8] \times [0, 2]$ into equal areas $8$ and $8$), stepped, and three-layer composite ($E_3 / E_1 = 100/3$) cantilever models, plus CENN interface-penalty positivity, strict antitonicity, asymptotic limits of $\beta = -\lambda \ln(\tanh(N_{\mathrm{inter}} / N_{\mathrm{dom}}))$, and parameter comparison (`1,050` vs. `3,564`).
   - **Perforated heterogeneous plate, DBC substrate & TGV-Cu CMP structures (Sections 5.2–5.4)**: quarter-plate split-component symmetry mask and four-quadrant biaxial parity extension preserving strain energy density; DBC equivalent pure-bending traction $f_M(y) = \frac{12 M}{h^3} y = 1200 y$ with zero resultant force, exact resultant moment $M$, composite flexural rigidity, exact plane-stress pure-bending kinematics with roller and neutral-axis pin boundary conditions, three-layer potential energy additivity, and alumina-to-copper axial stress jump ratio $135 / 64 > 2$ at $y = \pm 0.24$; and single-via, Type-1/Type-2 rough-interface ($R_1 = 0.1, R_2 = 0.05$), and dual-via TGV-Cu domain partitions and exact bottom clamping distance $D(x, y) = y$.

**Empirical numerical experiments**: Iterative L-BFGS neural network optimization trajectories on GPU hardware and reference Abaqus/FEM (`CPS4R`) contour comparisons in Section 5 and Appendix B are empirical numerical experiments rather than analytical theorems; their discrete objective functionals, stopping criteria, quadrature discretizations, parameter counts, and exact analytical benchmark properties are formalized directly.

---

## Module Mapping

| Module | Lines | Source Sections & Labels (`PIKAN_manuscritp.tex`) | Mathematical Contents |
| :--- | ---: | :--- | :--- |
| [`PaperLib/NumericalAnalysis/KolmogorovArnold/Basic.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/NumericalAnalysis/NeuralNetwork/KolmogorovArnold/Basic.lean) | 1,141 | Sec. 3.1–3.2 (`\label{eq:kolmogorov_arnold_theorem}`–`\label{eq:kan_final_output}`) | `KANLayer`, `ScaledKANLayer`, matrix-before-row-sum identity, post-sum non-commutativity, `KANChain`, `[n, 2n+1, 1]` superposition, `tanh` hidden-state bounds, output surjectivity, `ContDiff` transfer |
| [`PaperLib/NumericalAnalysis/KolmogorovArnold/SplineLayer.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/NumericalAnalysis/NeuralNetwork/KolmogorovArnold/SplineLayer.lean) | 1,094 | Sec. 3.1, Sec. 4 | `bsplineEdgeAct`, `uniformBSplineEdgeAct`, `kanHeteroSplineParams`, `kanScaledLayerParams`, `kanChainParams`, partition-of-unity & local support, degree-1 kink expressivity vs. smooth `tanh`-MLP rigidity |
| [`Defs.lean`](Papers/arxiv_2508_16999/Defs.lean) | 54 | Sec. 2, Sec. 3.3, Sec. 5 | Shared carriers `IsotropicModuli` (`E`, `ν`) and `PlanarTriangle` (`v0`, `v1`, `v2`) |
| [`ElasticityEnergy.lean`](Papers/arxiv_2508_16999/ElasticityEnergy.lean) | 1,486 | Sec. 2 (`\label{eq:energy_loss}`–`\label{eq:generalized_network_optimization}`), Sec. 4, Sec. 5 | `dispStrainField`, `dispMagnitude`, `IsotropicModuli`, Hooke–Lamé energy positivity, `planarVonMisesStress`, minimum potential energy & strain uniqueness, `boundaryDistance`, `admissibleDisp`, concrete 2D continuum witnesses |
| [`TriangularQuadrature.lean`](Papers/arxiv_2508_16999/TriangularQuadrature.lean) | 1,416 | Sec. 3.3 (`\label{eq:triangular_integration}`, Figs. 3–4), Sec. 5 (`\label{eq:absolute_error}`–`\label{eq:relative_l2_error}`) | `PlanarTriangle`, median-dual equal-thirds quadrilateral areas, `centroidMeshQuad` vs. `delaunayMeshQuad`, affine exactness, `1/3` quadratic error ratio, bimaterial interface error, discrete error metrics |
| [`PIKANFramework.lean`](Papers/arxiv_2508_16999/PIKANFramework.lean) | 1,406 | Sec. 3.1–3.2 (`\label{eq:coordinate_normalization}`, L382), Sec. 4, App. A, App. B | `coordNormalize`, `pikanPredictor`, `pikanBSplinePredictor`, Line 382 repair & counterexample, 2D bimaterial strip single-KAN global minimum vs. `tanh`-MLP impossibility, early stopping, Appendix B non-monotone refinement |
| [`CantileverBeams.lean`](Papers/arxiv_2508_16999/CantileverBeams.lean) | 1,439 | Sec. 5.1 | Clamped cantilever distance $D(x, y) = x$, straight, $C^1$ antisymmetric wavy ($r = \sqrt{85}$), stepped, and 3-layer composite beams, equal subdomain areas, CENN loss & penalty $\beta$ analysis, `1,050` vs. `3,564` parameter counts |
| [`PerforatedPlate.lean`](Papers/arxiv_2508_16999/PerforatedPlate.lean) | 830 | Sec. 5.2 (`\label{fig:heterogeneous_plate_model}`, L835–958) | Perforated quarter-plate geometry, split-component symmetry mask, four-quadrant biaxial parity extension & strain-energy invariance, `1,750` KAN count, Line 860 CENN `4,802` vs. `9,604` count |
| [`PackagingStructures.lean`](Papers/arxiv_2508_16999/PackagingStructures.lean) | 906 | Sec. 5.2–5.4 | Re-export of `PerforatedPlate`, DBC equivalent moment traction & sandwich pure-bending kinematics/stress jump (`135 / 64`), single/rough/dual TGV-Cu CMP models |
| [`../arxiv-2508.16999.lean`](Papers/arxiv_2508_16999/) | 126 | Full manuscript | Root paper umbrella re-exporting all seven paper modules |

---

## Formalization Notes

Two minor notational/counting discrepancies and three figure-to-text conventions in compiled `PIKAN_manuscritp.tex` (`arXiv:2508.16999v1`) are documented below together with Lean 4 counterexamples and repaired or reconciled formulations:

1. **Section 3.1, `PIKAN_manuscritp.tex:382` — Matrix-dimension and summation-order shorthand in KAN layer propagation (Case 1, repaired)**:
   - Line 382 (unnumbered inline definition immediately following Eq. (16), compared against Eq. (10) `\label{eq:vector_form}`, Eq. (13) `\label{eq:scaling_matrix}`, Eq. (14) `\label{eq:scaled_activation}`, and Eq. (15) `\label{eq:kan_final_output}`) summarizes the $l$-th scaled residual KAN layer as
     \[
       \boldsymbol{\Phi}_l^*(\mathbf{x}^{(l)})
       = \boldsymbol{\Phi}_l(\mathbf{x}^{(l)}) \odot \mathbf{M}_l + \mathbf{W}_l \cdot \sigma(\mathbf{x}^{(l)}).
     \]
     In Eq. (10), $\boldsymbol{\Phi}_l(\mathbf{x}_l) \in \mathbb{R}^{N_{l+1}}$ is already summed over $i = 1, \dots, N_l$, whereas $\mathbf{M}_l \in \mathbb{R}^{N_{l+1} \times N_l}$ is an $N_{l+1} \times N_l$ matrix; whenever $N_l \neq 1$ (such as $(N_0, N_1) = (2, 5)$ in the `[2, 5, 5, 5, 2]` benchmark architecture), the shapes differ and post-summation vector scaling cannot represent distinct per-edge factors $m_{j,1} \neq m_{j,2}$ from Eq. (15).
   - **Counterexample**: `Papers.arxiv_2508_16999.line382_postSum_counterexample_two_five` (`Papers/arxiv_2508_16999/PIKANFramework.lean`) and `NeuralNetwork.not_forall_postSumScale_eq_eval_two_five` (`PaperLib/NumericalAnalysis/KolmogorovArnold/Basic.lean`).
   - **Repaired formulation**: `Papers.arxiv_2508_16999.line382_repaired_scaled_layer_eq` and `NeuralNetwork.ScaledKANLayer.scaledMatrix_mulVec_one_add_baseWeight_mulVec`, applying entrywise Hadamard scaling to the unsummed $N_{l+1} \times N_l$ edge-evaluation matrix prior to summing over $i = 1, \dots, N_l$, matching Eq. (15).

2. **Section 5.2, `PIKAN_manuscritp.tex:860` — Single-subdomain vs. two-subdomain CENN trainable parameter count (Case 1, repaired)**:
   - For the two-material perforated plate benchmark (Material 1 inner ring and Material 2 outer region), line 860 states: *"In CENN, each material domain employs a separate MLP with 6 hidden layers of 30 neurons each, totaling 4,802 trainable parameters."*
   - **Counterexample and repaired accounting**: On canonical `NeuralNetwork.ANN` carriers (`Papers/arxiv_2508_16999/PerforatedPlate.lean`), `Papers.arxiv_2508_16999.paramCount_cennPlateSubdomainMLP` proves that a **single** `[2, 30, 30, 30, 30, 30, 30, 2]` MLP has $(2 \times 30 + 30) + 5 \times (30 \times 30 + 30) + (30 \times 2 + 2) = 4{,}802$ trainable parameters, whereas `Papers.arxiv_2508_16999.two_subdomain_cenn_paramCount_eq_9604` proves that two separate subdomain MLPs total $2 \times 4{,}802 = 9{,}604 \neq 4{,}802$ parameters (consistent with Section 5.1, `PIKAN_manuscritp.tex:658`, where two `[2, 20, 20, 20, 20, 20, 2]` MLPs of $1{,}782$ parameters each sum to `3,564`).

3. **Geometric and sign conventions across figures and text (`PIKAN_manuscritp.tex:499,966,1193`)**:
   - **Stepped cantilever interface (`PIKAN_manuscritp.tex:499` vs. `fig_cantilever_stepped_interface.pdf`)**: Line 499 gives parameters $a = 1.2$, $b = 0.8$, $d = 4$, $e = 0.4$, while `fig_cantilever_stepped_interface.pdf` places the larger bottom thickness $1.2$ on the left half $0 \le x \le 4$ and steps down by $e = 0.4$ to $0.8$ on $4 \le x \le 8$. `Papers.arxiv_2508_16999.steppedInterfaceHeight` (`Papers/arxiv_2508_16999/CantileverBeams.lean`) follows the literal text assignment ($0.8$ on $[0, 4]$ and $1.2$ on $(4, 8]$); by reflection symmetry, both orientations have step height $0.4$ and equal subdomain areas $8$ (`volume_steppedLowerDomain`, `volume_steppedUpperDomain`).
   - **DBC equivalent bending traction sign (`PIKAN_manuscritp.tex:966` vs. `fig27c_equivalent_loading.pdf`)**: Eq. (27) writes $f_M(y) = \frac{12 M}{h^3} y = 1200 y$ for $y \in (-0.5, 0.5)$, while `fig27c_equivalent_loading.pdf` depicts compressive ($-x$) traction for $y > 0$ and tensile ($+x$) traction for $y < 0$, matching $\sigma_{xx}(x, y) = -E(y)\kappa y$ (`Papers.arxiv_2508_16999.sandwichPureBendingDisp_resultant_moment`, `Papers/arxiv_2508_16999/PackagingStructures.lean`).
   - **Dual-via TGV-Cu spacing (`PIKAN_manuscritp.tex:1193` vs. `fig34d_dual_via.pdf`)**: With $L = 1$, $a = 0.4$, $b = 0.3$, `fig34d_dual_via.pdf` partitions $[0, 2] \times [0, 1]$ into horizontal strips $(b, a, 2b, a, b) = (0.3, 0.4, 0.6, 0.4, 0.3)$, so `0.6` is the inner edge-to-edge glass gap $2b$ between the two vias while the via centers lie at $x = 0.5$ and $x = 1.5$ (center-to-center distance `1.0`), formalized in `Papers.arxiv_2508_16999.tgvDual_fig34d_partition` and `Papers.arxiv_2508_16999.tgvDual_fig34d_spacing_relations` (`Papers/arxiv_2508_16999/PackagingStructures.lean`).
