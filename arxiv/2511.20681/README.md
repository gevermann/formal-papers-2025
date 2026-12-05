# `arxiv-2511.20681` — Inverse Electromagnetic Scattering for Doubly-Connected Cylinders using Convolutional Neural Networks

Complete, `0`-`sorry`, standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) Lean 4 (`v4.36.0`,
`module` system) formalization of:

> Leonidas Mindrinos, Nikolaos Pallikarakis, and Nikolaos L. Tsitsas, *Inverse Electromagnetic
> Scattering for Doubly-Connected Cylinders using Convolutional Neural Networks*,
> `arXiv:2511.20681v2` (`main_v2.tex`).

---

## Formalization Notes

No formalizable mathematical claim in `main_v2.tex` (Leonidas Mindrinos, Nikolaos Pallikarakis, and
Nikolaos L. Tsitsas, *Inverse Electromagnetic Scattering for Doubly-Connected Cylinders using
Convolutional Neural Networks*) required adding repair hypotheses or altering theorem conclusions:
every Lean theorem is proved directly against the verbatim definitions in the manuscript. The
notes below document the verbatim boundary formulas and notational/rounding conventions recorded in
the formalization.

### Typographical and Notational Notes (No Theorem Repairs Needed)

1. **Verbatim Kite Boundary Formula (`main_v2.tex`, Section 2.2, Eq. (5))**:
   The manuscript literally prints
   $$\mathbf{x}(\tau) = (\alpha \cos \tau + \beta \cos(\tau),\, \gamma \sin \tau) + \mathbf{x}_0$$
   with $\cos(\tau)$ instead of the standard kite second-harmonic term $\cos(2\tau)$.
   We preserve this formula verbatim in `Papers.arxiv_2511_20681.kiteCurve`
   (`Papers/arxiv_2511_20681/Defs.lean`) and formalize the exact consequence of the printed
   expression: `kiteCurve_param_shift`, `kite_verbatim_nonidentifiable`,
   `exists_kite_verbatim_nonidentifiable`, and `curveGridRmse_kite_shift` prove that parameter
   shifts $(\alpha + c, \beta - c)$ yield identical boundary curves, identical 3D scattering BVP
   conditions, zero discrete curve-grid RMSE, yet distinct 6-dimensional regression vectors.

2. **Verbatim Star Radial Formula (`main_v2.tex`, Section 2.2, Eq. (6))**:
   The manuscript literally prints
   $$\rho(\tau) = \alpha_0 \left\{ 1 + \frac{1}{2Q} \sum_{q=1}^{Q} \left[ \alpha_q \cos(q\tau) + \beta_q \sin(\tau) \right] \right\}$$
   with $\sin(\tau)$ in place of $\sin(q\tau)$. We preserve this formula verbatim in
   `Papers.arxiv_2511_20681.starRadial` / `Papers.arxiv_2511_20681.starCurve`
   (`Papers/arxiv_2511_20681/Defs.lean`) and formalize the exact non-identifiability under
   perturbations preserving $\sum_q \beta_q$: `starCurve_param_shift_beta`,
   `star_verbatim_nonidentifiable`, `exists_star_verbatim_nonidentifiable`, and
   `curveGridRmse_star_shift`.

3. **Table Rounding & Metric Normalization Notes (Sections 2.1, 2.3, 4, 4.1, 4.5, Appendix A)**:
   - **Table 1 vs. misclassification count report (Section 4.1 and Section 4.5)**:
     In the 9000-sample test set (`3000` samples per class, `85` kites misclassified as peanuts,
     `18` peanuts misclassified as kites, zero star misclassifications), exact fractions equal
     `8897 / 9000 ≈ 0.98856` and `2915 / 3000 ≈ 0.97167`, reported to 3 decimal places in
     Table 1 (`0.988` and `0.972`). Theorem `Papers.arxiv_2511_20681.testConfusionWitness_metrics`
     proves the exact rational values (`8897 / 9000`, `0.994`, `1`) together with explicit
     `< 0.001` bounds (`|8897 / 9000 - 0.988| < 0.001` and `|2915 / 3000 - 0.972| < 0.001`).
   - **Overall RMSE vs. per-coefficient RMSEs (Section 4.1, Tables 3, 5, 7, 9 vs. Appendix A
     Tables A.3, A.5, A.9, A.11)**:
     The paper defines overall multi-output regression RMSE (`vecRMSE`) using the unnormalized
     $\ell_2$ norm $\sqrt{\frac{1}{N} \sum_{n=1}^N \|\hat{\mathbf{s}}_n - \mathbf{s}_n\|_2^2}$,
     whereas `PaperLib`'s `NeuralNetwork.overallRootMeanSquareError` normalizes by $1/(NP)$ so
     `vecRMSE = √P * NeuralNetwork.overallRootMeanSquareError`
     (`vecRMSE_eq_sqrt_mul_overallRMSE`). Theorem
     `Papers.arxiv_2511_20681.paper_coeff_rmse_reconciled` verifies that the reported test RMSEs
     in Tables 3, 5, 7, and 9 match $\sqrt{P^{-1} \sum_j \mathrm{RMSE}_j^2}$ (i.e.,
     `overallRootMeanSquareError`) to within `10⁻⁴`.
   - **Outgoing radiation sign convention (Sections 2.1 and 2.3)**:
     Under the manuscript's $e^{-i\omega t}$ time-harmonic convention, `HasFarFieldPattern2D` uses
     the conjugate-consistent outgoing asymptotic factor
     $\sqrt{R}\,e^{-i\kappa R}\,u_{\mathrm{scat}}(R\hat{x}) \to u^\infty(\hat{x})$.

## Source & Attribution

- **Title**: *Inverse Electromagnetic Scattering for Doubly-Connected Cylinders using Convolutional Neural Networks*
- **Author(s)**: Leonidas Mindrinos, Nikolaos Pallikarakis, Nikolaos L. Tsitsas
- **Copyright**: Copyright © 2025 Leonidas Mindrinos, Nikolaos Pallikarakis, Nikolaos L. Tsitsas (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2511.20681v2 (`arXiv:2511.20681v2`, `main_v2.tex`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Architecture

- **`Papers/arxiv-2511.20681.lean`** — Pure re-export umbrella module.
- **`Papers/arxiv-2511.20681/Defs.lean`** — Paper geometry constants (`0.8`, `128`, `32`, `Q = 5`),
  equidistant angular grids, 3-class obstacle enumeration (`ObstacleClass`), verbatim boundary curve
  parameterizations (`PeanutParams`/`peanutCurve`, `KiteParams`/`kiteCurve`,
  `StarParams`/`starCurve`) with exact verbatim parameter-shift symmetries, 3D extruded cylindrical
  domains and normals (`extrudeZ`, `cylinderSurface`, `diskOpen2D`, `exteriorDomain2D`,
  `annulus2D`, `liftNormal3D`), physical scattering regimes (`ScatteringRegime`,
  `IsPhysicalRegime`, `paperRegime`), and dependent type-indexed Circular CNN / MLP weight and
  dropout-mask specifications (`CircularCNNSpec`, `CircularCNNWeights`, `ConfusionCounts`,
  `ExperimentTaskSpec`, `SplitMetricsRow`, `NoiseMetricsRow`).
- **`Papers/arxiv-2511.20681/Scattering.lean`** — 3D time-harmonic Maxwell system
  (`SatisfiesScalarMaxwell`, `SatisfiesDoublyConnectedMaxwell`) bridged to
  `Electromagnetism.SatisfiesComplexMaxwellEquations`, Leontovich impedance boundary condition with
  $C^1(\Gamma_1)$ regularity (`SatisfiesLeontovichIBC`, `SatisfiesC1LeontovichIBC`), exterior
  transmission boundary conditions (`SatisfiesTransmissionBC`), coupled 3D BVP predicate
  (`Solves3DScatteringBVP`), geometric outward normal regularity and admissibility
  (`IsOutwardUnitNormal2D`, `IsAdmissibleScatteringBVP`, `diskOpen2D_regular_and_annulus_connected`,
  `isOutwardUnitNormal2D_diskOpen2D_unique`), separation of cylindrical $e^{i\beta z}$ fields to 2D
  Helmholtz equations (`cylindricalReduction_helmholtz2D` and exterior/interior specializations),
  oblique TM incident plane wave solutions, the 2D radiating Hankel fundamental solution
  `helmholtzFundSol2D` satisfying $(\Delta + \kappa_0^2)\Phi = 0$ away from the diagonal, and the
  isometric channel-major far-field reshape equivalence `farFieldReshape`.
- **`Papers/arxiv-2511.20681/CircularCNN.lean`** — Dependent evaluation of the multiscale circular
  CNN stack (`evalConvStack`), SE-style angular channel attention (`evalAttentionOpt`), $1 \times 1$
  bottleneck convolution (`evalBottleneck`), flattening and MLP head with `LayerNorm`, `Swish`,
  and inverted `Dropout` (`evalDenseStack`, `evalCircularCNNLogits`, `evalCircularCNN`), simplex
  classification output (`Finset.IsSimplexWeightOn`), $L_2$ regularization (`denseL2RegPenalty`),
  categorical cross-entropy and MSE objectives (`categoricalCrossEntropy`, `mseLoss`), norm-clipped
  optimizer updates (`adamClipStep`), full $C^\infty$ smoothness (`contDiff_evalCircularCNN`),
  stride-`1` cyclic angular shift equivariance (`evalFeatureMap_circShiftSeq`), and exact Appendix A
  network specifications (`tabAp1Spec`, `tabAp2Spec`, `tabAp4Spec`, `tabAp7Spec`, `tabAp10Spec`).
- **`Papers/arxiv-2511.20681/InverseProblems.lean`** — 2D outgoing radiating far-field limit
  `HasFarFieldPattern2D`, open uniqueness problem predicate `InverseScatteringUniqueness` and its
  contrapositive distinguishability consequence, concrete intended-domain verbatim kite and star
  non-identifiability theorems, `StandardScaler` standardization (`standardScaleCol`,
  `standardScaleDataset`, `inverseStandardScaleVal`), multi-output regression `vecRMSE` and
  `multiOutputR2` bridges (`overallRootMeanSquareError`, `varianceAccountedFor`, `vecVAF`),
  `3 × 3` confusion metrics bridged to `ProbabilityTheory.classificationAccuracy` and Voronoi
  clusters (`testConfusionWitness_metrics`), the end-to-end divide-and-conquer pipeline
  (`evalDivideAndConquer` with strict-maximum and $> 1/2$ confidence guarantees), boundary grid
  error `curveGridRmse`, experimental table and per-coefficient RMSE reconciliations, and the joint
  intended-domain non-vacuity witness `paper_domain_joint_nonvacuity_witness`.

---

## Upstream Layer Reuse (`Mathlib` / `TauCeti` / `PaperLib`)

- **`Mathlib`**: `EuclideanSpace ℝ (Fin d)`, `PiLp 2`, `Matrix.Norms.Frobenius`, `ContDiffOn`,
  `HasFDerivAt`, `MeasureTheory`, `Complex.log`, `Real.exp`, `Finset.sum`, `Fin.castOrderIso`.
- **`TauCeti`**: `TauCeti.Analysis.Matrix.Frobenius`.
- **`PaperLib`**:
  - `PaperLib.Analysis.Electromagnetism.Basic` (`Vec3R`, `Vec3C`, `curl3DC`, `div3DC`,
    `SatisfiesComplexMaxwellEquations`, `planeWaveField`, `planeWaveMagneticField`).
  - `PaperLib.Analysis.CylinderFunction.Hankel` (`hankelH1Zero`,
    `laplacian_hankelH1Zero_add`).
  - `PaperLib.Analysis.GibbsMeasuresAs.LogSumExp` (`Finset.softmax`, `Finset.IsSimplexWeightOn`,
    `Finset.softmax_isSimplexWeightOn`).
  - `PaperLib.NumericalAnalysis.BoundaryElement.PlanarKernel` (`BoundaryElement.IsClosedCurve`).
  - `PaperLib.NumericalAnalysis.CircularConvolution` *(authored in Layer 3 for this
    formalization; documented in `PaperLib/NumericalAnalysis/CircularConvolution`)* —
    `matrixFrobeniusEquiv`, `reshapeChannels`, `flattenSeq`, `leftPadWidth`, `rightPadWidth`,
    `convOutLen`, `circularPad`, `circShiftSeq`, `ConvKernel`, `circularConv1D`,
    `pointwiseConv1D`, `swish`, `layerNormVec`, `layerNormSeq`, `globalAvgPool`,
    `ChannelAttentionBlock`, `applyAttention`, `clipNorm`.
  - `PaperLib.NumericalAnalysis.NeuralNetwork.{Defs,PhysicsInformed}` (`AffineLayer`, `relu`,
    `overallRootMeanSquareError`, `overallRootMeanSquareError_triangle`, `rootMeanSquareError`).
  - `PaperLib.Statistics.{Nonparametric.HigherMoments,GoodnessOfFit.VarianceAccountedFor,Clustering.KMeans}`
    (`sampleMean`, `sampleVariance`, `sampleStdDev`, `centerVec`, `centeredL2Norm`,
    `standardizeVec`, `residualSumSquares`, `totalSumSquares`, `varianceAccountedFor`, `vecVAF`,
    `voronoiCluster`, `isClusterPartition_voronoiCluster`, `classificationAccuracy`).

---

## Source Correspondence Table

| `main_v2.tex` Location | Mathematical Content | Lean Declarations (`Papers.arxiv_2511_20681`) |
|:--- |:--- |:--- |
| §2.1, Eq. (1) | 3D time-harmonic Maxwell system in exterior $\Omega_{\mathrm{ext}}$ and coated $\Omega_{\mathrm{int}}$ | `SatisfiesScalarMaxwell`, `satisfiesScalarMaxwell_iff_complexMaxwell`, `SatisfiesDoublyConnectedMaxwell`, `exists_satisfiesDoublyConnectedMaxwell`, `exists_not_satisfiesDoublyConnectedMaxwell` |
| §2.1, Eqs. (2)–(3) | Leontovich impedance BC with $\lambda \in C^1(\Gamma_1)$, exterior transmission BC, coupled BVP, outward normal geometry | `crossProduct_tangentialTrace_normal_eq`, `SatisfiesLeontovichIBC`, `SatisfiesC1LeontovichIBC`, `SatisfiesTransmissionBC`, `Solves3DScatteringBVP`, `IsOutwardUnitNormal2D`, `diskOpen2D_regular_and_annulus_connected`, `isOutwardUnitNormal2D_diskOpen2D`, `isOutwardUnitNormal2D_diskOpen2D_unique`, `IsAdmissibleScatteringBVP` |
| §2.2, Cylindrical reduction | Reduction of 3D $e^{i\beta z}$ Maxwell fields to 2D Helmholtz equations | `partialDeriv2DC`, `laplacian2DC`, `cylindricalHarmonicField`, `div3DC_eq_zero_of_satisfiesScalarMaxwell`, `curlCurl3DC_eq_of_satisfiesScalarMaxwell`, `cylindricalReduction_helmholtz2D`, `cylindricalReduction_exterior_helmholtz2D`, `cylindricalReduction_interior_helmholtz2D` |
| §2.2, Incident wave & exterior geometry | Oblique TM incident wave, wavenumbers, $\partial\Omega_0$ ($r = 0.8$), grid $\mathcal{T} = 128$ | `exteriorCircleRadius`, `boundaryGridCount`, `equidistantAngle`, `exteriorCircle`, `ScatteringRegime`, `IsPhysicalRegime`, `paperRegime`, `scalarIncidentWave`, `incidentField3D`, `incidentMagField3D`, `paperRegime_dispersion_and_normal` |
| §2.2, Eqs. (4)–(6) | Peanut, verbatim kite, and verbatim star boundary parametrizations and impedance range $\lambda \in [0.1, 10]$ | `ObstacleClass`, `PeanutParams`, `peanutRadial`, `peanutCurve`, `KiteParams`, `kiteCurve`, `kiteCurve_param_shift`, `StarParams`, `starRadial`, `starCurve`, `starCurve_param_shift_beta`, `paperImpedanceLow`, `paperImpedanceHigh`, `paperFixedImpedance` |
| §2.2, Direct problem & measurements | 2D radiating Helmholtz fundamental solution and flattened $C_0 T_0$ far-field measurement channels | `helmholtzFundSol2D`, `laplacian2DC_helmholtzFundSol2D_add`, `farFieldReshape`, `farFieldInner`, `packFarFieldChannels`, `farFieldVec2`, `farFieldVec4`, `farFieldVec8`, `farFieldSample_paper_dims` |
| §2.3, Inverse problem discussion | Outgoing far-field pattern uniqueness, open inverse uniqueness predicate, verbatim kite/star non-identifiability | `HasFarFieldPattern2D`, `hasFarFieldPattern2D_unique`, `InverseScatteringUniqueness`, `inverseScatteringUniqueness_distinguishes_obstacles`, `kite_verbatim_nonidentifiable`, `exists_kite_verbatim_nonidentifiable`, `star_verbatim_nonidentifiable`, `exists_star_verbatim_nonidentifiable` |
| §§3.1–3.3 | Reshaping, circular padding & strided 1D Conv, Swish, multiscale stack, SE channel attention, $1 \times 1$ bottleneck | `PaperLib.NumericalAnalysis.CircularConvolution` (`circularPad`, `circularConv1D`, `swish`, `applyAttention`, `pointwiseConv1D`), `evalConvStack`, `evalAttentionOpt`, `evalBottleneck`, `evalFeatureMap`, `evalFeatureMap_circShiftSeq` |
| §§3.4–3.5 | MLP inversion head, `LayerNorm`, `Dropout`, $L_2$ penalty, Softmax simplex output, losses, clipped Adam update, $C^\infty$ smoothness | `invertedDropout`, `evalDenseHidden`, `evalDenseStack`, `evalCircularCNNLogits`, `evalCircularCNN`, `evalCircularCNN_isSimplexWeightOn`, `denseL2RegPenalty`, `categoricalCrossEntropy`, `mseLoss`, `adamClipStep`, `contDiff_evalCircularCNN` |
| §4, Input-output summary table | `StandardScaler` preprocessing, `80/10/10` splits, $\mathrm{RMSE}$ and multi-output $R^2$, task specifications | `standardScaleCol`, `standardScaleDataset`, `inverseStandardScaleVal`, `farFieldReshape_standardScaleDataset`, `IsEightyTenTenSplit`, `vecRMSE`, `vecRMSE_eq_sqrt_mul_overallRMSE`, `multiOutputR2`, `multiOutputR2_eq_weighted_vaf`, `classificationTaskSpec`--`starVarLamTaskSpec` |
| §§4.1, 4.5, Classification tables | Classification accuracy, per-class recall, confusion counts bridged to Voronoi clusters, 9000-sample witness | `confusionAccuracy`, `confusionRecall`, `confusionFromPredictions`, `confusionAccuracy_confusionFromPredictions_eq_weighted_voronoi`, `testConfusionWitness`, `testConfusionWitness_metrics` |
| §§4.2–4.4, Regression tables & Appendix A | Divide-and-conquer pipeline, curve RMSE metric, Appendix A architectures, experimental & per-coefficient RMSE reconciliations, joint witness | `argmaxClass`, `evalDivideAndConquer`, `evalDivideAndConquer_fst_eq_of_prob_gt_half`, `curveGridRmse`, `curveGridRmse_kite_shift`, `curveGridRmse_star_shift`, `tabAp1Spec`--`tabAp10Spec`, `paper_taskSpecs_match_tabAp`, `paper_experimental_tables_verified`, `paper_coeff_rmse_reconciled`, `paper_domain_joint_nonvacuity_witness` |
