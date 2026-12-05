module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sayanho Biswas, Soumitro Banerjee, Viktor
   Avrutin, Iryna Sushko, "Doubling bifurcations of invariant closed curves in 3D maps",
   arXiv:2509.12943 (v1), https://arxiv.org/abs/2509.12943v1. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2509_12943.InvariantCurves.DoublingBundle
public import Papers.arxiv_2509_12943.InvariantCurves.DoublingStripManifold
public import Papers.arxiv_2509_12943.InvariantCurves.PoincareModels
public import Papers.arxiv_2509_12943.InvariantCurves.ResonantScenarios
public import Papers.arxiv_2509_12943.InvariantCurves.RotationAndPerturbation

/-!
# Doubling Bifurcations of Invariant Closed Curves in 3D Maps: Topology, Obstructions, and Scenarios

Umbrella module re-exporting the topological, bundle-theoretic, spectral, and bifurcation results
from Sections 1–3 (excluding the even-period parity note) and Section 4.6 of Sayanho Biswas,
Soumitro Banerjee, Viktor Avrutin, and Iryna Sushko, *Doubling bifurcations of invariant closed
curves in 3D maps* (`arXiv:2509.12943v1`).

## Submodules

* `Papers.arxiv_2509_12943.InvariantCurves.PoincareModels`: invariant closed curves
  (`IsInvariantClosedCurve`), loop-doubled pairs (`IsLoopDoubledPair`), explicit $C^\infty$ 3D
  models (`poincareLoopModel`, `poincareMobiusModel`), and second Poincaré section
  indistinguishability (`secondPoincareSection_indistinguishability`).
* `Papers.arxiv_2509_12943.InvariantCurves.DoublingBundle`: doubling tangent line bundle $w_1$
  dichotomy (`IsCylindricalDoubling`, `IsMobiusDoubling`), strip boundary double cover
  (`DoublingBoundary`, `doublingBoundaryProj`), discrete chain & angle-sum holonomy
  (`chainHolonomySign`, `cumulativeAngleSum_mod_twoPi_eq_zero_or_pi`), Gardini–Sushko prediction
  analysis (`GardiniSushkoPrediction`), and the $\omega$-limit set obstruction for the Dominant
  Lyapunov Bundle (`dominantLyapunovBundle_resonant_obstruction`).
* `Papers.arxiv_2509_12943.InvariantCurves.ResonantScenarios`: resonant ICC stability regimes
  (`IsPSSSPt`, `IsPUSSPt`, `IsQUSSPt`, `IsQUUSPt`), Assumptions A1–A3 (`ResonantICCHypotheses`),
  both doubling scenario transition theorems, explicit 3D polynomial witnesses
  (`resonantScenarioMap`, `nonvacuity_saddleDoublesFirst`, `nonvacuity_nodeDoublesFirst`), and the
  saddle-focus Jacobian obstruction (`IsSaddleFocusJacobian`,
  `not_exists_smooth_invariant_curve_of_saddleFocus_neg_real`).
* `Papers.arxiv_2509_12943.InvariantCurves.RotationAndPerturbation`: quasiperiodic rational
  approximation (`Dynamics.circleRotation`, `quasiperiodic_rational_approx`,
  `quasiperiodic_uniform_return_of_pos`), chain holonomy and angle-sum perturbation stability
  (`chainHolonomySign_eq_of_norm_sub_lt`, `cumulativeAngleSum_mod_twoPi_eq_of_norm_sub_lt`), and
  pre-bifurcation parameter-family $w_1$ persistence (`firstCechSW_constant_on_connected_param`,
  `sectionOverlapCocycle`, `firstCechSW_constant_of_eigenspace_family`).
* `Papers.arxiv_2509_12943.InvariantCurves.DoublingStripManifold`: rank-1 doubling line bundle
  and 2D strip manifold $\mathcal{M}_\varepsilon$ (`doublingLineBundleCore`, `DoublingLineBundle`,
  `DoublingStrip`, `DoublingStripCore`, `DoublingStripBoundary`, `doublingStrip_cylindrical_split`,
  `doublingStrip_mobius_connected_boundary`), plus emergent period-$2p$ saddle/node cycles
  (`emergentCycle2Pt`, `resonantScenarioMap_emergent_two_cycle`).

## Source correspondence

- Specification file: `main.tex`.
- Section 1 & Section 2.1: `InvariantCurves.PoincareModels`.
- Section 2.2, Section 2.3, Section 3.1 &
  Section 3.4: `InvariantCurves.DoublingBundle`, `InvariantCurves.RotationAndPerturbation`.
- Section 3.2 & Section 4.6: `InvariantCurves.ResonantScenarios`,
  `InvariantCurves.DoublingStripManifold`.

## Formalization Notes

None.
-/
