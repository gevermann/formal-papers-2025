# Affine Hulls and Simplices: a Constructive Analysis (`arXiv:2509.20633`)

Lean 4 (`v4.36.0`) formalization of Douglas S. Bridges, *"Affine Hulls and Simplices: a Constructive Analysis"* (`arXiv:2509.20633v1`).

## Formalization Notes

Reference source: Douglas S. Bridges, *"Affine Hulls and Simplices: a Constructive Analysis"*, `arXiv:2509.20633v1` (`ArXiV_affine_hulls_and_simplices_250925.tex`, submitted `2025-09-25`, updated `2025-09-26`).

### Proof-Step Discrepancy in Corollary 16

- **Source location**: Section 2, Proof of Corollary 16 (`ArXiV_affine_hulls_and_simplices_250925.tex`, lines 877–882).
- **Note**: Let $\Sigma = \mathsf{co}\{a_1, \dots, a_{n+1}\}$ be an $n$-simplex ($n \ge 1$) in a real normed linear space $X$, let $F$ be the face opposite $a_{n+1}$, and let $x = \sum_{k=1}^{n+1} \lambda_k a_k \in \Sigma$ ($\lambda \in \Delta_n$). To deduce $\lambda_{n+1} > 0$ from $\rho(x, F) > 0$, the proof asserts:
  $$0 < \left\| x - \sum_{k=1}^n \lambda_k a_k \right\| = \lambda_{n+1} \|a_{n+1}\|.$$
  However, $\sum_{k=1}^n \lambda_k a_k$ need not lie in $F$ (its weights sum to $1 - \lambda_{n+1}$ rather than $1$). Whenever $a_{n+1} = 0$ — which is compatible with affine independence of $a_1, \dots, a_{n+1}$ — both $\|x - \sum_{k=1}^n \lambda_k a_k\|$ and $\lambda_{n+1} \|a_{n+1}\|$ vanish even when $\rho(x, F) > 0$.
- **Lean witness**: `Papers.arxiv_2509_20633.cor7_proof_step_counterexample` in [RelativeInteriorPerturbations.lean](Papers/arxiv_2509_20633/RelativeInteriorPerturbations.lean) exhibits an explicit $1$-simplex in $\mathbb{R}$ ($a = (1, 0)$, $\lambda = (1/2, 1/2)$, $x = 1/2$, $F = \{1\}$) satisfying every hypothesis of Corollary 16 together with $\rho(x, F) > 0$, while
  $$\left\| x - \sum_{k=1}^1 \lambda_k a_k \right\| = 0 \quad \text{and} \quad \lambda_2 \|a_2\| = 0.$$
- **Resolution and repair**: The statement of Corollary 16 itself holds unconditionally and is formalized as `pos_infDist_simplexOppositeFace_iff` in [AffineHullsSimplices.lean](Papers/arxiv_2509_20633/AffineHullsSimplices.lean). A direct constructive proof of the converse implication replaces $\sum_{k=1}^n \lambda_k a_k$ by the genuine face point
  $$y = \sum_{k=1}^n \lambda_k a_k + \lambda_{n+1} a_1 \in F,$$
  giving $0 < \rho(x, F) \le \|x - y\| = \lambda_{n+1} \|a_{n+1} - a_1\|$ and hence $\lambda_{n+1} > 0$ (`infDist_simplexOppositeFace_le_mul_norm_sub` and `pos_coord_of_pos_infDist_simplexOppositeFace` in [RelativeInteriorPerturbations.lean](Papers/arxiv_2509_20633/RelativeInteriorPerturbations.lean)).

## Source & Attribution

- **Title**: *Affine Hulls and Simplices: a Constructive Analysis*
- **Author(s)**: Douglas S. Bridges
- **Copyright**: Copyright © 2025 Douglas S. Bridges (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2509.20633v1 (`arXiv:2509.20633v1`); arXiv math.LO (2025), submitted `2025-09-25`, updated `2025-09-26` (`ArXiV_affine_hulls_and_simplices_250925.tex`).
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` form an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Coverage**: All 30 numbered definitions, lemmas, propositions, corollaries, and theorems in Sections 1–4 of the compiled TeX source (`ArXiV_affine_hulls_and_simplices_250925.tex`), plus concrete intended-domain non-vacuity witnesses on the regular $2$-simplex $\Sigma_2 \subset \mathbb{R}^2$ and the standard $2$-simplex $\Delta_2 \subset \mathbb{R}^3$.
- **Constructive vs. classical presentation**: The paper is written in Bishop's constructive mathematics (**BISH**). The formalization keeps Bridges's constructive definitions (`IsLinearIndependentFamily`, quantitative $\delta$-estimates, explicit coordinate formulas) while working under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) and connecting every object directly to canonical Mathlib structures (`LinearIndependent ℝ`, `AffineIndependent ℝ`, `affineSpan ℝ`, `convexHull ℝ`, `intrinsicInterior ℝ`, `EuclideanSpace ℝ (Fin n)`).
- **Explicit scope notes and slight generalizations**:
  - `affHull_convHull` (Proposition 2), `isComplete_stdSimplex` (Lemma 9), `isCompact_stdSimplex` (Proposition 11), `sum_abs_div_sub_div_le` (Lemma 18, for all $\theta > 0$), and `exists_delta_mem_interior_perturb` (Corollary 30, replacing Banach completeness with `[FiniteDimensional ℝ X]`) hold at slightly broader generality than stated in the paper.
  - Standard positive-dimension hypotheses (`0 < n`) are made explicit wherever $(n-1)$-faces or $1/n$ appear (such as the regular $n$-simplex $\Sigma_n$, `stdSimplex_subset_closure_stdSimplexSlice`, `pos_infDist_simplexOppositeFace_iff`, and `relInterior_simplex_tfae`).
  - One converse proof-step inequality in Corollary 16 requires a small correction in the proof ($a_{n+1} = 0$ gives a counterexample to the intermediate inequality, though Corollary 16 itself holds); see `## Formalization Notes`.

## Module Overview

All declarations live in `namespace Papers.arxiv_2509_20633` and are re-exported by [Papers/arxiv_2509_20633.lean](Papers/arxiv_2509_20633/):

| Module | Sections Covered | Core Contents |
|:--- |:--- |:--- |
| [AffineHulls.lean](Papers/arxiv_2509_20633/AffineHulls.lean) | Section 1, Section 2 (lines 119–499) | Standard basis, $\ell^1$/$\ell^2$ norms on $\mathbb{R}^n$, constructive linear independence, affine/convex combinations and hulls, affine independence, Propositions 1–2, Lemma 3, Proposition 4, Corollaries 5–6, Lemma 7, Corollary 8 |
| [AffineHullsSimplices.lean](Papers/arxiv_2509_20633/AffineHullsSimplices.lean) | Section 2 (lines 507–1045) | Simplices, faces, barycentres, $\Delta_n$, regular $n$-simplex $\Sigma_n$ (equations (2)–(3)), Lemmas 9–10, Propositions 11–12, Corollaries 13–16, Lemmas 17–18, Proposition 19 |
| [RelativeInteriorPerturbations.lean](Papers/arxiv_2509_20633/RelativeInteriorPerturbations.lean) | Section 2 complements, Section 3, Section 4 | Proposition 19 projection identity, Corollary 16 formalization note witness & constructive repair, `relInterior`, Corollary 20, Propositions 21–22, Corollaries 23–25, Lemma 26, Corollary 27, matrix norms, Lemma 28, Theorem 29, Corollary 30, non-vacuity witnesses |

## Section-to-Declaration Mapping

### Section 1: Introduction

- **Constructive linear independence** (lines 119–127): `IsLinearIndependentFamily`, `IsLinearIndependentFamily.eq_zero_of_sum_smul_eq_zero`, `isLinearIndependentFamily_iff_linearIndependent`.
- **Standard basis and $\ell^1$/$\ell^2$ norms on $\mathbb{R}^n$** (lines 137–148): `stdBasis`, `repr_stdBasis`, `linearIndependent_stdBasis`, `l1Norm`, `l2Norm`, `l2Norm_le_l1Norm`, `l1Norm_le_sqrt_mul_l2Norm`, `norm_le_l1Norm`, `l1Norm_le_card_mul_norm`, `norm_le_l2Norm`, `l2Norm_le_sqrt_mul_norm`.

### Section 2: Affine Hulls and Simplices

- **Affine and convex combinations and hulls** (lines 157–166): `IsAffineCombination`, `IsConvexCombination`, `affHull`, `convHull`, `affHull_eq_affineSpan`, `convHull_eq_convexHull`.
- **Proposition 1** — affine combinations of affine combinations & idempotence of `affHull`: `isAffineCombination_pair_of_isAffineCombination`, `isAffineCombination_of_isAffineCombination`, `affHull_affHull`.
- **Proposition 2** — `affHull (convHull S) = affHull S`: `affHull_convHull`.
- **Affine independence** (lines 230–234): `IsAffinelyIndependent`, `isAffinelyIndependent_iff_affineIndependent`, `isAffinelyIndependent_iff_linearIndependent_sub`.
- **Lemma 3** — difference of affine combinations: `sum_sub_sum_eq_sum_sub_last`.
- **Proposition 4** — injectivity of affine combinations on affinely independent points: `sum_smul_ne_of_ne_of_sum_eq_one`.
- **Corollary 5** — uniqueness of barycentric coordinates on $\mathsf{aff}\{a_1,\dots,a_{n+1}\}$: `existsUnique_barycentricCoords_of_mem_affHull`.
- **Corollary 6** — $\lambda_k \neq 1 \implies x \neq a_k$: `sum_smul_ne_vertex_of_coord_ne_one`.
- **Lemma 7** (with equation (1)) — uniform $\delta$-equivalence between $\|x-y\|$ and $\sum |\xi_k - \eta_k|$: `exists_delta_l1Norm_and_norm_sub`.
- **Corollary 8** — $\lambda \in \Delta_n$ and $v \neq a_k \implies \lambda_k < 1$: `coord_lt_one_of_mem_stdSimplex_ne_vertex`.
- **Simplices, faces, barycentres, and $\Delta_n$** (lines 507–554): `simplex`, `simplex_comp_equiv`, `simplexFace`, `simplexOppositeFace`, `simplexBarycenter`, `stdSimplex`, `stdSimplexFaceSlice`, `stdSimplexFaceSliceEquiv`.
- **Regular $n$-simplex $\Sigma_n$ (equations (2)–(3))** (lines 555–590): `regularSimplexApex`, `regularSimplexVertices`, `regularSimplex`, `regularSimplexBarycenter`, `isAffinelyIndependent_regularSimplexVertices`, `l2Norm_regularSimplexVertices_sub`, `exists_affineIsometryEquiv_regularSimplex_perm`, `simplexFace_congruent_regularSimplex`, `simplexOppositeFace_regularSimplex_last`, `regularSimplexBarycenter_eq`, `regularSimplexBarycenter_mem_openSegment`.
- **Lemma 9** — completeness of $\Delta_n$: `isComplete_stdSimplex`.
- **Lemma 10** — density of $A_n$ in $\Delta_n$: `stdSimplexSlice`, `stdSimplexSlice_eq_stdSimplex`, `stdSimplex_subset_closure_stdSimplexSlice`.
- **Proposition 11** — compactness of $\Delta_n$: `isCompact_stdSimplex`.
- **Proposition 12** — uniform bicontinuity between $\mathsf{aff}(\Delta_n)$ and $\mathsf{aff}\{a_1,\dots,a_{n+1}\}$: `IsUniformlyBicontinuous`, `IsUniformlyBicontinuousOn`, `barycentricCoordMap`, `barycentricAffineMap`, `barycentricAffHullEquiv`, `isUniformlyBicontinuousOn_barycentricCoordMap_affHull`.
- **Corollary 13** — equivalence of $\Delta_n$ and any $n$-simplex: `AreSimplicesEquivalent`, `barycentricSimplexEquiv`, `isUniformlyBicontinuousOn_barycentricCoordMap_simplex`, `areSimplicesEquivalent_stdSimplex`.
- **Corollary 14** — equivalence of any two $n$-simplices: `simplexTransitionEquiv`, `simplexTransitionEquiv_apply`, `areSimplicesEquivalent_of_isAffinelyIndependent`.
- **Corollary 15** — compactness of any $n$-simplex: `isCompact_simplex`.
- **Corollary 16** — positive distance to opposite facet iff positive barycentric coordinate: `pos_infDist_simplexOppositeFace_iff` (plus proof-step counterexample `cor7_proof_step_counterexample` and constructive repair `infDist_simplexOppositeFace_le_mul_norm_sub`, `pos_coord_of_pos_infDist_simplexOppositeFace`).
- **Lemma 17** — cross-difference $\ell^1$ estimate: `sum_abs_cross_sub_le`.
- **Lemma 18** — projected barycentric ratio estimate: `sum_abs_div_sub_div_le`.
- **Open standard simplex** (lines 959–963): `openStdSimplex`.
- **Proposition 19** (with equation (4)) — unique ray intersection with opposite facet and stability under perturbation: `existsUnique_line_inter_oppositeFace`, `line_inter_oppositeFace_iff_eq_barycentricProj`, `exists_delta_ray_mem_ball_inter_affHull`.

### Section 3: Relative Interior Points

- **Relative interior definition** (lines 1049–1057): `relInterior`, `relInterior_eq_intrinsicInterior`.
- **Corollary 20** — relative interior lifting from opposite facet: `mem_relInterior_of_oppositeFace_mem_relInterior`.
- **Proposition 21** — equality of relative interior and topological interior when $\dim X = n$: `affHull_range_eq_univ_of_finrank_eq`, `relInterior_simplex_eq_interior`.
- **Proposition 22** — three-way equivalence of relative interior, positive distance to all facets, and $\Delta_n^+$: `pos_infDist_iff_exists_pos_le_norm_sub`, `mem_relInterior_simplex_iff_mem_openStdSimplex`, `mem_relInterior_simplex_iff_forall_pos`, `relInterior_simplex_tfae`.
- **Corollary 23** — barycentre lies in relative interior: `simplexBarycenter_mem_relInterior`.
- **Corollary 24** — $n$-simplices in $\mathbb{R}^n$ have inhabited interior: `simplexBarycenter_mem_interior_fin`, `nonempty_interior_simplex_fin`.
- **Corollary 25** — equivalence of relative interior membership on opposite facet and on $\Sigma$: `mem_relInterior_oppositeFace_iff_mem_relInterior`.

### Section 4: Vertex Perturbations

- **Lemma 26** — stability of linear independence under small perturbations: `exists_delta_isLinearIndependentFamily_of_norm_sub_lt`, `exists_delta_linearIndependent_of_norm_sub_lt`.
- **Corollary 27** — stability of affine independence under small perturbations: `exists_delta_isAffinelyIndependent_of_norm_sub_lt`.
- **Matrix norms** (lines 1328–1342): `matrixMaxEntryNorm`, `matrixL1OpNorm`, `l1Norm_mulVec_le_matrixL1OpNorm`, `matrixL1OpNorm_le_card_mul_matrixMaxEntryNorm`, `exists_pos_matrixL1OpNorm_le_mul_matrixMaxEntryNorm`.
- **Lemma 28** — determinant $> 1/2$ and continuity of inversion near $I$: `exists_delta_det_gt_half_and_inv_sub_one_lt`.
- **Theorem 29** (with equations (5)–(7)) — stability of relative interior membership under vertex perturbations in $\mathsf{aff}(\Sigma)$: `exists_delta_mem_relInterior_perturb_in_affHull`.
- **Corollary 30** — stability of topological interior membership under unrestricted vertex perturbations in $\dim X = n$: `exists_delta_mem_interior_perturb`.
- **Concrete intended-domain witnesses**: `regularSimplexBarycenter_two_mem_interior`, `regularSimplex_barycenter_mem_interior_perturb`, `simplexBarycenter_stdBasis_mem_relInterior`, `interior_stdSimplex_eq_empty`, `stdSimplex_two_interior_empty`, `stdSimplex_barycenter_mem_relInterior_perturb`.
