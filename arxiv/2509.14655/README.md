# New Norm Estimate for Composition Operators (`arXiv:2509.14655v1`)

Lean 4 formalization of:

- **Title**: *New norm estimate for composition operators*
- **Authors**: Preeti Kumari, P. Muthukumar, and Jaydeb Sarkar
- **Source**: [`arXiv:2509.14655v1`](https://arxiv.org/abs/2509.14655)

All declarations live in `namespace Papers.arxiv_2509_14655` and are proved under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Original Work Title**: *New norm estimate for composition operators*
- **Original Authors / Creators**: Preeti Kumari, P. Muthukumar, and Jaydeb Sarkar
- **Copyright Notice**: Copyright © 2025 Preeti Kumari, P. Muthukumar, and Jaydeb Sarkar.
- **Source Identifier & URI**: `arXiv:2509.14655v1` — <https://arxiv.org/abs/2509.14655>
- **License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`) —
  <https://creativecommons.org/licenses/by/4.0/> (full legal code:
  <https://creativecommons.org/licenses/by/4.0/legalcode>)
- **Disclaimer of Warranties**: The original work and this adapted formalization are provided
  "as-is" and "as-available", without representations or warranties of any kind, as set forth in
  Section 5 of the `CC BY 4.0` legal code (<https://creativecommons.org/licenses/by/4.0/legalcode>).
- **Adaptation & Modification Notice**: The Lean 4 source files in `Papers/arxiv_2509_14655/` and
  `Papers/arxiv_2509_14655.lean` and this documentation are an AI-generated adaptation and
  translation of the mathematical definitions, statements, examples, and proofs of
  `arXiv:2509.14655v1` into the Lean 4 theorem prover.
- **Non-Endorsement Notice**: Nothing in this formalization constitutes or implies permission to
  assert or imply that the original authors or licensors are connected with, sponsor, or endorse
  this adaptation or its use.

## Mathematical Overview

For an analytic self-map $\varphi : \mathbb{D} \to \mathbb{D}$ of the open unit disc
$\mathbb{D} = \{z \in \mathbb{C} : |z| < 1\}$, Littlewood's subordination theorem and the Ryff
(1966) / Nordgren (1968) inequality bound the operator norm of the composition operator
$C_\varphi f = f \circ \varphi$ on the Hardy space $H^2(\mathbb{D})$ by
$$\|C_\varphi\| \le \sqrt{\frac{1 + |\varphi(0)|}{1 - |\varphi(0)|}}.$$
Kumari, Muthukumar, and Sarkar (`arXiv:2509.14655v1`) derive a sharper upper bound via
reproducing kernel positivity and the de Branges–Rovnyak kernel
$$k_\varphi(z, w) = \frac{1 - \varphi(z)\overline{\varphi(w)}}{1 - z\overline{w}} \ge 0$$
together with the kernel identities (Eqs. (2.4)–(2.5))
$$k_\varphi(0, 0)\,k_\varphi(z, w) - k_\varphi(z, 0)\,k_\varphi(0, w) \ge 0,$$
$$\left(\frac{1}{1 - \overline{w}z} - \frac{k_\varphi(z, 0)}{k_\varphi(0, 0)}
  \frac{k_\varphi(0, w)}{1 - \overline{w}z}\right)
  \frac{1}{1 - \overline{\varphi(w)}\varphi(z)} \ge 0,$$
proving (Theorem 1.1 / Theorem 2.1) that
$$\|C_\varphi\| \le
  \left\|\frac{\sqrt{1 - |\varphi(0)|^2}}{1 - \overline{\varphi(0)}\varphi}\right\|_\infty
  \le \sqrt{\frac{1 + |\varphi(0)|}{1 - |\varphi(0)|}}.$$
They further characterize strictness and equality of the two upper bounds in terms of the boundary
condition $\frac{\varphi(0)}{|\varphi(0)|} \in \partial(\overline{\varphi(\mathbb{D})})$ (Theorems
1.2 / 3.3, Theorem 3.1, and Proposition 3.2), extend the kernel-factorization method to general
reproducing kernel Hilbert spaces (Theorem 4.1) and to composition operators
$C_\varphi : H^2(\mathbb{D}) \to H^2(\mathbb{B}^n)$ over the open unit ball
$\mathbb{B}^n \subset \mathbb{C}^n$ (Corollary 4.2), and analyze explicit examples and lower/upper
bounds (Examples 5.1–5.5, Remark 5.6, and Proposition 6.1).

## Module Structure

- `Papers/arxiv_2509_14655.lean`: top-level umbrella module exporting all five submodules.
- `Papers/arxiv_2509_14655/Defs.lean`: core carriers, norm-estimate functionals, kernels, and
  concrete symbols/domains:
  - `discSupNorm`, `IsDiscSelfMap`, `discCompositionOp` (wrapping `TauCeti.HardySpace.compositionOp`
    on `TauCeti.HardySpace`)
  - `newNormEstimateFun`, `newNormEstimate`, `classicalNormEstimate`, and the fundamental
    inequalities `IsDiscSelfMap.sqrt_one_sub_sq_div_eq_classicalNormEstimate`,
    `IsDiscSelfMap.one_sub_norm_zero_le_norm_one_sub_conj_mul` (Eq. (2.6)),
    `IsDiscSelfMap.newNormEstimate_le_classicalNormEstimate`,
    `IsDiscSelfMap.inv_sqrt_one_sub_sq_le_newNormEstimate`,
    `classicalNormEstimate_eq_one_of_map_zero`, `newNormEstimate_eq_one_of_map_zero`,
    `newNormEstimate_eq_classicalNormEstimate_of_map_zero`, `isDiscSelfMap_const`,
    `newNormEstimate_const_eq`, and `inv_sqrt_one_sub_norm_zero_sq_le_norm_discCompositionOp`
  - `szegoKernel` and `deBrangesRovnyakKernel` on `Metric.ball (0 : ℂ) 1`
  - `monomialPlusConst`, `lunarDomain`, `inscribedSquareDomain`, `deddensThirdMap`,
    `deddensHalfMap`, `schwartzRatio`, and `schwartzNormEstimate`
- `Papers/arxiv_2509_14655/RKHSComposition.lean`: general reproducing kernel Hilbert space (`RKHS`)
  kernel-positivity theory (Sections 2 and 4):
  - `IsPosSemidefKernel` and its closure operations (Schur product `.mul`, powers `.pow`,
    pullback `.pullback`, diagonal rescaling `.conj_rescaling`, rank-one `.rankOne`, Euclidean
    inner product `.inner`, RKHS kernel `.rkhs_kernel`, and $2 \times 2$ determinant inequality
    `.diag_mul_sub_apply_mul_conj`)
  - Vector membership characterization (Eq. (2.1)):
    `exists_rkhs_eq_and_norm_le_iff_isPosSemidefKernel`
  - Multiplier characterization and norm (Eqs. (2.2)–(2.3)):
    `isMultiplier_and_norm_le_iff_isPosSemidefKernel`, `norm_multiplierOp_eq_sInf`
  - Composition operator characterization and norm (Eq. (4.1)):
    `IsRKHSCompositionBounded`, `rkhsCompositionOp`,
    `isRKHSCompositionBounded_and_norm_le_iff_isPosSemidefKernel`, `norm_rkhsCompositionOp_eq_sInf`
  - Quotient kernel `rkhsQuotientKernel`, algebraic identities Eq. (4.2) and Eq. (4.3)
    (`isPosSemidefKernel_quotientKernel_eq_E2`, `isPosSemidefKernel_quotientKernel_eq_E3`), and
    Theorem 4.1 (`rkhsCompositionOp_bounded_and_norm_le_of_quotientKernel`)
  - Hardy space multiplier isometry (`isMultiplier_hardySpace_of_isBoundedHolomorphicOn`,
    `multiplierOp_hardySpace_eq_analyticToeplitz`, `norm_multiplierOp_hardySpace_eq_discSupNorm`),
    de Branges–Rovnyak identities Eq. (2.4) and Eq. (2.5)
    (`isPosSemidefKernel_deBrangesRovnyak_eq_R1`, `isPosSemidefKernel_deBrangesRovnyak_eq_R2`),
    Theorem 1.1 / Theorem 2.1 (`norm_discCompositionOp_le_newNormEstimate`,
    `norm_discCompositionOp_le_newNormEstimate_le_classicalNormEstimate`), and Remark 5.6
    lower/equality bounds (`norm_discCompositionOp_const_eq`,
    `norm_discCompositionOp_eq_one_of_map_zero`,
    `inv_sqrt_le_norm_discCompositionOp_le_classicalNormEstimate`)
- `Papers/arxiv_2509_14655/SharperEstimates.lean`: Section 3 analysis of strictness and equality of
  the new and classical norm bounds:
  - Theorem 3.1: `newNormEstimate_le_sqrt_div_one_sub_mul_discSupNorm`,
    `newNormEstimate_lt_classicalNormEstimate_of_discSupNorm_lt_one`
  - Eq. (3.1) and Proposition 3.2:
    `discSupNorm_monomialPlusConst`, `isDiscSelfMap_monomialPlusConst_iff`,
    `newNormEstimate_monomialPlusConst`,
    `newNormEstimate_monomialPlusConst_eq_classicalNormEstimate_iff`,
    `image_monomialPlusConst_ball`, `frontier_image_monomialPlusConst_ball`,
    `norm_add_norm_eq_one_iff_div_norm_mem_frontier_image_monomialPlusConst`
  - Theorem 1.2 / Theorem 3.3: `unit_mem_frontier_image_iff_mem_closure`,
    `unit_mem_frontier_closure_image_iff_mem_frontier`,
    `newNormEstimate_eq_classicalNormEstimate_iff_mem_closure`,
    `newNormEstimate_eq_classicalNormEstimate_iff_frontier`,
    `newNormEstimate_eq_classicalNormEstimate_iff_frontier_closure`
- `Papers/arxiv_2509_14655/BallHardy.lean`: Section 4 multivariable Hardy space $H^2(\mathbb{B}^n)$
  and Corollary 4.2:
  - `ballHardyWeight`, `ballSzegoKernel`, `hasSum_monomial_div_ballHardyWeight`,
    `hasSum_norm_monomial_sq_div_ballHardyWeight`,
    `tsum_monomial_div_ballHardyWeight_eq_ballSzegoKernel`
  - `BallHardySpace n` (`lp (fun _ : Fin n → ℕ ↦ ℂ) 2`), `instRKHSBallHardySpace`,
    `ballHardySpace_kernel_apply_one`
  - Weighted Bergman-to-Hardy limit (`monomialWeight_div_zero_le_ballHardyWeight`,
    `tendsto_monomialWeight_div_zero_ballHardyWeight`) and bounded holomorphic multiplier theorem
    `isMultiplier_ballHardySpace_of_bounded_holomorphic`
  - `IsBallToDiscMap`, `ballNewNormEstimateFun`, `ballNewNormEstimate`,
    `isPosSemidefKernel_ballQuotientKernel`, and Corollary 4.2
    (`ballHardy_compositionOp_bounded_and_norm_le_mul_multiplierOp`,
    `ballHardy_compositionOp_bounded_and_norm_le`)
- `Papers/arxiv_2509_14655/ExamplesAndSchwartz.lean`: Sections 5 and 6 (Examples 5.1–5.5, Remark
  5.6, and Proposition 6.1):
  - Example 5.1: `one_notMem_closure_lunarDomain`,
    `one_notMem_frontier_closure_lunarDomain`,
    `newNormEstimate_lt_classicalNormEstimate_of_mapsTo_lunarDomain`,
    `discSupNorm_eq_one_of_closure_image_eq_closure_lunarDomain`, `lunarWitnessMap`,
    `newNormEstimate_lunarWitnessMap_lt_classicalNormEstimate`
  - Example 5.2: `inscribedSquareDomain_subset_ball`,
    `closure_inscribedSquareDomain`, `one_notMem_closure_inscribedSquareDomain`,
    `newNormEstimate_lt_classicalNormEstimate_of_mapsTo_inscribedSquareDomain`,
    `discSupNorm_eq_one_of_closure_image_eq_closure_inscribedSquareDomain`,
    `mapsTo_lunarWitnessMap_inscribedSquareDomain`
  - Example 5.3: `isDiscSelfMap_deddensThirdMap`, `discSupNorm_deddensThirdMap`,
    `seven_ninths_le_norm_one_sub_conj_mul_deddensThirdMap`,
    `newNormEstimate_deddensThirdMap`, `classicalNormEstimate_deddensThirdMap`,
    `norm_discCompositionOp_deddensThirdMap_le`, `six_mul_sqrt_two_div_seven_lt_sqrt_two`,
    `newNormEstimate_deddensThirdMap_lt_classicalNormEstimate`
  - Example 5.4 (`bddCO.tex:797-810`): `inscribedSquareVertex`,
    `inscribedSquareVertex_mem_frontier_closure`,
    `div_norm_eq_inscribedSquareVertex_of_eq_one_add_I_div_four`,
    `newNormEstimate_eq_classicalNormEstimate_of_mapsTo_inscribedSquareDomain_diag`
  - Example 5.5 (`bddCO.tex:815-829`): `isDiscSelfMap_deddensHalfMap`,
    `discSupNorm_deddensHalfMap`, `one_mem_frontier_image_deddensHalfMap`,
    `newNormEstimate_deddensHalfMap_eq_classicalNormEstimate`,
    `classicalNormEstimate_deddensHalfMap`, `newNormEstimate_deddensHalfMap`
  - Remark 5.6:
    `sqrt_six_div_three_add_sqrt_five_lt_six_mul_sqrt_two_div_seven`,
    `sqrt_six_div_three_add_sqrt_five_lt_newNormEstimate_deddensThirdMap`
  - Section 6, Proposition 6.1:
    `classicalRatio_lt_schwartzRatio_of_discSupNorm_lt_one`,
    `classicalNormEstimate_le_schwartzNormEstimate`,
    `classicalNormEstimate_lt_schwartzNormEstimate_of_discSupNorm_lt_one`,
    `classicalNormEstimate_eq_schwartzNormEstimate_iff_or`,
    `classicalNormEstimate_eq_schwartzNormEstimate_iff`,
    `norm_discCompositionOp_lt_classical_lt_schwartz`

## Formalization Notes

- **Proposition 6.1 (Non-constancy hypothesis):** In `arXiv:2509.14655v1`, Proposition 6.1 is
  stated under the hypotheses $\|\varphi\|_\infty < 1$ and $\varphi(0) \neq 0$, omitting a
  non-constancy assumption. For a nonzero constant self-map $\varphi(z) \equiv c$ with
  $0 < |c| < 1$, one has $\|\varphi\|_\infty = |\varphi(0)|$, so the denominator
  $\|\varphi\|_\infty - |\varphi(0)|$ in H. Schwartz's ratio vanishes. The Lean formalization
  (`classicalRatio_lt_schwartzRatio_of_discSupNorm_lt_one` and
  `classicalNormEstimate_lt_schwartzNormEstimate_of_discSupNorm_lt_one`) makes the required
  non-constancy hypothesis explicit as `hnonconst : ‖φ 0‖ < discSupNorm φ`, which is shown to be
  equivalent to $\varphi$ being non-constant on $\mathbb{D}$ in `norm_zero_lt_discSupNorm_iff_exists_ne`.
- **Positive-integer convention in Proposition 3.2:** Following the paper's convention
  $\mathbb{N} = \{1, 2, \dots\}$, the Lean formalization of Proposition 3.2
  (`isDiscSelfMap_monomialPlusConst_iff`, `newNormEstimate_monomialPlusConst`, and
  `newNormEstimate_monomialPlusConst_eq_classicalNormEstimate_iff`) includes `0 < n` for `n : ℕ`
  and drops the redundant `a ≠ 0` hypothesis where not needed.
- **Non-vanishing denominators in Theorem 4.1:** The formalization of Theorem 4.1
  (`rkhsCompositionOp_bounded_and_norm_le_of_quotientKernel`) makes explicit the non-vanishing
  denominator hypotheses `hk₁_ne` and `hkα_ne` that are implicit in the paper's quotient expressions.

## Source-to-Lean Correspondence Table

| Paper Item (`bddCO.tex`) | Description | Lean 4 Declaration (`Papers.arxiv_2509_14655.*`) |
| :--- | :--- | :--- |
| Theorem 1.1 / Theorem 2.1 | $\|C_\varphi\| \le \text{newNormEstimate}(\varphi) \le \text{classicalNormEstimate}(\varphi)$ on $H^2(\mathbb{D})$ | `norm_discCompositionOp_le_newNormEstimate`, `IsDiscSelfMap.newNormEstimate_le_classicalNormEstimate`, `norm_discCompositionOp_le_newNormEstimate_le_classicalNormEstimate` |
| Theorem 1.2 | Equality holds iff $\varphi(0)/|\varphi(0)| \in \partial(\overline{\varphi(\mathbb{D})})$ (for $\varphi(0) \ne 0$) | `newNormEstimate_eq_classicalNormEstimate_iff_frontier_closure` |
| Eq. (2.1) | $f \in \mathcal{H}_k$ with $\|f\| \le c$ iff $c^2 k(z,w) - f(z)\overline{f(w)} \ge 0$ | `exists_rkhs_eq_and_norm_le_iff_isPosSemidefKernel` |
| Eqs. (2.2)–(2.3) | Multiplier positivity characterization and operator norm | `isMultiplier_and_norm_le_iff_isPosSemidefKernel`, `norm_multiplierOp_eq_sInf` |
| Eqs. (2.4)–(2.6) | de Branges–Rovnyak kernel factorization and denominator lower bound on $H^2(\mathbb{D})$ | `isPosSemidefKernel_deBrangesRovnyak_eq_R1`, `isPosSemidefKernel_deBrangesRovnyak_eq_R2`, `IsDiscSelfMap.one_sub_norm_zero_le_norm_one_sub_conj_mul` |
| Theorem 3.1 | Strict inequality when $\|\varphi\|_\infty < 1$ and $\varphi(0) \ne 0$ | `newNormEstimate_le_sqrt_div_one_sub_mul_discSupNorm`, `newNormEstimate_lt_classicalNormEstimate_of_discSupNorm_lt_one` |
| Eq. (3.1) & Proposition 3.2 | Norm and equality criterion for $\varphi(z) = a z^n + b$ | `discSupNorm_monomialPlusConst`, `isDiscSelfMap_monomialPlusConst_iff`, `newNormEstimate_monomialPlusConst`, `newNormEstimate_monomialPlusConst_eq_classicalNormEstimate_iff`, `norm_add_norm_eq_one_iff_div_norm_mem_frontier_image_monomialPlusConst` |
| Theorem 3.3 | Equality holds iff $\varphi(0)/|\varphi(0)| \in \partial(\varphi(\mathbb{D}))$ (for $\varphi(0) \ne 0$) | `newNormEstimate_eq_classicalNormEstimate_iff_mem_closure`, `newNormEstimate_eq_classicalNormEstimate_iff_frontier` |
| Eq. (4.1) | Composition operator positivity characterization and norm on an RKHS | `isRKHSCompositionBounded_and_norm_le_iff_isPosSemidefKernel`, `norm_rkhsCompositionOp_eq_sInf` |
| Eqs. (4.2)–(4.3) & Theorem 4.1 | General RKHS quotient-kernel positivity identities and composition operator norm bound | `isPosSemidefKernel_quotientKernel_eq_E2`, `isPosSemidefKernel_quotientKernel_eq_E3`, `rkhsCompositionOp_bounded_and_norm_le_of_quotientKernel` |
| Corollary 4.2 (`bddCO.tex:660-681`) | Composition operator norm estimate $C_\varphi : H^2(\mathbb{D}) \to H^2(\mathbb{B}^n)$ | `isPosSemidefKernel_ballQuotientKernel`, `ballHardy_compositionOp_bounded_and_norm_le_mul_multiplierOp`, `ballHardy_compositionOp_bounded_and_norm_le` |
| Example 5.1 | Lunar domain $D = \mathbb{D} \setminus \{z : |z - 1/2| \le 1/2\}$ with $\|\varphi\|_\infty = 1$ and strict inequality | `newNormEstimate_lt_classicalNormEstimate_of_mapsTo_lunarDomain`, `discSupNorm_eq_one_of_closure_image_eq_closure_lunarDomain`, `newNormEstimate_lunarWitnessMap_lt_classicalNormEstimate` |
| Example 5.2 | Inscribed square domain with $\varphi(0) > 0$ and strict inequality | `inscribedSquareDomain_subset_ball`, `closure_inscribedSquareDomain`, `newNormEstimate_lt_classicalNormEstimate_of_mapsTo_inscribedSquareDomain`, `discSupNorm_eq_one_of_closure_image_eq_closure_inscribedSquareDomain` |
| Example 5.3 | Affine symbol $\varphi(z) = -\frac{2}{3}z + \frac{1}{3}$: $\|C_\varphi\| \le \frac{6\sqrt{2}}{7} < \sqrt{2}$ | `discSupNorm_deddensThirdMap`, `seven_ninths_le_norm_one_sub_conj_mul_deddensThirdMap`, `newNormEstimate_deddensThirdMap`, `classicalNormEstimate_deddensThirdMap`, `norm_discCompositionOp_deddensThirdMap_le`, `newNormEstimate_deddensThirdMap_lt_classicalNormEstimate` |
| Example 5.4 (`bddCO.tex:797-810`) | Inscribed square domain with $\varphi(0) = \frac{1+i}{4}$ achieving equality | `inscribedSquareVertex_mem_frontier_closure`, `div_norm_eq_inscribedSquareVertex_of_eq_one_add_I_div_four`, `newNormEstimate_eq_classicalNormEstimate_of_mapsTo_inscribedSquareDomain_diag` |
| Example 5.5 (`bddCO.tex:815-829`) | Affine symbol $\varphi(z) = \frac{1+z}{2}$ achieving equality at $\sqrt{3}$ | `one_mem_frontier_image_deddensHalfMap`, `newNormEstimate_deddensHalfMap_eq_classicalNormEstimate`, `classicalNormEstimate_deddensHalfMap`, `newNormEstimate_deddensHalfMap` |
| Remark 5.6 | Lower bound $(1 - |\varphi(0)|^2)^{-1/2} \le \|C_\varphi\|$, exact norms for $\varphi(0) = 0$ and constant symbols, and strict gap for $\varphi(z) = -\frac{2}{3}z + \frac{1}{3}$ | `inv_sqrt_one_sub_norm_zero_sq_le_norm_discCompositionOp`, `norm_discCompositionOp_eq_one_of_map_zero`, `norm_discCompositionOp_const_eq`, `sqrt_six_div_three_add_sqrt_five_lt_newNormEstimate_deddensThirdMap` |
| Section 6, Proposition 6.1 | Classical estimate is sharper than H. Schwartz's thesis estimate ($\text{classicalNormEstimate} \le \text{schwartzNormEstimate}$, strict when $\|\varphi\|_\infty < 1$, $\varphi(0) \ne 0$, and $‖\varphi(0)‖ < \|\varphi\|_\infty$) | `classicalNormEstimate_le_schwartzNormEstimate`, `classicalNormEstimate_lt_schwartzNormEstimate_of_discSupNorm_lt_one`, `classicalNormEstimate_eq_schwartzNormEstimate_iff`, `norm_discCompositionOp_lt_classical_lt_schwartz` |
