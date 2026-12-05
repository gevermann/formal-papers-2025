# Three-dimensional multiscale discrete Radon and John transforms (`arXiv:2501.13664`)

## Formalization Notes

The following discrepancies in the compiled LaTeX source (`main.tex`, `arXiv:2501.13664`) were identified during formalization and verified with compiling Lean counterexamples and amended definitions:

### 1. Algorithm 2 `InOrder` rows 5 and 9 duplicate two dodecants and omit two others

- **Source location**: Section 3.2, Algorithm 2 (`\label{alg:3DDRT_cube}`, `main.tex` lines 433–435).
- **Note**: In `global3DDRT`, the twelve 3-tuples in `InOrder` specify signed axis permutations `(permute, flip)` applied before calling `basicDRT3D`. Under `basicDRT3D`, slopes $(s_1, s_2) \in [0, 1]^2$ parameterize plane normals $(-s_1, -s_2, 1)$ in permuted coordinates. In the printed `InOrder` table:
  - Row `5` (`k = 5`, 0-indexed): `[-3, -1, 2]` maps $(-s_1, -s_2, 1)$ to $(s_2, 1, s_1)$, which generates the exact same projective plane-normal cone as row `7` (`k = 7`): `[1, 3, -2]`, which maps $(-s_1, -s_2, 1)$ to $(-s_1, -1, -s_2) = -(s_1, 1, s_2)$. Consequently, the $(-, +)$ sign quadrant on the $y$-normal face (for example, normal $(1, 2, -1)$) is omitted.
  - Row `9` (`k = 9`, 0-indexed): `[-2, -3, 1]` maps $(-s_1, -s_2, 1)$ to $(1, s_1, s_2)$, which generates the exact same projective plane-normal cone as row `11` (`k = 11`): `[3, 2, -1]`, which maps $(-s_1, -s_2, 1)$ to $(-1, -s_2, -s_1) = -(1, s_2, s_1)$. Consequently, the $(-, +)$ sign quadrant on the $x$-normal face (for example, normal $(2, 1, -1)$) is omitted.
- **Lean counterexamples & repair** (`Papers/arxiv_2501_13664/AxisTransform.lean`):
  - `alg2InOrder_cone_five_eq_seven` and `alg2InOrder_cone_nine_eq_eleven` prove the exact projective cone collisions.
  - `alg2InOrder_misses_y_neg_pos` and `alg2InOrder_misses_x_neg_pos` exhibit explicit nonzero normal vectors `![1, 2, -1]` and `![2, 1, -1]` outside the union of all 12 `alg2InOrder` cones.
  - `repairedDRTInOrder` replaces row `5` with `[-3, 1, -2]` and row `9` with `[2, -3, -1]`; `repairedDRTInOrder_det` and `repairedDRTInOrder_covers_nonzero` prove that all 12 rows have determinant $+1$ and cover every nonzero vector in $\mathbb{R}^3$.

### 2. Algorithm 2 overwrites the input volume `f` in place inside the 12-dodecant loop

- **Source location**: Section 3.2, Algorithm 2 (`\label{alg:3DDRT_cube}`, `main.tex` lines 444–451).
- **Note**: Inside the loop `for k = 0 to 11`, Algorithm 2 mutates `f` in place (`f <- permute(f, abs(inOrder)); f <- flip(f, dim)`) rather than forming a fresh permuted/flipped copy from the original input volume. On iteration `k`, `basicDRT3D` therefore receives the cumulative composition of the first `k + 1` signed permutations rather than `InOrder(k)` applied to the original volume.
- **Lean counterexample & repair** (`Papers/arxiv_2501_13664/DRT3D.lean`, `Papers/arxiv_2501_13664/Inversion3D.lean`):
  - `alg2GlobalDRT3DBuggy` models the cumulative in-place mutation (`alg2MutatedState`), while `alg2GlobalDRT3DReadOnly` and `repairedGlobalDRT3D` apply each dodecant transformation to a read-only input copy.
  - `alg2GlobalDRT3DBuggy_ne_readOnly` proves on a $2 \times 2 \times 2$ (`n = 1`) integer volume supported at `(1, 0, 0)` that `alg2GlobalDRT3DBuggy 1 f ≠ alg2GlobalDRT3DReadOnly 1 f`.

### 3. Section 4 reuses Algorithm 2's `InOrder` array directly for 3D DJT without cyclic axis rotation

- **Source location**: Section 4.1 (`main.tex` line 558).
- **Note**: Section 4.1 states that the remaining 11 line-direction dodecants for 3D DJT are obtained using the same `InOrder` array as Algorithm 2 (`main.tex` lines 433–435). However, `basicDRT3D` treats the third coordinate (`dim = 2`) as the preferred normal/ascent axis, whereas `basicDJT3D` treats the first coordinate (`dim = 0`) as the preferred driving axis (`(x, y, z) = (0, d_y, d_z) + u (1, slope_y, slope_z)`). Applying `alg2InOrder` (or even `repairedDRTInOrder`) directly to 3D DJT leaves the third coordinate as the preferred axis in rows `0..3` and omits line-direction dodecants such as `(2, -1, -1)`.
- **Lean counterexamples & repair** (`Papers/arxiv_2501_13664/AxisTransform.lean`, `Papers/arxiv_2501_13664/DJT3D.lean`):
  - `alg2InOrder_djt_misses_x_neg_neg` and `repairedDRTInOrder_djt_misses_x_neg_neg` prove that `![2, -1, -1]` lies in none of the 12 DJT cones of `alg2InOrder` or `repairedDRTInOrder`.
  - `repairedDJTInOrder` cyclically shifts each row `[p₀, p₁, p₂]` of `repairedDRTInOrder` to `[p₂, p₀, p₁]` (`SignedAxisPerm.rotateRight`); `repairedDJTInOrder_det` and `repairedDJTInOrder_covers_nonzero` prove determinant $+1$ and full coverage of all nonzero line directions in $\mathbb{R}^3$, used in `globalDJT3D`.

### 4. Minor typographical slip in the continuous $\mathfrak{J}_z$ display

- **Source location**: Section 4, unnumbered display (`main.tex` line 508).
- **Note**: The third continuous John transform formula prints $\mathfrak{J}_z f(s_x, s_y, d_x, d_y) = \iint f(s_x \cdot u_z + d_z, s_y \cdot u_z + d_y, u_z)\,\mathrm{d}u_z$, writing $d_z$ in place of $d_x$ in the first argument (and a double integral sign for the 1D line integral). `Papers.arxiv_2501_13664.john3DZ` uses the intended intercept `d_x`.

## Source & Attribution

- **Title**: *Three-dimensional multiscale discrete Radon and John transforms*
- **Author(s)**: José G. Marichal-Hernández, Óscar Gómez-Cárdenes, Fernando Rosa, Do Hyung Kim, José M. Rodríguez-Ramos
- **Copyright**: Copyright © 2022 Society of Photo-Optical Instrumentation Engineers (SPIE) and Copyright © 2025 José G. Marichal-Hernández, Óscar Gómez-Cárdenes, Fernando Rosa, Do Hyung Kim, José M. Rodríguez-Ramos (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2501.13664 (`arXiv:2501.13664`); DOI: https://doi.org/10.1117/1.OE.59.9.093104; *Optical Engineering*, Vol. 59, Issue 9, 093104 (September 2020)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This directory contains a Lean 4 formalization of the mathematical foundations, multiscale stage recurrences, bit-packed algorithms, 12-dodecant hemisphere decompositions, adjoint backprojections, exact algebraic injectivity theorems, and multigrid operators for the 3D multiscale discrete Radon transform (DRT) of planes and 3D multiscale discrete John transform (DJT) of lines introduced in `arXiv:2501.13664`.

All theorems are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero custom axioms, and all declarations live inside `namespace Papers.arxiv_2501_13664`.

## Scope

- **Included**:
  - Continuous 2D/3D Radon and 3D John integral transforms (`§1.2`, `§2`, `§3`, `§4`), including the exact $\sqrt{1 + s^2}$ arc-length Jacobian identities and coordinate symmetries.
  - Binary decoding $\lambda$ and loose discrete lines $l^n_s(u)$ (`§2.1`), including recursive and floor closed forms, dyadic stage-splitting identities, endpoint values, bounds, complement symmetry, unit-step increments, and monotonicity.
  - 2D multiscale DRT (`§2.1–2.2`), stage-$m$ partial transforms, two-term transition recurrence, displacement support bounds, 4-quadrant full sinogram, and exact algebraic injectivity over arbitrary `[AddCommGroup G]`.
  - Signed coordinate permutations and 12-dodecant quadrilateralized hemisphere coverage (`§3.2`, `§4`), proving that 12 right-handed dodecants cover all nonzero normal and line directions in $\mathbb{R}^3$.
  - 3D multiscale DRT of planes (`§3.1–3.2`), iterated 2D DRT factorization, four-term multiscale recurrence, bit-packed `N × N × 3N` buffer implementation (`basicDRT3D`) proved identical to `drt3DGrid` with exact addition count $9 N^3 \log_2 N$, and the `4N × 4N × 3N` 12-dodecant mosaic.
  - 3D multiscale DJT of lines (`§4.1`), 2D DRT slice reductions, exact algebraic injectivity over `[AddCommGroup G]`, two-term multiscale recurrence, bit-packed `N^2 × 2N × 2N` buffer implementation (`basicDJT3D`) proved identical to `djt3DGrid` with exact addition count $8 N^3 (N - 1)$, and the 12-dodecant family.
  - Adjoint backprojection recurrences, closed-form discrete transposes, inner-product adjointness over `[CommSemiring R]`, exact 3D DRT algebraic injectivity over `[AddCommGroup G]`, and Section 5.2 multigrid high-pass filter, prolongation $\mathcal{P}$, and restriction $\mathcal{S}$ (`§5.1–5.2`).
- **Outside scope**:
  - Empirical Halide CPU/mobile runtime benchmarks (`§6`, Figure 13), numerical $L^2$ condition-number tables (`§6`, Table 1), and empirical MRI / Shepp–Logan phantom reconstruction plots (`§5.2`, `§6`, Figures 9–12, 14–15).

## Module Map

| Module | Paper Section(s) | Main Contents |
|:--- |:--- |:--- |
| [Papers/arxiv_2501_13664.lean](Papers/arxiv_2501_13664/) | Sections 1–5 | Umbrella module importing and documenting the full formalization |
| [DiscreteLines.lean](Papers/arxiv_2501_13664/DiscreteLines.lean) | Sections 1.2, 2.1, 3, 4 | Continuous 2D/3D Radon & John transforms, binary decoding `binDecode`, loose discrete lines `discreteLine` |
| [DRT2D.lean](Papers/arxiv_2501_13664/DRT2D.lean) | Sections 1.3, 2.1–2.2, 5 | 2D DRT `drt2D`, stage invariant `drt2DPartial_succ`, 4-quadrant sinogram `sinogram2DQuad`, `drt2DGrid_injective` |
| [AxisTransform.lean](Papers/arxiv_2501_13664/AxisTransform.lean) | Sections 3.2, 4, 6.2 | `SignedAxisPerm`, 12-dodecant tables `repairedDRTInOrder` & `repairedDJTInOrder`, hemisphere coverage & formalization notes witnesses |
| [DRT3D.lean](Papers/arxiv_2501_13664/DRT3D.lean) | Sections 3.1–3.2 | 3D DRT `drt3D`, `drt3DPartial_succ`, bit-packed `basicDRT3D`, `basicDRT3D_eq_drt3DGrid`, `repairedGlobalDRT3D` |
| [DJT3D.lean](Papers/arxiv_2501_13664/DJT3D.lean) | Section 4.1 | 3D DJT `djt3D`, `djt3DPartial_succ`, bit-packed `basicDJT3D`, `basicDJT3D_eq_djt3DGrid`, `djt3DGrid_injective`, `globalDJT3D` |
| [Inversion3D.lean](Papers/arxiv_2501_13664/Inversion3D.lean) | Sections 1.3, 5.1–5.2 | Backprojection recurrences `drt3DBackprojDown` & `djt3DBackprojDown`, inner-product adjoints, `drt3DGrid_injective`, multigrid operators, Algorithm 2 mutation counterexample |
