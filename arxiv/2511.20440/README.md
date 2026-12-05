# Generalized Uncertainty Principle Theory with a Single Constraint (`arXiv:2511.20440`)

Lean 4 formalization of Matteo Bruno and Sebastiano Segreto, *"Generalized Uncertainty Principle theory with a single constraint"* (`arXiv:2511.20440`, DOI [`10.1142/S021988782650115X`](https://doi.org/10.1142/S021988782650115X), *International Journal of Geometric Methods in Modern Physics*, 2026), proven strictly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

During formalization, seven localized discrepancies were identified in the printed formulas and proof hypotheses of `arXiv:2511.20440`. Every affected theorem is accompanied by a concrete counterexample to the printed statement and a proved adjusted formulation; all downstream results hold on the amended statements. Full details appear in [Formalization Notes](#formalization-notes):

1. **Sec. 2.1, eq. `(2.10)`** (`RotationalReduction2D.lean`): `maggiore2D_eq210_printed_counterexample` / `maggiore2D_eq210_repaired`.
2. **Sec. 2.2, eq. `(2.20)`** (`RotationalReduction3D.lean`): `maggiore3D_eq220_printed_counterexample` / `maggiore3D_eq220_repaired`.
3. **Sec. 2.2, eq. `(2.21)`** (`RotationalReduction3D.lean`): `maggiore3D_eq221_printed_counterexample` / `maggiore3D_eq221_repaired`.
4. **Sec. 3, proof of eq. `(3.1)`** (`HamiltonianConstraint.lean`): `nonSeparableRankOne_mlieDerivForm_ne_zero` / `separableConstraint_mlieDerivForm_eq_zero`.
5. **Subsec. 3.1, eq. `(3.10)`** (`BianchiCosmology.lean`): `bianchiPrintedTwoForm_not_isClosed_of_deriv_ne_zero` / `bianchiRepairedTwoForm_isSymplectic`.
6. **Subsec. 3.1, eq. `(3.16)`** (`BianchiCosmology.lean`): `bianchiEq316_printed_counterexample` / `bianchiReducedHamiltonian`, `bianchiReducedForm_isHamiltonianVectorField`.
7. **App. B, eqs. `(B.4)`–`(B.5)`, `(B.14)`–`(B.15)`, `(B.12)`, `(B.21)`** (`YangMillsBF.lean`): `trace_so3FromVec_bf_eq`, `ym_action_trace_comparison`, `bfHomHamiltonianPrinted_discrepancy`, `ymHomHamiltonianPrinted_discrepancy`.

All items below concern Matteo Bruno and Sebastiano Segreto, *"Generalized Uncertainty Principle theory with a single constraint"* (`arXiv:2511.20440`, `main.tex`). Each discrepancy is minor and repairable: in every case we formalize both a counterexample to the literal printed expression or unseparated hypothesis and a sharp amended theorem strictly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), and all downstream results in the paper remain valid and verified.

---

### 1. Subsection 2.1, Eq. `(2.10)` (`main.tex:210`) — Coordinate Formula for $dJ$

* **Printed expression**: In eq. `(2.10)`, the contraction $\xi_0 \mathbin{\lrcorner} \omega_2 = dJ$ writes $dp_1$ and $dp_2$ in place of $dq_1$ and $dq_2$ in the first two coordinate terms, and prints $+\frac{a}{f^2} p_1 J$ and $+\frac{a}{f^2} p_2 J$ inside the $dp_1$ and $dp_2$ coefficients instead of $-\frac{a}{f} p_1 J$ and $+\frac{a}{f} p_2 J$:
  $$\text{Printed:}\quad \frac{1}{f}\left[p_2\, dp_1 - p_1\, dp_2 - \left(q_2 + \frac{a}{f^2} p_1 J\right) dp_1 + \left(q_1 + \frac{a}{f^2} p_2 J\right) dp_2\right].$$
* **Amended expression**: Using $f \partial_{p_i} f = -a p_i$ (eq. `(2.8)`), the exterior derivative $dJ = d(f(p)^{-1}(q_1 p_2 - q_2 p_1))$ equals
  $$\frac{1}{f}\left[p_2\, dq_1 - p_1\, dq_2 - \left(q_2 - \frac{a}{f} p_1 J\right) dp_1 + \left(q_1 + \frac{a}{f} p_2 J\right) dp_2\right],$$
  which matches $\xi_0 \mathbin{\lrcorner} \omega_2$ identically.
* **Lean declarations** (`Papers/arxiv_2511_20440/RotationalReduction2D.lean`):
  * `Papers.arxiv_2511_20440.maggiore2D_eq210_printed_counterexample`: at $f \equiv 1$, $a \equiv 0$, $(q, p) = ((1, 0), (0, 1))$, and $v = ((1, 0), (0, 0))$, the printed formula gives `0` whereas $dJ(v) = 1$.
  * `Papers.arxiv_2511_20440.maggiore2D_eq210_repaired`: establishes $\xi_0 \mathbin{\lrcorner} \omega_2 = dJ$ and the repaired coordinate identity globally on $\mathcal{M}_2$.

---

### 2. Subsection 2.2, Eq. `(2.20)` (`main.tex:293`) — Sign of the $dq_j$ Term in $\xi^i dJ_i$

* **Printed expression**: In eq. `(2.20)`, the coordinate expansion of $\xi^i (\xi_i \mathbin{\lrcorner} \omega_3) = d\langle \mu, \xi \rangle$ carries a minus sign on the $dq_j$ sum: $-\epsilon_{ijk} \xi^i p_k\, dq_j$.
* **Amended expression**: Because $(\xi_i \mathbin{\lrcorner} (f^{-1} dp_j \wedge dq_j))$ with $\xi_i = -\epsilon_{ijk}(q_j \partial_{q_k} + p_j \partial_{p_k})$ produces $-f^{-1}\epsilon_{ijk} p_j\, dq_k = +f^{-1}\epsilon_{ijk} p_k\, dq_j$, and directly differentiating $J_i = f(p)^{-1}\epsilon_{ijk} q_j p_k$ gives the same $+\epsilon_{ijk} \xi^i p_k\, dq_j$ term, the repaired coordinate identity carries a `$+$` sign.
* **Lean declarations** (`Papers/arxiv_2511_20440/RotationalReduction3D.lean`):
  * `Papers.arxiv_2511_20440.printedEq220RHS` and `Papers.arxiv_2511_20440.maggiore3D_eq220_printed_counterexample`: at $f \equiv 1$, $a \equiv 0$, $\xi = T_1$, $(q, p) = ((0, 1, 0), (0, 0, 1))$, and $v = ((0, 1, 0), 0)$, `printedEq220RHS` equals `-1` while $d\langle \mu, \xi \rangle(v) = 1$.
  * `Papers.arxiv_2511_20440.maggiore3D_eq220_repaired`: proves the amended identity and feeds directly into `maggioreTwoForm3D_isMomentMap`.

---

### 3. Subsection 2.2, Eq. `(2.21)` (`main.tex:297–301`) — $dq$-Block Sign and $f(p)^{-1}$ in $d_x\mu$

* **Printed expression**: On $\mu^{-1}(0)$, eq. `(2.21)` prints the $3 \times 6$ Jacobian $d_x\mu = \begin{pmatrix} \widehat{p} & \widehat{q} \end{pmatrix}$ (`printedEq221Matrix`), omitting $f(p)^{-1}$ and using $+\widehat{p}$ in the $dq$-block.
* **Amended expression**: Since $J_i(q, p) = f(p)^{-1} (q \times p)_i$ vanishes along $\mu^{-1}(0)$, the $\partial_p(f^{-1})$ derivative drops out and
  $$d_x J = f(p)^{-1} \begin{pmatrix} -\widehat{p} & \widehat{q} \end{pmatrix}$$
  (`repairedEq221Matrix`, where $\widehat{v}_{ij} = -\epsilon_{ijk} v_k$ in the paper's `crossProductMatrix` convention).
* **Lean declarations** (`Papers/arxiv_2511_20440/RotationalReduction3D.lean`):
  * `Papers.arxiv_2511_20440.printedEq221Matrix`, `Papers.arxiv_2511_20440.printedEq221Matrix_entries`, and `Papers.arxiv_2511_20440.maggiore3D_eq221_printed_counterexample`: at $f \equiv 1$, $(q, p) = ((0, 0, 1), (0, 0, 1)) \in \mu^{-1}(0)$, and $v = ((0, 1, 0), 0)$, the printed matrix gives `-1` while $d_x\mu(v)(T_1) = 1$.
  * `Papers.arxiv_2511_20440.repairedEq221Matrix` and `Papers.arxiv_2511_20440.maggiore3D_eq221_repaired`: prove the repaired Jacobian on $\mu^{-1}(0)$ and establish constant rank $2$ (`maggioreJ3D_mfderivRank_eq_two`).

---

### 4. Section 3, Proof of Eq. `(3.1)` (`main.tex:375–376`) — Separability Required for $\mathcal{L}_{X_t}(\omega|_N) = 0$

* **Printed argument**: In the proof of eq. `(3.1)`, after showing $(X_t \mathbin{\lrcorner} \omega|_N)_x = \sum_a \partial_{x^a} H(t, x, \varphi(t, x))\, dx^a = -\partial_{x^{2n+1}} H(t, x, \varphi(t, x))\, d_N(\varphi(t, \cdot))_x$ (eq. `(3.7)`), the text treats the resulting $1$-form on $N$ as automatically closed for any single rank-$1$ constraint $H$ solving to $x^{2n+1} = \varphi(x^0, x)$, concluding $\mathcal{L}_{X_t}(\omega|_N) = 0$.
* **Discrepancy & adjusted formulation**: When $H$ couples the solved variable $x^{2n+1}$ nontrivially to the spatial variables $x$, the factor $-\partial_{x^{2n+1}} H(t, x, \varphi(t, x))$ need not be constant on $N$, so $d_N(X_t \mathbin{\lrcorner} \omega|_N) = \mathcal{L}_{X_t}(\omega|_N)$ can be nonzero even on standard Darboux $\mathbb{R}^4$ with an everywhere rank-$1$ constraint. Under additive separability $H(x^0, x, x^{2n+1}) = G(x^0, x^{2n+1}) + \mathcal{H}(x^0, x)$ (which holds for all ADM-type and Bianchi cosmological constraints studied in the paper), $X_t \mathbin{\lrcorner} \omega|_N = d_N\mathcal{H}(t, \cdot)$ is exact and $\mathcal{L}_{X_t}(\omega|_N) = 0$.
* **Lean declarations** (`Papers/arxiv_2511_20440/HamiltonianConstraint.lean`):
  * `Papers.arxiv_2511_20440.nonSeparableRankOne_mlieDerivForm_ne_zero`: on Darboux $\mathbb{R}^4$ (`adaptedDarbouxLinearForm 1`, which is symplectic and block-commutative), the everywhere rank-$1$ constraint $H(q_0, (q_1, p_1), p_0) = e^{q_1}(p_0 - p_1)$ (`nonSeparableRankOneH`, solving globally to $\varphi = p_1$) has $X_H$ nowhere tangent to $N$ yet $\mathcal{L}_{X_t}(\omega|_N) \neq 0$ for every $t \in \mathbb{R}$.
  * `Papers.arxiv_2511_20440.projectedConstraintVec_interior_reducedSliceForm` and `Papers.arxiv_2511_20440.separableConstraint_mlieDerivForm_eq_zero`: prove eq. `(3.7)` in full generality and prove $X_t \mathbin{\lrcorner} \omega|_N = d_N \mathcal{H}(t, \cdot)$ and $\mathcal{L}_{X_t}(\omega|_N) = 0$ under separability (complemented by `spacetimeNoncomm_mlieDerivForm_ne_zero` for Subsection 3.2).

---

### 5. Subsection 3.1, Eq. `(3.10)` (`main.tex:395–406`) — Closedness of the Bianchi Ambient Two-Form

* **Printed expression**: In eq. `(3.10)`, the ambient Bianchi two-form on $T^*\mathbb{R}^3$ scales the $(q_0, p_0)$ clock block by $f(p_1, p_2)^{-1}$:
  $$\omega_{\mathrm{printed}} = \frac{1}{f(p_1, p_2)}\left(dp_0 \wedge dq_0 + dp_1 \wedge dq_1 + dp_2 \wedge dq_2\right) - \frac{l}{f(p_1, p_2)^2}\, dp_1 \wedge dp_2.$$
* **Discrepancy & adjusted formulation**: Because $f$ depends on $(p_1, p_2)$ while the clock block is independent of $(q_0, p_0)$, $d(f(p_1, p_2)^{-1}\, dp_0 \wedge dq_0) \neq 0$ whenever $\nabla_{(p_1, p_2)} f \neq 0$, so $\omega_{\mathrm{printed}}$ is not closed and hence not symplectic for any non-constant $f$. Leaving the $(q_0, p_0)$ clock block undeformed,
  $$\omega_{\mathrm{repaired}} = dp_0 \wedge dq_0 + \omega_{\mathrm{sp}},$$
  yields a globally exact symplectic form $\omega_{\mathrm{repaired}} = d\theta_{\mathrm{Bianchi}}$ that satisfies block-commutativity (`IsBlockCommutativeTwoForm`) and induces the exact same reduced two-form $\omega|_N$ (eq. `(3.13)`), projected vector field $X_t$ (eq. `(3.14)`), and reduced dynamics (eq. `(3.15)`).
* **Lean declarations** (`Papers/arxiv_2511_20440/BianchiCosmology.lean`):
  * `Papers.arxiv_2511_20440.bianchiPrintedTwoForm` and `Papers.arxiv_2511_20440.bianchiPrintedTwoForm_not_isClosed_of_deriv_ne_zero`: prove $\neg\,\mathrm{IsClosed}(\omega_{\mathrm{printed}})$ whenever $\nabla_{(p_1, p_2)} f \neq 0$.
  * `Papers.arxiv_2511_20440.bianchiLiouvilleOneForm`, `Papers.arxiv_2511_20440.bianchiLiouvilleOneForm_mextDeriv`, `Papers.arxiv_2511_20440.bianchiRepairedTwoForm`, `Papers.arxiv_2511_20440.bianchiRepairedTwoForm_isSymplectic`, `Papers.arxiv_2511_20440.bianchiAdaptedTwoForm_isBlockCommutative`, and `Papers.arxiv_2511_20440.bianchiGaussian_witness`: prove global exactness, symplecticity, block-commutativity, and instantiation on a non-Darboux Gaussian deformation $f_\beta$ with $\beta > 0$.

---

### 6. Subsection 3.1, Eq. `(3.16)` (`main.tex:438`) — Potential Argument in $H_t$

* **Printed expression**: Eq. `(3.16)` writes the reduced time-dependent Hamiltonian as $H_t = p_1^2 + p_2^2 + e^{4t} V(p_1, p_2)$ (`bianchiPrintedReducedHamiltonian`).
* **Amended expression**: The Misner potential is a function of the anisotropy configuration variables $(q_1, q_2)$, so the reduced Hamiltonian generating $X_t$ is $H_t = p_1^2 + p_2^2 + e^{4t} V(q_1, q_2)$ (`bianchiReducedHamiltonian`).
* **Lean declarations** (`Papers/arxiv_2511_20440/BianchiCosmology.lean`):
  * `Papers.arxiv_2511_20440.bianchiPrintedReducedHamiltonian` and `Papers.arxiv_2511_20440.bianchiEq316_printed_counterexample`: prove that whenever $\nabla V \neq 0$, `bianchiPrintedReducedHamiltonian` is not a Hamiltonian for `bianchiProjectedVec` under $\omega|_N$.
  * `Papers.arxiv_2511_20440.bianchiReducedHamiltonian` and `Papers.arxiv_2511_20440.bianchiReducedForm_isHamiltonianVectorField`: prove $X_t \mathbin{\lrcorner} \omega|_N = dH_t$ and $\mathcal{L}_{X_t}(\omega|_N) = 0$.

---

### 7. Appendix B, Eqs. `(B.4)`–`(B.5)`, `(B.14)`–`(B.15)`, `(B.12)`, `(B.21)` (`main.tex:586–600, 625–631, 673, 685–695, 729`) — Trace Normalizations and Homogeneous Legendre Sign

* **Printed expressions**:
  1. Using the paper's explicit $\mathfrak{so}(3)$ matrices $(T_i)_{jk} = \epsilon_{ijk}$ (`main.tex:586–600`), one has $\mathrm{tr}(T_i T_j) = -2\delta_{ij}$. Eqs. `(B.4)`–`(B.5)` therefore require $-\frac{1}{2}\mathrm{tr}(B F_{01}) = \sum_i B^i F_{01}^i$ to match the stated component Lagrangian, and with $\star F = -F_{01}$ (`main.tex:689`) eq. `(B.14)` gives $-\frac{1}{4}\mathrm{tr}(F_{01}(\star F)) = -\frac{1}{2}\sum_i (F_{01}^i)^2$, whereas eq. `(B.15)` has $+\frac{1}{2}\sum_i (F_{01}^i)^2 = -\frac{1}{2}\!\left(-\frac{1}{2}\mathrm{tr}(F_{01}(\star F))\right)$.
  2. In the homogeneous BF Hamiltonian `(B.12)` (`main.tex:673`) and homogeneous Yang–Mills Hamiltonian `(B.21)` (`main.tex:729`), the printed formulas carry $+\Lambda^i \epsilon_{ijk} q^j p^k$ (`bfHomHamiltonianPrinted`, `ymHomHamiltonianPrinted`).
* **Amended expressions**: Carrying out the Legendre transform $p_i \dot{q}^i + \lambda^i \Pi_i - L$ directly from `(B.10)` and `(B.19)` gives $-\Lambda^i \epsilon_{ijk} q^j p_k$ (`bfHomHamiltonianExact`, `ymHomHamiltonianExact`). Both signs enforce the identical Gauss constraint $\epsilon_{ijk} q^j p_k = 0$ and coincide on the constraint locus.
* **Lean declarations** (`Papers/arxiv_2511_20440/YangMillsBF.lean`):
  * `Papers.arxiv_2511_20440.trace_so3BasisT_mul`, `Papers.arxiv_2511_20440.normTrace_so3BasisT_mul`, `Papers.arxiv_2511_20440.trace_so3FromVec_bf_eq`, and `Papers.arxiv_2511_20440.ym_action_trace_comparison`: record the exact matrix-trace identities for `(B.4)`–`(B.5)` and `(B.14)`–`(B.15)`.
  * `Papers.arxiv_2511_20440.bfHomHamiltonianExact_eq_legendre`, `Papers.arxiv_2511_20440.ymHomHamiltonianExact_eq_legendre`, `Papers.arxiv_2511_20440.bfHomHamiltonianPrinted_discrepancy`, `Papers.arxiv_2511_20440.ymHomHamiltonianPrinted_discrepancy`, `Papers.arxiv_2511_20440.bfHomHamiltonian_gaussConstraint_bracket`, `Papers.arxiv_2511_20440.ymHomHamiltonian_gaussConstraint_bracket`, and `Papers.arxiv_2511_20440.ymHomHamiltonian_eq_on_gauss`: establish the exact Legendre transforms, explicit counterexamples to the printed signs, Poisson-consistency brackets $\{\Pi_i, H\} = \pm G_i$, and agreement on the Gauss constraint surface.

## Source & Attribution

* **Title**: *Generalized Uncertainty Principle theory with a single constraint*
* **Authors / Attribution Parties**: Matteo Bruno, Sebastiano Segreto
* **Copyright**: Copyright © 2025 the author(s) (Matteo Bruno, Sebastiano Segreto)
* **Source**: [`https://arxiv.org/abs/2511.20440`](https://arxiv.org/abs/2511.20440) (`arXiv:2511.20440`; publication date 2025-11-25), published in *International Journal of Geometric Methods in Modern Physics* (2026), DOI [`10.1142/S021988782650115X`](https://doi.org/10.1142/S021988782650115X)
* **License**: Creative Commons Attribution 4.0 International (**CC BY 4.0**) — canonical URL [`https://creativecommons.org/licenses/by/4.0/`](https://creativecommons.org/licenses/by/4.0/) (recorded as `http://creativecommons.org/licenses/by/4.0/` in `SOURCE_LICENSE.txt`); full legal code at [`https://creativecommons.org/licenses/by/4.0/legalcode`](https://creativecommons.org/licenses/by/4.0/legalcode)
* **Disclaimer of Warranties**: Provided "as-is" without warranties of any kind (see Section 5, *Disclaimer of Warranties and Limitation of Liability*, of the [CC BY 4.0 Legal Code](https://creativecommons.org/licenses/by/4.0/legalcode))
* **Adaptation Notice**: The Lean 4 files in `Papers/arxiv_2511_20440/` and `Papers/arxiv_2511_20440.lean`, together with this documentation, are an AI-generated Lean 4 adaptation translating the paper's definitions, constructions, theorems, and proofs into formal Lean 4 code, including sharp repairs and explicit counterexamples for the seven typographical/mathematical discrepancies cataloged in `## Formalization Notes`.
* **Non-Endorsement**: Neither the original authors nor any attribution parties endorse this formalization or the adaptations made herein.

## Overview & Scope

All declarations in this formalization live inside `namespace Papers.arxiv_2511_20440` and depend strictly on standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). It builds directly on Mathlib and TauCeti smooth-manifold, Lie-group, symplectic, de Rham cohomology, differential-form, and vector-bundle infrastructure (`TauCeti.SmoothTwoForm`, `TauCeti.SymplecticForm`, `TauCeti.IsMomentMap`, `TauCeti.IsEquivariantMomentMap`, `TauCeti.deRhamCohomology`, `IsLocalFrameOn`, `Matrix.specialOrthogonalGroup`, `AddCircle`).

Every mathematical section and appendix of the paper is formalized:

* **Section 2** (`GUPAlgebra.lean`): general $2d$-dimensional classical GUP Poisson algebra, mutual inverse identities between $\omega^{ab}$ and $\omega_{ab}$, symplectic vector fields, Darboux specialization, and natural reduction charts.
* **Appendix A** (`InvariantBundles.lean`): characterization of $G$-equivariant triviality of $G$-invariant smooth vector bundles via global smooth $G$-invariant frames, plus the rank-$1$ invariant line-bundle specialization and non-equivariant global frame theorem.
* **Subsection 2.1** (`RotationalReduction2D.lean`, `SymplecticQuotient2D.lean`): 2D Maggiore GUP algebra, $SO(2) \simeq S^1$ Hamiltonian moment map, regular constraint surface $S_2 = J^{-1}(0)$, collinear line-bundle trivialization, signed-norm global charts, reduced symplectic form $\tilde{\omega}_2 = -f(\rho)^{-1}\,dr \wedge d\rho$, and polar natural reduction chart.
* **Subsection 2.2** (`RotationalReduction3D.lean`, `SymplecticQuotient3D.lean`): 3D Maggiore GUP algebra, $SO(3)$-equivariant moment map, constant rank $2$ along the singular level $S_3 = \mu^{-1}(0)$ with $SO(2)$-conjugate stabilizers, collinear line-bundle trivialization and 4D embedding, reduced symplectic form $\tilde{\omega}_3 = f(\rho)^{-1}\,d\rho \wedge dr$, and spherical natural reduction chart.
* **Section 3 & Subsection 3.2** (`HamiltonianConstraint.lean`): single Hamiltonian-constraint reduction, manifold tangency of $X_H$ to $H^{-1}(0)$, local time straightening, de Rham $H^1_{\mathrm{dR}}(N) = 0$ Hamiltonian existence criterion, adapted-chart identity eq. `(3.7)`, sharp separability criterion for $\mathcal{L}_{X_t}(\omega|_N) = 0$, non-separable rank-$1$ counterexample, and space-time noncommutativity obstruction.
* **Subsection 3.1** (`BianchiCosmology.lean`): Bianchi GUP cosmology in Misner variables, exact ambient symplectic form repair for eq. `(3.10)`, reduced symplectic form $\omega|_N$, projected vector field $X_t$, reduced Hamiltonian $H_t$ (with eq. `(3.16)` repair), and concrete non-Darboux Gaussian Bianchi witness.
* **Appendix B** (`YangMillsBF.lean`): 2D cosmological $SO(3)$ BF and Yang–Mills theories on $\mathbb{R} \times S^1$, Wang's classification of $U(1)$-invariant connections on $S^1$, trace normalization identities, Legendre-transform Hamiltonians and Gauss constraint for periodic and homogeneous reductions, and GUP symplectic reduction descent of $H_{\mathrm{YM}} = \frac{1}{2}\|p\|^2$ to $\tilde{H}_{\mathrm{YM}} = \frac{1}{2}\rho^2$.

Sections 1 and 4 are narrative introduction and conclusion prose containing no standalone formal claims.

## Module Map

Root export module: [`Papers/arxiv_2511_20440.lean`](Papers/arxiv_2511_20440/)

1. **`Papers/arxiv_2511_20440/Defs.lean`** — Shared $2d \times 2d$ GUP Poisson and symplectic matrices (`gupPoissonMatrix`, `gupSymplecticMatrix`), bilinear/linear-symplectic forms (`gupBilinForm`, `gupLinearSymplecticForm`), Poisson bracket (`gupPoissonBracket`), `TauCeti.SmoothTwoForm` lift (`gupSmoothTwoForm`), `IsNaturalReductionChart`, and $G$-invariant smooth vector-bundle definitions (`IsInvariantVectorBundle`, `IsInvariantSection`, `IsInvariantGlobalFrame`, `IsEquivariantlyTrivialBundle`, `IsTrivialBundle`).
2. **`Papers/arxiv_2511_20440/GUPAlgebra.lean`** — Section 2 matrix inverse and skew-symmetry theorems (`gupPoissonMatrix_mul_gupSymplecticMatrix`, `gupSymplecticMatrix_mul_gupPoissonMatrix`), fundamental Poisson brackets (`gupPoissonBracket_p_p`, `gupPoissonBracket_q_q`, `gupPoissonBracket_q_p`), `TauCeti.SmoothTwoForm.poissonBracket` bridge (`gupPoissonBracket_eq_smoothTwoForm_poissonBracket`), nondegeneracy and Darboux specialization (`gupSmoothTwoForm_isNondegenerate`, `gupSmoothTwoForm_darboux_isSymplectic`), and natural chart symplecticity (`IsNaturalReductionChart.isSymplectic_on_domain`, `polarParam2D_pullback_darboux`).
3. **`Papers/arxiv_2511_20440/InvariantBundles.lean`** — Appendix A fiberwise linear equivalence (`IsInvariantVectorBundle.fiberLinearEquiv`), **Proposition of Appendix A** (`isEquivariantlyTrivialBundle_iff_exists_invariantGlobalFrame`), rank-$1$ invariant line-bundle criterion (`isEquivariantlyTrivialBundle_of_rank_one_invariantSection`), and non-equivariant global frame equivalence (`isTrivialBundle_iff_exists_isLocalFrameOn_univ`).
4. **`Papers/arxiv_2511_20440/RotationalReduction2D.lean`** — Subsection 2.1 (Part 1): 2D Maggiore GUP algebra (`angMom2D`, `maggioreL2D`, `maggioreTwoForm2D`), symplecticity under $f \partial_{p_i} f = -a p_i$ (`maggioreTwoForm2D_isSymplectic`), non-Darboux witness (`gaussianMaggiore_witness`), $SO(2) \simeq S^1$ Lie group action (`so2EquivCircle`, `so2_action_free_on_phaseSpace2D`), moment map (`maggioreTwoForm2D_isMomentMap`, `maggiore2D_eq210_repaired`), constant rank $1$ (`angMomOnPhaseSpace2D_mfderivRank_eq_one`), and regular constraint surface $S_2 = J^{-1}(0)$ (`constraintSurface2D`, `mem_constraintSurface2D_iff_collinear`).
5. **`Papers/arxiv_2511_20440/SymplecticQuotient2D.lean`** — Subsection 2.1 (Part 2): $SO(2)$-equivariant triviality of the 2D collinear bundle (`collinearBundle2D_isEquivariantlyTrivial`, `constraintSurface2DEquivTrivial`), quotient $\mathcal{M}_2 \sslash SO(2) \simeq \mathbb{R}_+ \times \mathbb{R}$ (`symplecticQuotient2DHomeomorph`), naive-norm obstructions (`naiveNormCoords2D_not_inj_on_orbits`, `naiveNormCoords2D_not_differentiableAt_zero`), overlapping signed-norm charts (`signedNormChart1`, `signedNormChart2`, `signedNormCharts_agree_on_overlap`), reduced symplectic form (`reducedMaggioreTwoForm2D`, `reducedMaggioreTwoForm2D_isSymplectic`), uniqueness (`reducedMaggioreTwoForm2D_unique`), and natural polar reduction chart (`polarParam2D_isNaturalReductionChart`).
6. **`Papers/arxiv_2511_20440/RotationalReduction3D.lean`** — Subsection 2.2 (Part 1): 3D Maggiore GUP algebra (`maggioreJ3D`, `maggioreL3D`, `maggioreTwoForm3D`), Poisson brackets (`maggiore3D_poissonBracket_J_q`, `_J_p`, `_J_J`), symplecticity (`maggioreTwoForm3D_isSymplectic`, `gaussianMaggiore3D_witness`), $SO(3)$ Lie group action and equivariant moment map (`maggioreTwoForm3D_isMomentMap`, `maggioreTwoForm3D_isEquivariantMomentMap`), eqs. `(2.20)`–`(2.21)` repairs and counterexamples (`maggiore3D_eq220_repaired`, `maggiore3D_eq221_repaired`), and singularity of $0$ with constant rank $2$ and $SO(2)$-conjugate stabilizers (`maggioreJ3D_zero_not_isRegularValue`, `maggioreJ3D_mfderivRank_eq_two`, `stabilizer_phaseSpace3D_conj_so2`).
7. **`Papers/arxiv_2511_20440/SymplecticQuotient3D.lean`** — Subsection 2.2 (Part 2): $SO(3)$-equivariant triviality and 4D smooth embedding of $S_3$ (`collinearBundle3D_isEquivariantlyTrivial`, `constraintSurface3DEquivTrivial`, `constraintSurface3D_isSmoothEmbedding`), quotient $\mathcal{M}_3 \sslash SO(3) \simeq \mathbb{R}_+ \times \mathbb{R}$ (`symplecticQuotient3DHomeomorph`), reduced symplectic form $\tilde{\omega}_3 = f(\rho)^{-1}\,d\rho \wedge dr$ (`reducedMaggioreTwoForm3D`, `reducedMaggioreTwoForm3D_isSymplectic`), uniqueness and kernel characterization (`reducedMaggioreTwoForm3D_unique`, `pullback_maggioreTwoForm3D_ker_eq`), and spherical natural reduction chart (`sphericalParam3D_isNaturalReductionChart`).
8. **`Papers/arxiv_2511_20440/HamiltonianConstraint.lean`** — Section 3 & Subsection 3.2: manifold tangency (`hamiltonianVectorField_tangent_zeroLocus`), time straightening (`exists_timeStraighteningChart`), de Rham Hamiltonian existence (`exists_hamiltonian_of_mlieDerivForm_eq_zero`), block-commutativity (`isBlockCommutativeTwoForm_iff_poissonBracket`, `evalSpatialBlock_eq_of_isClosed`), interior-product formula eq. `(3.7)` (`projectedConstraintVec_interior_reducedSliceForm`), sharp separability theorem (`separableConstraint_mlieDerivForm_eq_zero`), non-separable rank-$1$ counterexample (`nonSeparableRankOne_mlieDerivForm_ne_zero`), and space-time noncommutativity obstruction (`spacetimeNoncomm_mlieDerivForm_ne_zero`).
9. **`Papers/arxiv_2511_20440/BianchiCosmology.lean`** — Subsection 3.1: Misner phase space and closure function (`bianchiClosureL`, `bianchiHamiltonian`), eq. `(3.10)` non-closedness counterexample (`bianchiPrintedTwoForm_not_isClosed_of_deriv_ne_zero`) and exact symplectic repair (`bianchiLiouvilleOneForm_mextDeriv`, `bianchiRepairedTwoForm_isSymplectic`), reduced form and Hamiltonian evolution (`bianchiReducedForm_eq_gupSmoothTwoForm`, `bianchiReducedHamiltonian`, `bianchiReducedForm_isHamiltonianVectorField`), eq. `(3.16)` counterexample (`bianchiEq316_printed_counterexample`), and Gaussian Bianchi witness (`bianchiGaussian_witness`).
10. **`Papers/arxiv_2511_20440/YangMillsBF.lean`** — Appendix B: 2D cylindrical spacetime and $U(1)$ symmetry (`lorentzianMetric2D`, `u1Shift2D_isometry`), Wang's classification on $S^1$ (`wangClassification_circle_so3`), $\mathfrak{so}(3)$ basis and trace pairings (`so3BasisT_matrices`, `trace_so3FromVec_bf_eq`, `ym_action_trace_comparison`), periodic and homogeneous BF/YM Lagrangians and Hamiltonians (`bfHamiltonian2D_eq_legendre`, `ymHamiltonian2D_eq_ibp`, `bfHomHamiltonianExact_eq_legendre`, `ymHomHamiltonianExact_eq_legendre`, `bfHomHamiltonianPrinted_discrepancy`, `ymHomHamiltonianPrinted_discrepancy`), and GUP symplectic reduction descent of $H_{\mathrm{YM}}$ (`yangMillsHamiltonian_descends_exists_unique`, `reducedYangMillsHamiltonian_isHamiltonianVectorField`, `reducedYangMills_poissonBrackets`).
