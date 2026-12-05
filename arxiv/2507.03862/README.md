# Eigenvalue Equations for Sieved Polynomials or Proving Askey Right Again

Lean 4 formalization of Luc Vinet and Alexei Zhedanov, *"Eigenvalue equations for sieved
polynomials or proving Askey right again"*, `arXiv:2507.03862v1`
(https://arxiv.org/abs/2507.03862), verified under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

---

## Formalization Notes

This section records minor mathematical and typographical clarifications identified while
formalizing Luc Vinet and Alexei Zhedanov, *"Eigenvalue equations for sieved polynomials or proving
Askey right again"*, `arXiv:2507.03862v1` (https://arxiv.org/abs/2507.03862). The first item
concerns an intermediate factorization identity whose amended form feeds directly into the proof of
the paper's main theorems (Theorems 5.4, 5.5, 6.1, 6.2 and Corollaries 7.1, 7.2), all of which hold
as stated; the second records two minor convention and regularity clarifications for Theorem 5.5.

---

### 1. Parity Subcases in the Sieved CMV Factorization (Section 4.1, Equations (4.7)–(4.9))

* **Source location**: `arXiv:2507.03862v1`, Section 4.1 (`Sieved_Askey.tex`, lines 399–415),
  Equations (4.7)–(4.9).
* **Description**: For $n = N k + j$ with $0 \le j < N$, combining the CMV definition
  $\psi_{2m}(z) = z^m \Phi_{2m}(z^{-1})$, $\psi_{2m+1}(z) = z^{-m} \Phi_{2m+1}(z)$ (Eqs. (3.7) and
  (4.6)) with the Ismail–Li identity $\Phi_{Nk+j}(z; N) = z^j \Phi_k(z^N; 1)$ (Eq. (4.5)) yields a
  factorization that depends on the parity of the quotient $k = \lfloor n / N \rfloor$ as well as
  $n$, $N$, and $j$:
  * When $k$ is even, $\psi_{Nk+j}(z; N) = z^{-j/2} \psi_k(z^N; 1)$ if $n$ is even (so $j$ is even),
    and $\psi_{Nk+j}(z; N) = z^{(j+1)/2} \psi_k(z^{-N}; 1)$ if $n$ is odd (so $j$ is odd).
  * When $k$ is odd, $\psi_{Nk+j}(z; N) = z^{(N-j)/2} \psi_k(z^{-N}; 1)$ if $n = Nk+j$ is even, and
    $\psi_{Nk+j}(z; N) = z^{(-N+j+1)/2} \psi_k(z^N; 1)$ if $n = Nk+j$ is odd.
  In Equations (4.7)–(4.9), the display groups cases by the parity of $(n, N, j)$ without
  distinguishing the parity of $k$. When $N$ is even, $n = Nk + j$ and $j$ always have the same
  parity, so the subcases "$n$ even, $j$ odd" in Eq. (4.7) and "$n$ odd, $N$ even, $j$ even" in
  Eq. (4.8) cannot occur, while for $N$ even, $k$ odd, and $j$ even (so $n$ is even),
  $\psi_n(z; N) = z^{(N-j)/2} \psi_k(z^{-N}; 1)$ rather than $z^{-j/2} \psi_k(z^N; 1)$.
* **Lean counterexample**: `Papers.arxiv_2507_03862.errata_eq_4_7_counterexample` in
  `Papers/arxiv_2507_03862/SievedJacobi.lean` (evaluating $\psi_2(2; 2)$ for $\alpha = \beta = 0$,
  $N = 2$, $k = 1$, $j = 0$, $n = 2$, $z = 2$).
* **Amended statements**: `Papers.arxiv_2507_03862.sievedCmvPsiFun_k_even`,
  `Papers.arxiv_2507_03862.sievedCmvPsiFun_k_odd_n_even`,
  `Papers.arxiv_2507_03862.sievedCmvPsiFun_k_odd_n_odd`,
  `Papers.arxiv_2507_03862.sievedCmvPsiFun_k_odd_N_even`, and
  `Papers.arxiv_2507_03862.sievedCmvPsiFun_k_odd_N_odd` in
  `Papers/arxiv_2507_03862/SievedJacobi.lean`. These repaired factorizations are used directly in
  `Papers/arxiv_2507_03862/CmvEigenvalue.lean` to prove **Theorem 5.4**
  (`sievedDunklOpL_sievedJacobiPsiFun`).

### 2. Inner Product Convention and Parameter Regularity in Theorem 5.5 (Section 5, Equations (5.28)–(5.29))

* **Source location**: `arXiv:2507.03862v1`, Section 5 (`Sieved_Askey.tex`, lines 583–630),
  Theorem 5.5, Equations (5.28)–(5.29).
* **Description**: Two minor typographical and regularity details in Theorem 5.5 are made explicit
  in the formalization:
  * **Hermitian conjugate in Eq. (5.28)**: Equation (5.28) writes the unit-circle scalar product as
    $\int_0^{2\pi} f(e^{i\theta})\,\bar{g}(e^{-i\theta})\,\rho(\theta; N)\,d\theta$. For general
    complex-valued functions $g$ on the unit circle, the standard Hermitian inner product uses the
    complex conjugate $\overline{g(e^{i\theta})}$ (formalized as
    `starRingEnd ℂ (g (Complex.exp (Complex.I * ↑θ)))` in `sievedUnitCircleInner`), which agrees
    with $\bar{g}(e^{-i\theta})$ when $g$ has real coefficients and is the form needed for
    Hermitian self-adjointness $(L(N)f, g) = (f, L(N)g)$ on general $C^1$ functions and complex
    Laurent polynomials.
  * **Parameter domain for global $C^1$ weight regularity**: For the integral self-adjointness
    statements (`sievedUnitCircleInner_sievedDunklOpL` and
    `sievedUnitCircleInner_sievedDunklOpL_laurent`), the formalization assumes $0 < \alpha$ and
    $0 < \beta$ so that the weight
    $\rho(\theta; N) = (1 - \cos N\theta)^{\alpha+1/2}(1 + \cos N\theta)^{\beta+1/2}$ is globally
    $C^1$ on $\mathbb{R}$ (`hasDerivAt_sievedJacobiWeight_of_pos`), enabling direct integration by
    parts on $[0, 2\pi]$ without splitting at the zeros of $\sin(N\theta)$. The pointwise formal
    adjoint relation $L(N)^\dagger \rho = \rho L(N)$ (`sievedDunklOpL_adjoint_mul_weight`) is proved
    for all real $\alpha, \beta$ away from the zeros of $\sin(N\theta)$.
* **Lean declarations**: `Papers.arxiv_2507_03862.sievedUnitCircleInner`,
  `Papers.arxiv_2507_03862.hasDerivAt_sievedJacobiWeight_of_pos`,
  `Papers.arxiv_2507_03862.sievedDunklOpL_adjoint_mul_weight`,
  `Papers.arxiv_2507_03862.sievedUnitCircleInner_sievedDunklOpL`, and
  `Papers.arxiv_2507_03862.sievedUnitCircleInner_sievedDunklOpL_laurent` in
  `Papers/arxiv_2507_03862/CmvSelfAdjoint.lean`.

## Source & Attribution

* **Title**: *Eigenvalue equations for sieved polynomials or proving Askey right again*
* **Authors / Creators**: Luc Vinet and Alexei Zhedanov
* **Source E-Print**: `arXiv:2507.03862v1` (submitted 5 July 2025),
  https://arxiv.org/abs/2507.03862
* **Copyright Notice**: Copyright © 2025 Luc Vinet, Alexei Zhedanov. Retained under the license.
* **License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`),
  https://creativecommons.org/licenses/by/4.0/ (full legal code:
  https://creativecommons.org/licenses/by/4.0/legalcode).
* **Disclaimer of Warranties**: Pursuant to Section 5 of `CC BY 4.0`
  (https://creativecommons.org/licenses/by/4.0/legalcode), the original work is provided "as-is"
  and "as-available", without representations or warranties of any kind.
* **Adaptation / Modification Notice**: The Lean 4 modules in `Papers/arxiv_2507_03862/`,
  `Papers/arxiv_2507_03862.lean`, and the accompanying documentation in `README.md` constitute an
  AI-generated formal mathematical adaptation of `arXiv:2507.03862v1`, translating its definitions,
  lemmas, propositions, theorems, corollaries, and proofs into machine-checked Lean 4 code.
* **Non-Endorsement Notice**: Nothing in this formalization constitutes or implies permission to
  assert or imply that the original authors or attribution parties endorse, sponsor, or approve of
  this adaptation or its use.

---

## Mathematical Overview

Sieved orthogonal polynomials were discovered in 1984 by Al-Salam, Allaway, and Askey, who obtained
the sieved ultraspherical polynomials of the first and second kind by taking a $q \to e^{2\pi i / N}$
root-of-unity limit of the continuous $q$-ultraspherical (Rogers) polynomials. Already in that 1984
paper (and repeatedly in subsequent discussions), Richard Askey raised the problem of finding a
differential or differential-difference eigenvalue equation for the sieved polynomials.

Vinet and Zhedanov solve Askey's problem for the full two-parameter family of sieved Jacobi
polynomials $P_n(x; N)$ and $Q_n(x; N)$ (and their ultraspherical specializations $\alpha = \beta$)
by lifting the problem from the real line $[-2, 2]$ ($x = z + z^{-1}$) to the unit circle via the
Szegő mapping and Cantero–Moral–Velázquez (CMV) Laurent polynomials:

1. **Dunkl Operators and the Bannai–Ito Paradigm (Section 2)**: The first-order Dunkl
   differential-reflection operator $L = F_0(x) + F_1(x)R_- + G_0(x)\partial_x + G_1(x)\partial_x R_-$
   (Eq. (2.1)) and the first-order Bannai–Ito shift-reflection operator
   $L = F(x)(I - R) + G(x)(T^+ R - I)$ (Eq. (2.2)) illustrate how $-1$ orthogonal polynomials can be
   diagonalized by first-order operators involving reflections.
2. **OPUC, CMV Laurent Polynomials, and Szegő Polynomials (Section 3)**: Given Verblunsky
   parameters $a_n$, the monic OPUC $\Phi_n(z)$ satisfy $\Phi_{n+1}(z) = z \Phi_n(z) - a_n \Phi_n^*(z)$
   with $\Phi_n^*(z) = z^n \Phi_n(z^{-1})$, and the CMV Laurent polynomials
   $\psi_{2n}(z) = z^n \Phi_{2n}(z^{-1})$, $\psi_{2n+1}(z) = z^{-n} \Phi_{2n+1}(z)$ map to the
   monic real-line Szegő polynomials $P_n(x)$ and $Q_n(x)$ in $x = z + z^{-1}$ via
   $P_n(z + z^{-1}) = \psi_{2n-1}(z) + \psi_{2n-1}(z^{-1})$ and
   $(z - z^{-1}) Q_n(z + z^{-1}) = \psi_{2n+1}(z) - \psi_{2n+1}(z^{-1})$.
3. **Sieved Jacobi OPUC and OPRL (Section 4)**: Starting from the Jacobi OPUC Verblunsky parameters
   $a_n = -\frac{\alpha + 1/2 + (-1)^{n+1}(\beta + 1/2)}{n + \alpha + \beta + 2}$, the sieved
   parameters $a_{Nk-1}(N) = a_{k-1}$ (and $0$ otherwise) generate $\Phi_n(z; N)$, which satisfy
   Ismail–Li's relation $\Phi_{Nk+j}(z; N) = z^j \Phi_k(z^N; 1)$ ($0 \le j < N$), together with
   corresponding parity-dependent factorizations for $\psi_{Nk+j}(z; N)$ and the sieved Jacobi
   polynomials $P_n(x; N)$ and $Q_n(x; N)$.
4. **Dunkl Eigenvalue Equation for the Sieved Jacobi CMV Laurent Polynomials (Section 5)**:
   * **Lemma 5.1**: In the unsieved case $N = 1$, $P_n(x; 1)$ and $Q_n(x; 1)$ coincide with the
     monic rescaled Jacobi polynomials $P_n^{(\alpha,\beta)}(x/2)$ and
     $P_n^{(\alpha+1,\beta+1)}(x/2)$, and $\psi_n(z; 1)$ is diagonalized by the first-order
     Cherednik–Dunkl operator
     $\mathcal{K} = z\partial_z + \frac{z((\alpha+\beta+1)z + \alpha - \beta)}{1 - z^2}(R_- - \mathcal{I})$
     with eigenvalue $\mu_{2m} = -m$, $\mu_{2m+1} = m + \alpha + \beta + 2$.
   * **Lemma 5.3**: Root-of-unity sum identities for $\sum_{l=0}^{N-1} \frac{q^{l(h+1)}}{q^l - z}$
     and its specializations over the primitive $N$-th roots of unity $q^l$ ($q = \exp(2\pi i / N)$).
   * **Theorem 5.4**: The cyclic-reflection Dunkl operator
     $L(N) = z\partial_z + \sum_{k=0}^{N-1} A_k(z; N)(R_k - \mathcal{I})$ ($R_k f(z) = f(q^k / z)$)
     diagonalizes $\psi_n(z; N)$ with eigenvalues $\lambda_{2n}(N) = -n$ and
     $\lambda_{2n-1}(N) = n + N(\alpha+\beta+1)$.
   * **Theorem 5.5**: Full integral self-adjointness $(L(N)f, g) = (f, L(N)g)$ of $L(N)$ on the
     unit circle with respect to the Hermitian inner product with weight
     $\rho(\theta; N) = (1 - \cos N\theta)^{\alpha+1/2}(1 + \cos N\theta)^{\beta+1/2}$ for
     $\alpha, \beta > 0$ and $N \ge 1$ (proved via reflection invariance of $\rho$, the
     reflection-adjoint coefficient identity $R_k A_k(z)^* = A_k(z) R_k$ for even and odd $N$, the
     formal adjoint relation $L(N)^\dagger \rho = \rho L(N)$ for all real $\alpha, \beta$, and
     integration by parts, together with the Laurent-polynomial specialization).
5. **Eigenvalue Equations for the Sieved Jacobi Polynomials on the Real Line (Section 6)**:
   * **Theorem 6.1**: The quadratic Dunkl operator $H(N) = L^2(N) - N(\alpha+\beta+1)L(N)$ and its
     conjugate $\tilde{H}(N) = (z - z^{-1})^{-1} H(N)(z - z^{-1})$ diagonalize $P_n(z + z^{-1}; N)$
     and $Q_n(z + z^{-1}; N)$ with eigenvalues $\Lambda_n(N) = n(n + N(\alpha+\beta+1))$ and
     $\Lambda_{n+1}(N)$.
   * **Theorem 6.2**: In the expansion of $H(N)$, all rotation terms $E_k(z; N)(T_k - \mathcal{I})$
     ($1 \le k < N$) vanish identically and $D_k(z; N) = z A_k'(z; N)$, yielding two equivalent
     second-order differential-reflection and differential-rotation representations on symmetric
     Laurent polynomials.
6. **The Sieved Ultraspherical Polynomials (Section 7)**:
   * **Corollary 7.1 & Corollary 7.2**: Specializing to $\alpha = \beta$ yields the symmetric
     three-term recurrences and explicit Dunkl-type eigenvalue equations for the sieved
     ultraspherical polynomials of the first and second kind.

---

## Module Structure

All declarations live inside `namespace Papers.arxiv_2507_03862` and are exported via
`Papers/arxiv_2507_03862.lean`:

| Module | Paper Section | Key Declarations |
|:--- |:--- |:--- |
| `Papers/arxiv_2507_03862/OpucCmv.lean` | Sections 2, 3.1, 3.2.1 | `reflNeg`, `shiftPlus`, `dunklDiffOp`, `bannaiItoOp`, `bannaiItoOp_const`, `polyRev`, `opucRecPhi`, `opucRecPhiStar`, `opucNormH`, `opucNormH_pos`, `polyRev_eq_circleStar`, `opucRecPhi_eq_opucPhi`, `opucNormH_mul_opucNormSq_zero`, `cmvPsi`, `cmvPsiFun`, `unitCircleInner_cmvPsi_self` |
| `Papers/arxiv_2507_03862/SzegoLaurent.lean` | Section 3.2.2 | `szegoP`, `szegoQ`, `szegoP_monic`, `szegoQ_monic`, `toSymLaurent_szegoP_succ`, `toSymLaurent_szegoQ`, `cmvPsi_odd_eq_szego`, `cmvPsi_even_eq_szego`, `szegoP_eq_cmvPsi`, `szegoQ_eq_cmvPsi`, `szegoP_three_term`, `szegoQ_three_term`, `szegoQ_christoffel`, `szegoQ_christoffel_short`, `szegoP_geronimus`, `szegoRealWeight_two_cos`, `laurentZDeriv`, `z_mul_deriv_laurentEval`, `z_sq_mul_deriv_deriv_laurentEval` |
| `Papers/arxiv_2507_03862/SievedJacobi.lean` | Section 4.1, 4.2 | `jacobiVerblunsky`, `sievedVerblunsky`, `sievedOpucPhi_eq`, `sievedJacobiPhi_eq`, `sievedJacobiWeight`, `sievedCmvPsiFun_k_even`, `sievedCmvPsiFun_k_odd_n_even`, `sievedCmvPsiFun_k_odd_n_odd`, `sievedCmvPsiFun_k_odd_N_even`, `sievedCmvPsiFun_k_odd_N_odd`, `errata_eq_4_7_counterexample`, `sievedJacobiP`, `sievedJacobiQ`, `sievedJacobiP_eq_sievedJacobiPsi`, `sievedJacobiQ_eq_sievedJacobiPsi` |
| `Papers/arxiv_2507_03862/UnsievedDunkl.lean` | Section 5 (Part 1, Lemma 5.1) | `monicJacobiScale`, `sievedJacobiQ_one_eq_sievedJacobiP_shift`, `sievedJacobiP_one_eq_monic_jacobiPoly`, `sievedJacobiQ_one_eq_monic_jacobiPoly`, `derivative_sievedJacobiP_one_succ`, `sievedJacobiP_one_ode`, `sievedJacobiP_one_z_ode`, `cherednikOpK`, `unsievedCmvEigenvalue`, `cherednikOpK_sievedJacobiPsiFun_one` |
| `Papers/arxiv_2507_03862/CmvEigenvalue.lean` | Section 5 (Part 2, Lemma 5.3, Theorem 5.4) | `reflOp`, `primRoot`, `isPrimitiveRoot_primRoot`, `primRoot_partial_fraction_sum`, `primRoot_sum_one`, `primRoot_sum_two`, `sievedDunklCoeffA`, `sievedDunklCoeffB`, `sievedDunklOpL`, `sievedCmvEigenvalue`, `sievedDunklOpL_form_plus`, `sievedDunklOpL_form_minus`, `sievedDunklOpL_sievedJacobiPsiFun`, `sievedDunklCoeffA_ultraspherical`, `sievedDunklCoeffB_ultraspherical` |
| `Papers/arxiv_2507_03862/CmvSelfAdjoint.lean` | Section 5 (Part 3, Theorem 5.5) | `sievedUnitCircleInner`, `sievedJacobiWeight_refl`, `hasDerivAt_sievedJacobiWeight`, `hasDerivAt_sievedJacobiWeight_of_pos`, `sievedDunklOpL_selfAdjoint_weight`, `sievedDunklCoeffA_refl_eq_star`, `star_sievedDunklCoeffA_refl`, `sievedDunklOpL_adjoint`, `sievedDunklOpL_adjoint_mul_weight`, `sievedUnitCircleInner_sievedDunklOpL`, `sievedUnitCircleInner_sievedDunklOpL_laurent` |
| `Papers/arxiv_2507_03862/RealLineEigenvalue.lean` | Section 6 (Theorems 6.1 & 6.2) | `sievedRealLineOpH`, `sievedQuadraticEigenvalue`, `sievedRealLineEigenvalue`, `sievedQuadraticEigenvalue_two_mul`, `sievedQuadraticEigenvalue_two_mul_sub_one`, `sievedRealLineOpH_sievedJacobiPsiFun`, `sievedPhi`, `sievedSecondKindOpH`, `sievedRealLineOpH_sievedJacobiP`, `sievedSecondKindOpH_sievedJacobiQ`, `sievedRealLineOpH_sievedJacobiP_and_Q`, `rotOp`, `sievedDunklCoeffA_add_period`, `sievedDunklCoeffB_add_refl_sub_eq_zero`, `sievedRealLineCoeffD_eq_z_mul_deriv`, `sievedRealLineCoeffE_eq_zero`, `sievedRealLineCoeffC_eq_of_B`, `sievedRealLineOpH_eq_refl`, `sievedRealLineOpH_eval_add_inv_eq_refl_and_rot` |
| `Papers/arxiv_2507_03862/SievedUltraspherical.lean` | Section 7 (Corollaries 7.1 & 7.2) | `sievedVerblunsky_ultraspherical_two_mul`, `sievedUltrasphericalP_three_term`, `szegoRecU_sievedUltraspherical_one`, `szegoRecU_sievedUltraspherical_mul`, `szegoRecU_sievedUltraspherical_mul_add_one`, `szegoRecU_sievedUltraspherical_other`, `sievedUltrasphericalOpH_sievedJacobiP`, `sievedUltrasphericalQ_three_term`, `szegoRecTildeU_sievedUltraspherical_mul`, `szegoRecTildeU_sievedUltraspherical_mul_sub_one`, `szegoRecTildeU_sievedUltraspherical_other`, `sievedUltrasphericalSecondOpH_eq_refl`, `sievedUltrasphericalSecondOpH_sievedJacobiQ` |

---

## Theorem & Equation Inventory

| Paper Item | Source Location | Lean Declaration | Module | Status |
|:--- |:--- |:--- |:--- |:--- |
| Dunkl & Bannai–Ito operators (Eqs. (2.1)–(2.4)) | `Sieved_Askey.tex:178-230` | `dunklDiffOp`, `bannaiItoOp`, `bannaiItoOp_const` | `OpucCmv` | Proved |
| OPUC, canonical `UnitCircle` bridge & CMV Laurent polynomials (Eqs. (3.1)–(3.8)) | `Sieved_Askey.tex:252-286` | `opucRecPhi`, `opucRecPhiStar`, `opucNormH_pos`, `polyRev_eq_circleStar`, `opucRecPhi_eq_opucPhi`, `opucNormH_mul_opucNormSq_zero`, `cmvPsi`, `unitCircleInner_cmvPsi_self` | `OpucCmv` | Proved |
| Szegő polynomials $P_n, Q_n$ & monicity (Eqs. (3.9)–(3.10), (3.13)) | `Sieved_Askey.tex:291-315` | `szegoP`, `szegoQ`, `toSymLaurent_szegoP_succ`, `toSymLaurent_szegoQ`, `szegoP_monic`, `szegoQ_monic` | `SzegoLaurent` | Proved |
| Szegő three-term recurrences (Eqs. (3.11)–(3.12), (3.14)–(3.15)) | `Sieved_Askey.tex:300-321` | `szegoP_three_term`, `szegoQ_three_term`, `szegoRecU`, `szegoRecB`, `szegoRecTildeU`, `szegoRecTildeB` | `SzegoLaurent` | Proved |
| Real-line Szegő weights (Eqs. (3.16)–(3.18)) | `Sieved_Askey.tex:322-335` | `szegoRealWeight`, `szegoSecondWeight`, `realLineInner`, `szegoRealWeight_two_cos` | `SzegoLaurent` | Proved |
| Double Christoffel & Geronimus transforms (Eqs. (3.19)–(3.21)) | `Sieved_Askey.tex:336-347` | `szegoQ_christoffel`, `szegoQ_christoffel_short`, `szegoP_geronimus` | `SzegoLaurent` | Proved |
| Inverse & forward CMV–Szegő maps (Eqs. (3.22)–(3.23)) | `Sieved_Askey.tex:348-358` | `cmvPsi_odd_eq_szego`, `cmvPsi_even_eq_szego`, `szegoP_eq_cmvPsi`, `szegoQ_eq_cmvPsi` | `SzegoLaurent` | Proved |
| Sieved Jacobi OPUC & Ismail–Li identity (Eqs. (4.1)–(4.5)) | `Sieved_Askey.tex:369-393` | `jacobiVerblunsky`, `sievedVerblunsky`, `sievedOpucPhi_eq`, `sievedJacobiPhi_eq` | `SievedJacobi` | Proved |
| Sieved CMV parity factorizations (Eqs. (4.6)–(4.10)) | `Sieved_Askey.tex:395-415` | `sievedCmvPsiFun_k_even`, `sievedCmvPsiFun_k_odd_n_even`, `sievedCmvPsiFun_k_odd_n_odd`, `sievedCmvPsiFun_k_odd_N_even`, `sievedCmvPsiFun_k_odd_N_odd` | `SievedJacobi` | Proved (see [Formalization Notes](#formalization-notes) §1) |
| Sieved Jacobi OPRL $P_n(x; N), Q_n(x; N)$ (Eqs. (4.11)–(4.12)) | `Sieved_Askey.tex:417-424` | `sievedJacobiP`, `sievedJacobiQ`, `sievedJacobiP_eq_sievedJacobiPsi`, `sievedJacobiQ_eq_sievedJacobiPsi` | `SievedJacobi` | Proved |
| Unsieved Jacobi identification & ODE (Eqs. (5.6)–(5.7)) | `Sieved_Askey.tex:457-470` | `sievedJacobiP_one_eq_monic_jacobiPoly`, `sievedJacobiQ_one_eq_monic_jacobiPoly`, `derivative_sievedJacobiP_one_succ`, `sievedJacobiP_one_ode`, `sievedJacobiP_one_z_ode` | `UnsievedDunkl` | Proved |
| **Lemma 5.1** (Eqs. (5.3)–(5.5)) | `Sieved_Askey.tex:440-454` | `cherednikOpK_sievedJacobiPsiFun_one` | `UnsievedDunkl` | Proved |
| **Lemma 5.3** (Eqs. (5.8)–(5.9), (5.12)) | `Sieved_Askey.tex:477-502` | `primRoot_partial_fraction_sum`, `primRoot_sum_one`, `primRoot_sum_two` | `CmvEigenvalue` | Proved |
| **Theorem 5.4** (Eqs. (5.13)–(5.27)) | `Sieved_Askey.tex:505-581` | `sievedDunklOpL_sievedJacobiPsiFun`, `sievedDunklOpL_form_plus`, `sievedDunklOpL_form_minus` | `CmvEigenvalue` | Proved |
| **Theorem 5.5** (Eqs. (5.28)–(5.37)) | `Sieved_Askey.tex:583-630` | `sievedUnitCircleInner`, `sievedDunklCoeffA_refl_eq_star`, `sievedDunklOpL_selfAdjoint_weight`, `sievedDunklOpL_adjoint_mul_weight`, `sievedUnitCircleInner_sievedDunklOpL`, `sievedUnitCircleInner_sievedDunklOpL_laurent` | `CmvSelfAdjoint` | Proved (see [Formalization Notes](#formalization-notes) §2) |
| Ultraspherical Dunkl coefficients (Eqs. (5.38)–(5.39)) | `Sieved_Askey.tex:633-640` | `sievedDunklCoeffA_ultraspherical`, `sievedDunklCoeffB_ultraspherical` | `CmvEigenvalue` | Proved |
| Quadratic Dunkl operator $H(N)$ on $\psi_n(z; N)$ (Eqs. (6.1)–(6.5)) | `Sieved_Askey.tex:670-689` | `sievedRealLineOpH`, `sievedQuadraticEigenvalue_two_mul`, `sievedQuadraticEigenvalue_two_mul_sub_one`, `sievedRealLineOpH_sievedJacobiPsiFun` | `RealLineEigenvalue` | Proved |
| **Theorem 6.1** (Eqs. (6.6)–(6.9)) | `Sieved_Askey.tex:690-714` | `sievedRealLineOpH_sievedJacobiP`, `sievedSecondKindOpH_sievedJacobiQ`, `sievedRealLineOpH_sievedJacobiP_and_Q` | `RealLineEigenvalue` | Proved |
| **Theorem 6.2** (Eqs. (6.10)–(6.21)) | `Sieved_Askey.tex:715-779` | `sievedRealLineCoeffE_eq_zero`, `sievedDunklCoeffB_add_refl_sub_eq_zero`, `sievedRealLineCoeffD_eq_z_mul_deriv`, `sievedRealLineOpH_eq_refl`, `sievedRealLineOpH_eval_add_inv_eq_refl_and_rot` | `RealLineEigenvalue` | Proved |
| Sieved ultraspherical first-kind recurrence (Eqs. (7.1)–(7.2)) | `Sieved_Askey.tex:795-808` | `sievedUltrasphericalP_three_term`, `szegoRecU_sievedUltraspherical_one`, `szegoRecU_sievedUltraspherical_mul`, `szegoRecU_sievedUltraspherical_mul_add_one`, `szegoRecU_sievedUltraspherical_other` | `SievedUltraspherical` | Proved |
| **Corollary 7.1** (Eqs. (7.3)–(7.6)) | `Sieved_Askey.tex:810-843` | `sievedUltrasphericalOpH_sievedJacobiP` | `SievedUltraspherical` | Proved |
| Sieved ultraspherical second-kind recurrence (Eq. (7.7)) | `Sieved_Askey.tex:845-855` | `sievedUltrasphericalQ_three_term`, `szegoRecTildeU_sievedUltraspherical_mul`, `szegoRecTildeU_sievedUltraspherical_mul_sub_one`, `szegoRecTildeU_sievedUltraspherical_other` | `SievedUltraspherical` | Proved |
| **Corollary 7.2** (Eqs. (7.8)–(7.12)) | `Sieved_Askey.tex:856-891` | `sievedUltrasphericalSecondOpH_eq_refl`, `sievedUltrasphericalSecondOpH_sievedJacobiQ` | `SievedUltraspherical` | Proved |
