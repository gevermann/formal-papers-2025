# Formalization of `arXiv:2501.10228`

Lean 4 (`v4.36.0`) formalization of Diego Polimeni and Raphael Seidel, *End-to-end compilable implementation of quantum elliptic curve logarithm in Qrisp* (`arXiv:2501.10228`), built on canonical `Mathlib`, `TauCeti`, and `CslibFrontier` carriers and proved unconditionally under standard Lean axioms.

## Source & Attribution

- **Title**: *End-to-end compilable implementation of quantum elliptic curve logarithm in Qrisp*
- **Author(s)**: Diego Polimeni, Raphael Seidel
- **Copyright**: Copyright © 2025 Diego Polimeni, Raphael Seidel (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2501.10228 (`arXiv:2501.10228`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This package formalizes all mathematical definitions, algebraic derivations, quantum-state analyses, and concrete elliptic-curve instances in `main.tex` (`arXiv:2501.10228`):

- **Section 2 (Elliptic curve arithmetic, `main.tex:210-274`)**: short Weierstrass curves $E: y^2 = x^3 + ax + b$ over fields of characteristic different from $2$ and $3$, the non-singularity criterion $4a^3 + 27b^2 \neq 0$, $x$-axis symmetry, complete affine secant/tangent/vertical-line addition and doubling formulae (Eqs. (1)–(4)), double-contact tangent case, scalar multiplication laws (Eqs. (5a)–(5c)), and cyclic subgroup order.
- **Section 3 (Shor's algorithm for ECDLP, `main.tex:275-340`)**: existence and uniqueness of the discrete logarithm $l \in \{1, \dots, r\}$, the doubly periodic function $f(x_1, x_2) = x_1 G - x_2 P = (x_1 - x_2 l) G$ (Eqs. (6)–(7)), two-register quantum Fourier transform $F_r \otimes F_r$, reversible additive oracle and its two-step controlled scalar-multiplication-addition factorization (`main.tex:194-200`), exact intermediate and final quantum states and amplitudes (Eqs. (8)–(12)), constructive and destructive interference, uniform joint and marginal measurement distributions, ancilla-initialization invariance for arbitrary $P_0 \in E(\mathbb{F}_p)$, and exact classical recovery probabilities ($\varphi(r)/r$ for arbitrary order $r$, and $1 - 1/r$ precisely when $r$ is prime).
- **Concrete curves (`main.tex:148, 163-184, 342, 363-364`)**: non-singularity of the Figure 1 real curve $y^2 = x^3 - 5x + 6$, and full verification of the Section 4 benchmark curve $E(\mathbb{F}_7): y^2 = x^3 + 5x + 4$ ($|E(\mathbb{F}_7)| = 10$, generator $G = (3, 2)$ of order $10$, target $P = (0, 2) = 6G$, all four ancilla initializations $P_0 \in \{(2,6),(4,2),(0,5),(5,0)\}$, and prime-order subgroup generator $G' = (2, 6) = 2G$ of order $5$ with $P = 3G'$).

The Python/Qrisp implementation snippet (`main.tex:153-207`) and empirical Qrisp compilation resource benchmarks in Section 4 (`main.tex:342-371`, qubit counts, T-gate counts, CX-gate counts, and T-depth for Kaliski's algorithm, EC addition, controlled EC addition, and Shor's algorithm) are empirical software compilation measurements rather than mathematical theorems, and are not asserted as formal theorems.

## Modules & Main Results

All declarations live in `namespace Papers.arxiv_2501_10228` and are re-exported by [Papers/arxiv_2501_10228.lean](Papers/arxiv_2501_10228/).

### 1. [EllipticArithmetic.lean](Papers/arxiv_2501_10228/EllipticArithmetic.lean)

Reuses `WeierstrassCurve.shortCurve` (`TauCeti`), `WeierstrassCurve.Affine.Point` (`Mathlib`), and `WeierstrassCurve.Affine.natCard_point_eq_one_add_equation` / decidability (`CslibFrontier`).

- `shortWeierstrass`, `shortWeierstrass_equation_iff`, `shortWeierstrass_isElliptic_iff` — Eq. (1) (`\label{weierstrass}`, `main.tex:214-218`)
- `shortWeierstrass_equation_neg_iff`, `shortWeierstrass_neg_some`, `shortWeierstrass_pointEquiv` — symmetry and Eq. (2) (`main.tex:218-225`)
- `shortWeierstrass_slope_of_X_ne`, `shortWeierstrass_addX`, `shortWeierstrass_negAddY`, `shortWeierstrass_addY`, `shortWeierstrass_add_of_X_ne`, `shortWeierstrass_line_intersection_of_X_ne` — secant addition Eqs. (3)–(4) (`\label{coord}`, `main.tex:229, 238-253`)
- `shortWeierstrass_add_of_double_contact`, `shortWeierstrass_add_of_X_eq_Y_ne`, `shortWeierstrass_slope_of_eq_Y_ne`, `shortWeierstrass_add_self_of_Y_ne`, `shortWeierstrass_add_self_of_Y_eq_zero` — special geometric and algebraic cases (`main.tex:232-236, 255-256`)
- `ec_zsmul_laws`, `ec_addOrderOf_spec` — scalar multiplication Eqs. (5a)–(5c) and point order (`main.tex:258-274`)
- `fig1Curve_isElliptic`, `instIsEllipticBenchmarkCurve`, `benchmarkG_multiples`, `benchmarkG_addOrderOf`, `benchmarkCurve_card`, `benchmark_dlog_eq_six`, `benchmarkPrimeG_spec` — Figure 1 and Section 4 concrete curves (`main.tex:148, 163-184, 342, 363-364`)

### 2. [ShorECDLP.lean](Papers/arxiv_2501_10228/ShorECDLP.lean)

Reuses `Cslib.Quantum.{qft, ket, onFirst, unitaryEquiv, measure, condState}` and `Cslib.Probability.PMF.uniformOfFinset` (`CslibFrontier`), together with `ZMod.stdAddChar` and `AddChar.sum_mulShift` (`Mathlib`).

- `existsUnique_dlog_Icc`, `existsUnique_dlog_zmod`, `dlogZMod` — discrete logarithm uniqueness (`main.tex:276-277`)
- `dlogFunInt_eq_sub_mul`, `dlogFunInt_periodic`, `dlogFun_eq_sub_mul`, `dlogFun_periodic`, `dlogFun_eq_nsmul_iff` — Eqs. (6)–(7) and fiber characterization (`main.tex:288, 294, 330`)
- `qft2`, `addOracle2`, `ctrlMultAdd₁`, `ctrlMultSub₂`, `addOracle2_dlogFun_eq_mul` — two-register QFT and two-step controlled arithmetic oracle decomposition (`main.tex:194-200`)
- `shorSuperposState_eq_sum`, `shorOracleState_eq_sum`, `shorFinalState_eq_sum`, `shorFinalState_apply`, `shorFinalState_dlogFun_apply_eq_sum_x2`, `shorFinalState_dlogFun_apply_eq_sum_x2_exp`, `shorFinalState_dlogFun_apply_eval`, `norm_shorFinalState_dlogFun_apply_sq` — Eqs. (8)–(12) and interference analysis (`main.tex:301-338`)
- `shorJointOutcome_eq_uniformOfFinset`, `shorRegisterOutcome_apply`, `shorRegisterOutcome_eq_uniformOfFinset`, `shorRegisterOutcome_indep_ancilla` — uniform measurement distributions and ancilla-shift invariance (`main.tex:177, 339, 342`)
- `recoverDlog_of_isUnit`, `shorRegisterOutcome_recover_isUnit`, `shorRegisterOutcome_recover_isUnit_toReal`, `shorRegisterOutcome_nonzero_fst`, `shorRegisterOutcome_recover_prime`, `totient_div_eq_one_sub_inv_iff_prime`, `card_supported_y2_eq`, `shorRegisterOutcome_add_sign` — classical post-processing and recovery probabilities (`main.tex:196-200, 339`)

### 3. [BenchmarkAndNotes.lean](Papers/arxiv_2501_10228/BenchmarkAndNotes.lean)

- `ecdlp_shor_end_to_end`, `ecdlp_shor_prime_order` — end-to-end Shor ECDLP theorems specialized to nonsingular short Weierstrass curves over $\mathbb{F}_p$ ($p > 3$ prime)
- `benchmark_ecdlp_witness`, `prime_order_ecdlp_witness` — non-degenerate intended-domain witnesses on $E(\mathbb{F}_7)$ for both composite order $r = 10$ (with ancilla invariance across all four $P_0$ values) and prime order $r = 5$
- `counterexample_composite_order_recovery_prob`, `counterexample_y2_cardinality_and_zero`, `counterexample_phase_nonzero_argument` — compiling counterexamples supporting the formalization notes below

## Formalization Notes

1. **Primality hypothesis for $l = -y_2 y_1^{-1} \bmod r$ and success probability $1 - 1/r$ (`main.tex:339`, `arXiv:2501.10228`)**: Section 3 states that after measuring $(y_1, y_2)$, the discrete logarithm is retrieved via $l = -y_2 y_1^{-1} \bmod r$ whenever $y_1 \neq 0$, giving recovery probability $1 - 1/r$. Over $\mathbb{Z}/r\mathbb{Z}$, a residue $y_1$ admits a multiplicative inverse modulo $r$ if and only if $\gcd(y_1, r) = 1$, which occurs with exact probability $\varphi(r)/r$ (`Papers.arxiv_2501_10228.shorRegisterOutcome_recover_isUnit_toReal`). For $r > 1$, $\varphi(r)/r = 1 - 1/r$ holds if and only if $r$ is prime (`Papers.arxiv_2501_10228.totient_div_eq_one_sub_inv_iff_prime`), which is the repaired sharp statement formalized in `Papers.arxiv_2501_10228.shorRegisterOutcome_recover_prime` and `Papers.arxiv_2501_10228.ecdlp_shor_prime_order`. When $r$ is composite—including the paper's own benchmark instance $E(\mathbb{F}_7)$ with $G = (3, 2)$ ($r = 10$) and $P = (0, 2)$ ($l = 6$)—direct modular inversion succeeds with probability $\varphi(10)/10 = 2/5 < 9/10 = 1 - 1/10$, and the positive-probability outcome $(y_1, y_2) = (2, 8)$ has $y_1 \neq 0$ yet $y_1 \notin (\mathbb{Z}/10\mathbb{Z})^\times$ and admits two distinct solutions $l' \in \{1, 6\}$ to $y_2 + l' y_1 \equiv 0 \pmod{10}$ (verified by `Papers.arxiv_2501_10228.counterexample_composite_order_recovery_prob`).
2. **Range of $y_2$ and the condition $y_2 = 0$ (`main.tex:339`, `arXiv:2501.10228`)**: Section 3 remarks that "both $y_2$ and $k$ take $r$ different values" and that $r$ of the $r^2$ outcomes have $y_2 = 0$ and $y_1 = 0$. In general, $y_1$ and $k$ each range independently over all $r$ residues in $\mathbb{Z}/r\mathbb{Z}$ (giving $r^2$ uniform outcomes), while $y_2 \equiv -l y_1 \pmod r$ takes exactly $r / \gcd(r, l)$ distinct values (`Papers.arxiv_2501_10228.card_supported_y2_eq`). On the benchmark curve ($r = 10, l = 6$), $y_2$ takes only $5$ distinct values and $(y_1, y_2) = (5, 0)$ lies in the measurement support with $y_2 = 0$ and $y_1 \neq 0$ (verified by `Papers.arxiv_2501_10228.counterexample_y2_cardinality_and_zero`).
3. **Residual phase factor under constructive interference (`main.tex:337`, `arXiv:2501.10228`)**: Section 3 notes that when $y_2 + l y_1 \equiv 0 \pmod r$, "the exponential has zero argument, hence it will contribute to the sum." Strictly, the $x_2$-dependent term in Eq. (12) vanishes modulo $r$, leaving the complex amplitude $r^{-1} e^{2\pi i k y_1 / r}$ (`Papers.arxiv_2501_10228.shorFinalState_dlogFun_apply_eval`). When $k y_1 \not\equiv 0 \pmod r$, this phase factor is nontrivial ($e^{2\pi i k y_1 / r} \neq 1$), while the resulting measurement probability $|r^{-1} e^{2\pi i k y_1 / r}|^2 = 1/r^2$ is unaffected (verified by `Papers.arxiv_2501_10228.counterexample_phase_nonzero_argument`).
4. **Sign convention in the Qrisp code listing (`main.tex:198-200`, `arXiv:2501.10228`)**: In Section 1, the comment `# ecp = P0 + x1*G - x2*P` precedes `qECarithm.ctrl_ell_mult_add(P, ecp, x2, curve)`. Both sign conventions are formalized: $f(x_1, x_2) = x_1 G - x_2 P$ (yielding $y_2 + l y_1 \equiv 0 \pmod r$, matching Section 3) and $f^+(x_1, x_2) = x_1 G + x_2 P$ (yielding $y_2 - l y_1 \equiv 0 \pmod r$, `Papers.arxiv_2501_10228.shorRegisterOutcome_add_sign`).
