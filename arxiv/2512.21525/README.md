# Enhancing Distributed Authorization With Lagrange Interpolation And Attribute-Based Encryption

Lean 4 (`v4.36.0`) formalization of *Enhancing Distributed Authorization With Lagrange Interpolation
And Attribute-Based Encryption* by Keshav Sinha, Sumitra, Richa Kumari, Akashdeep Bhardwaj, and
Shawon Rahman (`arXiv:2512.21525`, DOI `10.5121/ijcnc.2025.17608`).

## Source & Attribution

- **Title**: *Enhancing Distributed Authorization With Lagrange Interpolation And Attribute-Based Encryption*
- **Author(s)**: Keshav Sinha, Sumitra, Richa Kumari, Akashdeep Bhardwaj, Shawon Rahman
- **Copyright**: Copyright © 2025 Keshav Sinha, Sumitra, Richa Kumari, Akashdeep Bhardwaj, Shawon Rahman (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2512.21525 (`arXiv:2512.21525`); DOI: https://doi.org/10.5121/ijcnc.2025.17608
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview and Mathematical Scope

This formalization covers all mathematical definitions, equations, worked examples, algorithmic
complexity bounds, storage overhead comparisons, and security theorems (Section 3, Table 1, Table 2,
Section 4 LCG parameters, Table 5, and Section 4.2.3 Theorems 1–3) in the source paper
(`arXiv:2512.21525`), built on canonical upstream declarations from `Mathlib`, `Cslib`, and
`CslibFrontier` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). Empirical
benchmark timings and throughput measurements (Section 4.1, Tables 3–4, Figures 4–6) are
experimental measurements rather than mathematical theorems and are out of scope.

In addition to faithfully proving the valid results of the paper (Algorithm 2 decryption
correctness, Shamir `(k, n)` threshold reconstruction and perfect information-theoretic privacy,
Theorem 2 including exact guessing probability `P_i = 1 / p`, Table 1, Table 2, and Table 5), the
formalization proves:

- A **disproof of Theorem 1** on the paper's actual Algorithm 2 encryption scheme (which is
  deterministic and therefore unconditionally fails IND-CPA with advantage `1` against a 2-query PPT
  adversary, regardless of the decisional `q`-parallel BDHE assumption; see
  `## Theorem 1 Disproof Summary` and `## Formalization Notes`).
- A **counterexample and sharp architectural repair for Theorem 3**: on a single shared quadratic
  polynomial (Algorithm 1 / Table 1), any 3 colluding receivers reconstruct the secret key without
  the Organization Server or Data Owner; assigning each receiver an independent quadratic polynomial
  over the multi-role access structure `server ∧ owner ∧ ∃ u, receiver u` achieves full
  information-theoretic collusion resistance against arbitrarily many colluding receivers.
- **Sharp domain conditions and calculation witnesses** for Eq. 6, Eq. 8, Section 3.4 `l₀(x)`, and
  Section 4's LCG stream `N2` (see `## Formalization Notes`).

## Theorem 1 Disproof Summary

- **Theorem 1: Resilience Ensured by the Assumption of Decisional q-Parallel BDHE** (Section 4.2.3, Theorem 1, `arXiv:2512.21525`): disproved on the paper's specified Algorithm 2 encryption scheme (`LCG` + `XOR` + bit-by-bit `InvolutionCipher`) by `Papers.arxiv_2512_21525.theorem1_algorithm2_not_indcpa` (with quantitative 2-query PPT advantage `1` in `Papers.arxiv_2512_21525.theorem1_algorithm2_cpa_advantage_one`, concrete Section 4 `N1` witness `Papers.arxiv_2512_21525.theorem1_section4_n1_witness`, and single-query bit-equality leakage in `Papers.arxiv_2512_21525.theorem1_involutionCipher_bit_equality_leakage`), proved strictly under standard Lean axioms via `Cslib.Crypto.SymmetricCipher.not_indcpa_of_deterministic` (see `## Formalization Notes`). Downstream results not formalized (depend on refuted Theorem 1): None (Theorems 2 and 3 are logically independent and formalized in full).

## Module Map

All declarations reside in `namespace Papers.arxiv_2512_21525` and are re-exported by
`Papers/arxiv_2512_21525.lean`:

| Module | Source Sections | Key Declarations |
| :--- | :--- | :--- |
| `Papers/arxiv_2512_21525/InvolutionCipher.lean` | §§3.1.1, 3.2, Alg. 2, Eqs. 1–7, §4 LCG | `involutionMap_involutive_on_Icc`, `involutionMap_counterexample_1_2_4`, `involutionMap_involutive_fail_even`, `oddInvolutionMap_involutive`, `fileKey_injective`, `decryptData_encryptData`, `section4_n2_degenerate` |
| `Papers/arxiv_2512_21525/ShamirLagrange.lean` | §§3.3–3.4, Alg. 1, Eqs. 8–20, Table 1 | `shamirParams`, `shamir_reconstruct_of_card_ge`, `shamir_degree_k_plus_one_nonunique`, `quadLagrangeBasis_eq_mathlib_basis`, `parabolicPoly_reconstruct_eq`, `table1_evaluations`, `example_lagrange_basis_eq`, `example_reconstruction_eq`, `printed_l0_sign_error` |
| `Papers/arxiv_2512_21525/SecurityAnalysis.lean` | §4.2.3 (Theorems 1–3) | `algorithm2SymmetricCipher`, `theorem1_algorithm2_cpa_advantage_one`, `theorem1_algorithm2_not_indcpa`, `theorem2_parabolic_sufficiency`, `theorem2_threshold_secrecy`, `theorem2_guessing_probability_uniform`, `theorem3_single_parabola_collusion_attack`, `theorem3_table1_collusion_attack`, `perUserParabolicScheme`, `theorem3_per_user_collusion_resistance` |
| `Papers/arxiv_2512_21525/ComplexityOverhead.lean` | §3.4 Table 2, §4.2.2 Table 5 | `encryptDataSteps_isBigO`, `shamirShareSteps_isBigO`, `interpolationSteps_isBigO`, `multipartyKeyGenSteps_isBigO`, `userStorage_proposed_lt_dacMacs`, `serverStorage_dacMacs_eq_three_mul_proposed` |

## Upstream Reuse

The formalization directly builds on canonical upstream libraries:

- **`Cslib.Crypto.Protocols.SecretSharing.Shamir`** and **`Cslib.Crypto.Protocols.SecretSharing.Defs`**:
  `Shamir.Params`, `Shamir.share`, `Shamir.reconstruct`, `Shamir.scheme`,
  `Shamir.reconstruct_view_eq_secret`.
- **`CslibFrontier.Crypto.Protocols.SecretSharing`**:
  `AccessStructure`, `AccessScheme`, `shamirUniformAccessScheme`, `shamirUniform_viewDist_eq`,
  `shamirUniform_mutualInfo_eq_zero`, `Shamir.interpCoeffs`, `Shamir.share_interpCoeffs`,
  `AccessScheme.perfectlyCorrect`, `AccessScheme.perfectlyPrivate`,
  `AccessScheme.mutualInfo_view_eq_zero`.
- **`CslibFrontier.Crypto.Computational.Encryption.Authenticated`**:
  `SymmetricCipher`, `SymmetricCipher.detCPAAdversary`,
  `SymmetricCipher.advantage_cpaGame_detCPAAdversary`,
  `SymmetricCipher.not_indcpa_of_deterministic`.
- **`Mathlib.LinearAlgebra.Lagrange`** and **`Mathlib.Analysis.Asymptotics.Defs`**:
  `Lagrange.basis`, `Lagrange.interpolate`, `Lagrange.eq_interpolate`, `Asymptotics.IsBigO`.

## Formalization Notes

1. **Eq. 6 involution domain condition (Section 3.2, Eqs. 5–6, `arXiv:2512.21525`)**:
   Eqs. 5–6 state that $f(x) = (a - x^{1/n})^n$ satisfies $f(f(x)) = x$ for $a, x \in I^+$. Under
   the principal real $n$-th root, this identity holds sharply on the interval $0 \le x \le a^n$
   (`involutionMap_involutive_on_Icc`), which in particular includes bit inputs $x \in \{0, 1\}$ for
   any $a \ge 1$ and $n > 0$ (`involutionMap_involutive_bit`) and holds globally on $\mathbb{R}$
   when $n = 1$ (`involutionMap_one_involutive`) or under the signed odd root for odd $n = 2k + 1$
   (`oddInvolutionMap_involutive`). For any positive $a > 0$, even positive integer $n = 2(k+1)$,
   and $x > a^n$, the sign of $a - x^{1/n}$ is lost under the even power, yielding
   $f(f(x)) < x$ (`involutionMap_involutive_fail_even`); concretely for $a = 1, n = 2, x = 4 \in
   \mathbb{Z}^+$, $f(4) = 1$ and $f(f(4)) = 0 \neq 4$ (`involutionMap_counterexample_1_2_4`).

2. **Eq. 8 polynomial degree (Section 3.3.1, Eq. 8, `arXiv:2512.21525`)**:
   The display equation prints $f(x) = a_0 + a_1 x + \cdots + a_{k-1} x^{k+1}$ with exponent
   $k + 1$ instead of $k - 1$. Standard $(k, n)$ Shamir secret sharing (and the paper's own
   $k = 3$ parabolic equation Eq. 9) uses degree $k - 1$. Theorem
   `shamir_degree_k_plus_one_nonunique` verifies that permitting degree up to $k + 1$ allows
   distinct secrets $a_0 \neq a_0'$ to produce identical shares at all $k$ evaluation points.

3. **Eqs. 11 and 16 Lagrange product index and Section 3.4 `l₀(x)` sign (Sections 3.3.2 and 3.4, Eqs. 11 and 16, `arXiv:2512.21525`)**:
   Eqs. 11 and 16 print the product index as $0 < m \le k$ (omitting $m = 0$, although the
   expanded form in Eq. 16 includes $x_0$ and prints $x - x_{j-1}$ for $x - x_{j+1}$). In the
   worked example at $(2, 4, 5)$, the text prints $l_0(x) = (-x^2 - 9x - 20)/6$ (Section 3.4)
   instead of $(x^2 - 9x + 20)/6$ (dropping the sign cancellation $(-2)(-3) = +6$). Theorem
   `printed_l0_sign_error` verifies that the printed $l_0$ evaluates to $-7 \neq 1$ at $x_0 = 2$
   and yields constant term $-35138/3 \neq 1234$ when substituted into the Section 3.4
   reconstruction formula, whereas the exact Lagrange basis polynomials (`example_lagrange_basis_eq`)
   reconstruct $F(X) = 94 X^2 + 166 X + 1234$ and $F(0) = 1234$ (`example_reconstruction_eq`).

4. **Section 4 LCG parameter `N2` (Section 4, `arXiv:2512.21525`)**:
   The second Section 4 LCG `N2 = (X₀ = 9123, a = 1324, c = 2234, m = 432)` has even multiplier,
   increment, and modulus, so every state $(a x + c) \bmod m$ is even and `N2` produces the
   all-`false` bitstream; consequently `N1 ⊕ N2 = N1` (`section4_n2_degenerate`).

5. **Theorem 1 — CPA security claim vs. deterministic Algorithm 2 (Section 4.2.3, Theorem 1, `arXiv:2512.21525`)**:
   Theorem 1 asserts chosen-plaintext confidentiality via a decisional $q$-parallel BDHE simulator,
   but the paper specifies neither a bilinear pairing nor a CP-ABE ciphertext construction; the only
   encryption algorithm specified is Algorithm 2 (`EncryptData`), which Section 3.2 explicitly
   characterizes as deterministic. Formalizing Algorithm 2 as `algorithm2SymmetricCipher :
   Cslib.Crypto.SymmetricCipher`, `theorem1_algorithm2_cpa_advantage_one` and
   `theorem1_algorithm2_not_indcpa` prove unconditionally that no deterministic symmetric cipher
   (and in particular Algorithm 2) can satisfy `INDCPA`, as the 2-query PPT distinguisher
   `detCPAAdversary` achieves advantage `1`.

6. **Theorem 3 — Collusion resistance on single vs. per-user parabolas (Section 4.2.3, Theorem 3, `arXiv:2512.21525`)**:
   In the literal single-parabola key distribution of Algorithm 1 and Table 1, every participant
   holds a point on the same quadratic polynomial $F(X) = a_0 + a_1 X + a_2 X^2$. Consequently,
   whenever at least 3 receivers are distinct from the Organization Server and Data Owner, any 3
   colluding receivers reconstruct $a_0$ without either the Server or the Owner
   (`theorem3_single_parabola_collusion_attack`, concretely witnessed on Table 1's shares
   $D_0 = (1, 1494), D_2 = (3, 2578), D_5 = (6, 5614)$ in `theorem3_table1_collusion_attack`).
   Assigning each user $u$ an independent uniformly randomized quadratic polynomial $F_u(X) = a_0 +
   r_{u,1} X + r_{u,2} X^2$ with shares distributed to the Organization Server ($X = 1$), Data Owner
   ($X = 2$), and Receiver $u$ ($X = 3$) defines a genuine `AccessScheme`
   (`perUserParabolicScheme`) over `authAccessStructure User` that satisfies exact correctness and
   full information-theoretic collusion resistance (`theorem3_per_user_collusion_resistance`),
   leaving zero mutual information even when all receivers collude together with the Server alone or
   with the Owner alone.
