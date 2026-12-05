# Counting Matrices in $\mathrm{SL}_3(\mathbb{Z})$ with Fixed Completely Split Character Polynomial

Lean 4 formalization of Igor Rivin, *Counting Matrices in $\mathrm{SL}_3(\mathbb{Z})$ with Fixed Completely Split Character Polynomial: Preliminary Upper Bounds* (`arXiv:2507.15129v1` / `arXiv:2507.15129`).

**Scope summary**:
- **Positive theorems formalized**: Every structural reduction, determinant/characteristic-polynomial identity, parameter-counting identity, polynomial lower bound, conjugation formula, and height-norm comparison in `main.tex` is formalized in `namespace Papers.arxiv_2507_15129`: Lemma 2.1 (`lem:triangular-mixed`), the Section 3.1 unipotent upper-triangular normal form and Remark 5.2 nilpotent-index criterion, Lemma 6.1 (`lem:block-det`), the general-dimension upper-block normal form of Sections 6.1 and 9, the Section 6.2 parameter identity $\binom{a}{2} + ab + \binom{b}{2} = \binom{a+b}{2}$, the $H^{\binom{n}{2}}$ lower bound of Theorem 6.3 (`thm:unipotent-upper`), the combinatorial block-sum identity of Lemma 7.1 (`lem:free-entries-jordan`), Section 8 entrywise $\ell^p$ and Frobenius height norm equivalences, Appendix A explicit conjugation formulas, and Appendix B exact crude box counts $(2K + 1)^{\binom{a+b}{2}}$.
- **Refuted upper bounds and repaired local lemmas**: For every $n \ge 2$ and every polynomial $p(x) = (x - 1)^a (x + 1)^b$ with $a + b = n$ and $b$ even, we prove the quantitative lower bound $N_p(H) \ge \frac{1}{48} H^{\binom{n}{2}} \log H$ for all $H \ge 3$ (`Papers.arxiv_2507_15129.splitTwoEigen_count_lower_bound_log`, reflecting the logarithmic factor phenomenon of Habegger–Ostafe–Shparlinski discussed in Section 1 of the preprint). Consequently, the pure-power $O\bigl(H^{\binom{n}{2}}\bigr)$ upper bounds (`thm:main`, `prop:mixed-bound`, `prop:unipotent-bound`, `thm:general-upper`, the upper bound of `thm:unipotent-upper`, the Section 7 Corollary, and `prop:crude-vs-reduced`), together with the bounded-height Hermite normal form and stabilizer finiteness statements (`lem:bounded-hermite` and `lem:stabilizer-finite`), are false for all $n \ge 2$ and are refuted under standard Lean axioms (see `## Refuted Key Results` and `## Formalization Notes` below). Local polynomial-degree and height-inequality lemmas (`lem:poly-mixed`, `lem:height-ineq-mixed`, `lem:poly-unip`, `lem:height-unip`, `lem:free-entries-jordan`, and Appendix A degree/display statements) are paired with both compiled counterexamples and sharp repaired theorems.

## Formalization Notes

### Source Statement Notes for `arXiv:2507.15129`

- **Paper**: Igor Rivin, *Counting Matrices in $\mathrm{SL}_3(\mathbb{Z})$ with Fixed Completely Split Character Polynomial: Preliminary Upper Bounds*, `arXiv:2507.15129v1` (`arXiv:2507.15129`, https://arxiv.org/abs/2507.15129).
- **Axiom footprint**: Every refutation, non-vacuity producer, positive theorem, and repaired lemma in `Papers.arxiv_2507_15129` depends only on standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

The source preprint (which notes on its title page that it was drafted with AI assistance and describes its upper bounds as preliminary) establishes sound integral triangularization and upper-block normal forms across Sections 2, 3, 6, 8, and 9, together with exact parameter identities and the polynomial lower bound $N_{(x-1)^n}(H) \ge H^{\binom{n}{2}}$. At the same time, several polynomial-degree lemmas, conjugator height bounds, stabilizer finiteness statements, and pure-power $O\bigl(H^{\binom{n}{2}}\bigr)$ upper bounds do not hold as stated: whenever an eigenvalue $\pm 1$ has multiplicity at least $2$ (which occurs for every $n \ge 2$ when $a + b = n$ and $b$ is even), rank-$1$ nilpotent perturbations over coprime integer pairs produce an additional $\log H$ factor, matching the phenomenon observed by Habegger–Ostafe–Shparlinski that the preprint discusses in Section 1.

---

### 1. Repairable Local Degree, Height, and Parameter Statements

### 1.1 Lemma 2.2 (`lem:poly-mixed`, `main.tex:127-134`) and Appendix A (`main.tex:507`, `arXiv:2507.15129v1`)
- **Source statement**: Lemma 2.2 states that the entries of $B = L(u_{21}, u_{31}, u_{32}) T(a, b, c) L(u_{21}, u_{31}, u_{32})^{-1}$ are polynomials in $(a, b, c, u_{21}, u_{31}, u_{32})$ of total degree at most $2$; the parenthetical remark in Appendix A (`main.tex:507`) states that the entries have total degree at most $3$.
- **Discrepancy**: In the explicit expansion computed in Appendix A (`main.tex:500`), the $(2, 1)$-entry is
  $$B_{21} = -a u_{21}^2 + (b u_{21} + c)(u_{21} u_{32} - u_{31}) = b u_{21}^2 u_{32} - a u_{21}^2 - b u_{21} u_{31} + c u_{21} u_{32} - c u_{31},$$
  whose monomial $b u_{21}^2 u_{32}$ has total degree $4$.
- **Compiled refutations**: `Papers.arxiv_2507_15129.not_literal_lem_poly_mixed` and `Papers.arxiv_2507_15129.not_literal_appendix_totalDegree_le_three` (backed by `Papers.arxiv_2507_15129.totalDegree_mixedConjMvPoly_one_zero` and `Papers.arxiv_2507_15129.eval_mixedConjMvPoly`).
- **Sharp repair**: `Papers.arxiv_2507_15129.repaired_lem_poly_mixed` proves that every entry of `mixedConjMvPoly` has total degree at most $4$.

### 1.2 Appendix A Display Matrix (`main.tex:465-470`, `arXiv:2507.15129v1`)
- **Source statement**: Lines 465–470 display $L A(a, b, c) L^{-1}$ with zeros below the main diagonal before lines 488–505 compute all nine entries explicitly.
- **Discrepancy**: Evaluating at $(a, b, c, u_{21}, u_{31}, u_{32}) = (1, 0, 0, 1, 0, 0)$ gives $(L T(1, 0, 0) L^{-1})_{2,1} = -1 \ne 0$.
- **Compiled refutation**: `Papers.arxiv_2507_15129.not_literal_appendix_lower_conj_upperTriangular`.
- **Exact repair**: `Papers.arxiv_2507_15129.lowerUnipotent3_conj_mixedUpperTri_apply` proves the exact nine-entry formula matching `main.tex:497-505`.

### 1.3 Lemma 2.3 (`lem:height-ineq-mixed`, `main.tex:142-151`, `arXiv:2507.15129v1`)
- **Source statement**: If $B = L T(a, b, c) L^{-1}$ satisfies $\|B\|_\infty \le H$ ($H \ge 1$), then $|a| \le H$, $|c| \le H$, $|b| \le H + C_1(|a| + |c|)(|u_{21}| + |u_{31}| + |u_{32}|)$, and $|u_{ij}| \le C_2 H / (1 + |a| + |c|)$.
- **Discrepancy**:
  1. At $(a, b, c, u_{21}, u_{31}, u_{32}) = (0, 0, 0, u, 0, 0)$, $L(u, 0, 0)$ commutes with $T(0, 0, 0) = \mathrm{diag}(-1, -1, 1)$, so $\|B\|_\infty = 1$ for arbitrarily large $|u|$.
  2. Even for $|a|$ alone, $B_{12} = a - b u_{32}$ and $B_{13} = b$: at $(a, b, c, u_{21}, u_{31}, u_{32}) = (3, 1, 0, 0, 0, 1)$ and $H = 2$, $\|B\|_\infty = 2 \le H$ while $|a| = 3 > H$.
- **Compiled refutations**: `Papers.arxiv_2507_15129.not_literal_lem_height_ineq_mixed` and `Papers.arxiv_2507_15129.not_literal_mixed_abs_a_le_height`.
- **Repaired inequalities**: `Papers.arxiv_2507_15129.repaired_lem_height_ineq_mixed` proves that $\|B\|_\infty \le H$ implies $|b| \le H$, $|a - b u_{32}| \le H$, $|b u_{21} + c| \le H$, $|a| \le H + |b| |u_{32}|$, and $|c| \le H + |b| |u_{21}|$.

### 1.4 Lemma 3.1 (`lem:poly-unip`, `main.tex:242-244`, `arXiv:2507.15129v1`)
- **Source statement**: The entries of $B = L(u_{21}, u_{31}, u_{32}) U(a, b, c) L(u_{21}, u_{31}, u_{32})^{-1}$ have total degree at most $2$ in $(a, b, c, u_{21}, u_{31}, u_{32})$, and the strictly lower entries contain linear terms in $(u_{21}, u_{31}, u_{32})$ with coefficients $\pm 1$.
- **Discrepancy**: $B_{21}$ equals the same degree-$4$ polynomial as in the mixed case (`totalDegree = 4`), and at $a = b = c = 0$ one has $U(0, 0, 0) = I_3$, so $L I_3 L^{-1} = I_3$ and all strictly lower entries vanish identically.
- **Compiled refutations**: `Papers.arxiv_2507_15129.not_literal_lem_poly_unip` and `Papers.arxiv_2507_15129.lower_entries_unipotentConj_zero_abc`.
- **Sharp repairs**: `Papers.arxiv_2507_15129.lowerUnipotent3_conj_unipotentUpperTri_apply` and `Papers.arxiv_2507_15129.repaired_lem_poly_unip` (sharp total degree $\le 4$).

### 1.5 Lemma 3.2 (`lem:height-unip`, `main.tex:245-250`, `arXiv:2507.15129v1`)
- **Source statement**: If $B = L U(a, b, c) L^{-1}$ satisfies $\|B\|_\infty \le H$ ($H \ge 1$), then $|a|, |b|, |c| \le H$ and $|u_{ij}| \le C'_2 H / (1 + |a| + |c|)$.
- **Discrepancy**: Even on non-identity representatives (`(a, b, c) = (1, 0, 0)`, where $1 + |a| + |c| = 2$), $L(0, 0, u_{32})$ commutes with $U(1, 0, 0)$, so $\|B\|_\infty = 1$ for arbitrarily large $|u_{32}|$. Likewise, at $(a, b, c, u_{21}, u_{31}, u_{32}) = (2, 1, 0, 0, 0, 2)$ and $H = 1$, $\|B\|_\infty = 1$ while $|a| = 2 > 1$.
- **Compiled refutations**: `Papers.arxiv_2507_15129.not_literal_lem_height_unip` and `Papers.arxiv_2507_15129.not_literal_unip_abs_a_le_height`.
- **Repaired inequalities**: `Papers.arxiv_2507_15129.repaired_lem_height_unip`.

### 1.6 Lemma 7.1 (`lem:free-entries-jordan`, `main.tex:400-406`, `arXiv:2507.15129v1`)
- **Source statement**: After normalizing each Jordan block of sizes $\lambda_1, \dots, \lambda_r$ ($\sum_i \lambda_i = m$), there are $\sum_{i < j} \lambda_i \lambda_j$ free off-block upper entries, and "combined across both eigenvalues, the total free upper-triangular parameter count remains $\binom{a+b}{2}$".
- **Discrepancy**: The algebraic identity $\sum_i \binom{\lambda_i}{2} + \sum_{i < j} \lambda_i \lambda_j = \binom{m}{2}$ (`main.tex:404-405`) is exact, so the *remaining* cross-block upper entries after fixing internal Jordan blocks equal $\binom{a+b}{2} - \sum_i \binom{\lambda_i^{(+)}}{2} - \sum_j \binom{\lambda_j^{(-)}}{2}$, which is strictly smaller than $\binom{a+b}{2}$ whenever any Jordan block has size $\ge 2$ (for instance $\lambda^{(+)} = (2), \lambda^{(-)} = \emptyset$, where $0 + 0 + 0 = 0 < \binom{2}{2} = 1$).
- **Compiled refutation**: `Papers.arxiv_2507_15129.not_literal_lem_free_entries_jordan_normalized` (non-vacuity inhabited by `Nat.Partition.indiscrete 2` and `TauCeti.Nat.Partition.ones 0`).
- **Exact identities**: `Papers.arxiv_2507_15129.jordan_block_param_identity`, `Papers.arxiv_2507_15129.partition_param_identity`, and `Papers.arxiv_2507_15129.two_partition_param_identity`.

---

### 2. Refuted Counting Upper Bounds, Hermite Bounds, and Stabilizer Finiteness Statements

For every integer $n \ge 2$ and every pair $a, b \in \mathbb{N}$ with $a + b = n$ and $b$ even, parity forces either $a \ge 2$ or $b \ge 2$. Embedding the injective rank-$1$ nilpotent family
$$P_\varepsilon(k, r, s) = \begin{pmatrix} \varepsilon + k r s & k r^2 \\ -k s^2 & \varepsilon - k r s \end{pmatrix} \in \mathrm{SL}_2(\mathbb{Z}) \qquad (\varepsilon \in \{1, -1\},\ \gcd(r, s) = 1,\ 1 \le k \max(r, s)^2 \le \lfloor H \rfloor - 1)$$
into the top-left $2 \times 2$ block alongside $(2 \lfloor H \rfloor + 1)^{\binom{n}{2} - 1}$ arbitrary integer entries in the remaining strict upper-triangular positions yields (`Papers.arxiv_2507_15129.splitTwoEigen_count_lower_bound_log`)
$$N_{(x-1)^a(x+1)^b}(H) \ge \frac{1}{48}\, H^{\binom{n}{2}} \log H \qquad (\forall\, H \ge 3),$$
and therefore $N_{(x-1)^a(x+1)^b}(H) \notin O\bigl(H^{\binom{n}{2}}\bigr)$ (`Papers.arxiv_2507_15129.not_isBigO_splitTwoEigen_count`).

### 2.1 Theorem 1.1 (`thm:main`, `main.tex:79-86`), Proposition 2.4 (`prop:mixed-bound`, `main.tex:163-165`), and Proposition 3.3 (`prop:unipotent-bound`, `main.tex:258-260`, `arXiv:2507.15129v1`)
- **Source statements**: For $p \in \{(x + 1)^2(x - 1),\, (x - 1)^3\}$ in $\mathrm{SL}_3(\mathbb{Z})$, there exists $C_p > 0$ such that $N_p(H) \le C_p H^3$ for all $H \ge 2$ (equivalently $N_p(H) = O(H^3)$).
- **Discrepancy**: Specializing `splitTwoEigen_count_lower_bound_log` to $(a, b) = (1, 2)$ and $(a, b) = (3, 0)$ gives $N_p(H) \ge \frac{1}{48} H^3 \log H$ for all $H \ge 3$ (`Papers.arxiv_2507_15129.mixed_count_lower_bound_log` and `Papers.arxiv_2507_15129.unipotent3_count_lower_bound_log`), so $N_p(H) / H^3 \to \infty$.
- **Compiled refutations**:
  - `Papers.arxiv_2507_15129.not_literal_thm_main` (with `Papers.arxiv_2507_15129.not_literal_thm_main_mixed` and `Papers.arxiv_2507_15129.not_literal_thm_main_unipotent`; non-vacuity producer `Papers.arxiv_2507_15129.thm_main_polynomials_inhabited`),
  - `Papers.arxiv_2507_15129.not_literal_prop_mixed_bound`,
  - `Papers.arxiv_2507_15129.not_literal_prop_unipotent_bound`.

### 2.2 Theorem 6.2 (`thm:general-upper`, `main.tex:321-327`) and Upper Bound of Theorem 6.3 (`thm:unipotent-upper`, `main.tex:334-342`, `arXiv:2507.15129v1`)
- **Source statements**: For $p(x) = (x - 1)^a (x + 1)^b$ with $a + b = n$ and $b$ even, $N_p(H) = O\bigl(H^{n(n-1)/2}\bigr)$; in particular $N_{(x-1)^n}(H) = \Theta\bigl(H^{\binom{n}{2}}\bigr)$.
- **Discrepancy**: While $N_p(H) \le 1$ in degenerate dimensions $n \le 1$ (`Papers.arxiv_2507_15129.general_upper_le_one_dim`) and the lower bound $N_{(x-1)^n}(H) \ge H^{\binom{n}{2}}$ ($H \ge 1$) of Theorem 6.3 holds for all $n$ (`Papers.arxiv_2507_15129.unipotent_count_lower_bound_poly`), for every $n \ge 2$ one has $N_p(H) \ge \frac{1}{48} H^{\binom{n}{2}} \log H$, refuting both the $O\bigl(H^{n(n-1)/2}\bigr)$ upper bound and the $\Theta\bigl(H^{\binom{n}{2}}\bigr)$ asymptotic order.
- **Compiled refutations**: `Papers.arxiv_2507_15129.not_literal_thm_general_upper` and `Papers.arxiv_2507_15129.not_literal_thm_unipotent_upper` (non-vacuity producers `Papers.arxiv_2507_15129.upperBlock_inhabited` and `Papers.arxiv_2507_15129.unipotent_count_lower_bound_poly`). The conditional asymptotic premise $N_p(H) \sim C_p H^{\binom{n}{2}}$ underlying the Section 6.4 and Appendix C constant-identification outline (`main.tex:378, 551-554`) is likewise refuted by `Papers.arxiv_2507_15129.not_exists_polynomial_asymptotic_constant`.

### 2.3 Lemma 6.4 (`lem:bounded-hermite`, `main.tex:345-347`, `arXiv:2507.15129v1`)
- **Source statement**: (1) Every full-rank integer matrix $M \in M_n(\mathbb{Z})$ can be brought to Hermite normal form $U M$ via $U \in \mathrm{SL}_n(\mathbb{Z})$ with $\|U\|_\infty \le C_n$ depending only on $n$. (2) Consequently, every $A \in \mathrm{SL}_n(\mathbb{Z})$ with characteristic polynomial $(x - 1)^n$ and $\|A\|_\infty \le H$ is conjugate by $g \in \mathrm{SL}_n(\mathbb{Z})$ with $\|g\|_\infty \le C_n$ to an upper unitriangular matrix of height $\le C_n H$.
- **Discrepancy**:
  1. For $n \ge 2$ and $M = I_n + k E_{2,1}$ ($\det M = 1$), any $U \in \mathrm{SL}_n(\mathbb{Z})$ with $U M$ in Hermite normal form satisfies $(U M)_{2,2} = U_{2,2} > 0$ and $(U M)_{2,1} = U_{2,1} + k U_{2,2} = 0$, forcing $|U_{2,1}| \ge |k|$.
  2. If bounded-height conjugators to upper unitriangular matrices of height $\le C_n H$ existed, the finite set of conjugators $\|g\|_\infty \le C_n$ and the $(2 \lceil C_n H \rceil + 1)^{\binom{n}{2}}$ upper unitriangular matrices would force $N_{(x-1)^n}(H) = O\bigl(H^{\binom{n}{2}}\bigr)$, contradicting `not_isBigO_splitTwoEigen_count`.
- **Compiled refutations**: `Papers.arxiv_2507_15129.not_literal_lem_bounded_hermite_hnf` and `Papers.arxiv_2507_15129.not_literal_lem_bounded_hermite_unipotent` for all $n \ge 2$ (non-vacuity witnessed by $M = I_n$ and $A = I_n$).

### 2.4 Section 7 Corollary (`main.tex:408-414`, `arXiv:2507.15129v1`)
- **Source statement**: For each fixed pair of Jordan partitions $(\lambda^{(+)}, \lambda^{(-)})$, the number of matrices in $\mathrm{SL}_n(\mathbb{Z})$ with characteristic polynomial $(x - 1)^a (x + 1)^b$, those Jordan types, and height $\le H$ is $O\bigl(H^{\binom{n}{2}}\bigr)$.
- **Discrepancy**: In $\mathrm{SL}_3(\mathbb{Z})$ with $(a, b) = (3, 0)$, $\lambda^{(+)} = (3)$, and $\lambda^{(-)} = \emptyset$, embedding each non-identity $P \in \mathrm{SL}_2(\mathbb{Z})$ with $\chi_P = (x - 1)^2$ and $\|P\|_\infty \le H$ into $\begin{pmatrix} P & b \\ 0 & 1 \end{pmatrix}$ with $b \in [-\lfloor H \rfloor, \lfloor H \rfloor]^2$ satisfying $(P - I_2) b \ne 0$ forces $(A - I_3)^2 \ne 0$ and hence single-block Jordan type $(3)$, producing at least $\frac{1}{96} H^3 \log H$ matrices for all $H \ge 3$ (`Papers.arxiv_2507_15129.indiscrete3_stratum_lower_bound_log`).
- **Compiled refutation**: `Papers.arxiv_2507_15129.not_literal_cor_jordan_refined` (non-vacuity producers `Papers.arxiv_2507_15129.inJordanStratum_semisimple` and `Papers.arxiv_2507_15129.inJordanStratum_unipotentUpperTri_101`).

### 2.5 Lemma B.1 (`lem:stabilizer-finite`, `main.tex:522-524`) and Proposition B.2 (`prop:crude-vs-reduced`, `main.tex:532-538`, `arXiv:2507.15129v1`)
- **Source statements**: Lemma B.1 states that for generic upper-block matrices $A = \begin{pmatrix} I_a + X & B \\ 0 & -I_b + Y \end{pmatrix}$, the centralizer $\mathrm{Stab}_{\mathrm{SL}_n(\mathbb{Z})}(A) = \{g \in \mathrm{SL}_n(\mathbb{Z}) : g A g^{-1} = A\}$ is finite; Proposition B.2 states that $N_p(H) = (2H + 1)^{\binom{n}{2}} + O\bigl(H^{\binom{n}{2} - 1}\bigr)$.
- **Discrepancy**:
  1. For every $a, b \in \mathbb{N}$ with $a + b \ge 2$ and $b$ even, *every* upper-block matrix $A$ has an infinite centralizer in $\mathrm{SL}_{a+b}(\mathbb{Z})$ (`Papers.arxiv_2507_15129.upperBlock_centralizer_infinite`): if $A^2 \ne I$, then $A^2 - I$ is nonzero strictly upper triangular so $\{(A^2)^k : k \in \mathbb{N}\}$ is infinite and centralizes $A$; if $A^2 = I$, then $X = 0$ and $Y = 0$, and an explicit one-parameter upper unitriangular subgroup on the block of size $\ge 2$ commutes with $A$.
  2. If $N_p(H) - (2H + 1)^{\binom{n}{2}}$ were $O\bigl(H^{\binom{n}{2} - 1}\bigr)$, then $N_p(H)$ would be $O\bigl(H^{\binom{n}{2}}\bigr)$, contradicting `not_isBigO_splitTwoEigen_count`.
- **Compiled refutations**: `Papers.arxiv_2507_15129.not_literal_lem_stabilizer_finite` (non-vacuity producer `Papers.arxiv_2507_15129.upperBlock_inhabited`) and `Papers.arxiv_2507_15129.not_literal_prop_crude_vs_reduced`.

## Source & Attribution

- **Title**: *Counting Matrices in SL3(Z) with Fixed Completely Split Character Polynomial: Preliminary Upper Bounds*
- **Author(s)**: Igor Rivin
- **Copyright**: Copyright © 2025 Igor Rivin (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2507.15129 (`arXiv:2507.15129`, version `arXiv:2507.15129v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` (including `## Formalization Notes`) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Refuted Key Results

Full details, counterexample parameters, non-vacuity producers, and repaired local statements are recorded in `## Formalization Notes` above.

- **Theorem 1.1 (`thm:main`, `main.tex:79-86`, `arXiv:2507.15129v1`), Proposition 2.4 (`prop:mixed-bound`, `main.tex:163-165`, `arXiv:2507.15129v1`), and Proposition 3.3 (`prop:unipotent-bound`, `main.tex:258-260`, `arXiv:2507.15129v1`)**: Refuted in `Papers.arxiv_2507_15129.not_literal_thm_main`, `Papers.arxiv_2507_15129.not_literal_thm_main_mixed`, `Papers.arxiv_2507_15129.not_literal_thm_main_unipotent`, `Papers.arxiv_2507_15129.not_literal_prop_mixed_bound`, and `Papers.arxiv_2507_15129.not_literal_prop_unipotent_bound` (backed by `Papers.arxiv_2507_15129.mixed_count_lower_bound_log`, `Papers.arxiv_2507_15129.unipotent3_count_lower_bound_log`, and non-vacuity producer `Papers.arxiv_2507_15129.thm_main_polynomials_inhabited`; see `## Formalization Notes` §2.1). Downstream results not formalized (depend on refuted `thm:main` / `prop:mixed-bound` / `prop:unipotent-bound`): Section 4 (`main.tex:262-265`, two-sentence synthesis of `prop:mixed-bound` and `prop:unipotent-bound` into `thm:main`) and Section 5 (`main.tex:267-276`, informal heuristic commentary on exponent $3$; the algebraic statement $N^2 = 0 \iff a c = 0$ in Remark 5.2 is proved in `Papers.arxiv_2507_15129.unipotentUpperTriMat_sub_one_sq_eq_zero_iff`).
- **Theorem 6.2 (`thm:general-upper`, `main.tex:321-327`, `arXiv:2507.15129v1`) and Upper Bound of Theorem 6.3 (`thm:unipotent-upper`, `main.tex:334-342`, `arXiv:2507.15129v1`)**: Refuted for all $n \ge 2$ in `Papers.arxiv_2507_15129.not_literal_thm_general_upper`, `Papers.arxiv_2507_15129.not_literal_thm_unipotent_upper`, and `Papers.arxiv_2507_15129.not_exists_polynomial_asymptotic_constant` (with positive lower bound `Papers.arxiv_2507_15129.unipotent_count_lower_bound_poly`, degenerate-dimension bound `Papers.arxiv_2507_15129.general_upper_le_one_dim`, and non-vacuity producer `Papers.arxiv_2507_15129.upperBlock_inhabited`; see `## Formalization Notes` §2.2). Downstream results not formalized (depend on refuted `thm:general-upper`): the conditional heuristic constant-identification outline in Section 6.4 (`main.tex:376-390`) and Appendix C (`main.tex:551-570`), which presupposes $N_p(H) \sim C_p H^{\binom{n}{2}}$ (refuted by `Papers.arxiv_2507_15129.not_exists_polynomial_asymptotic_constant`), and the open problem discussion in Section 10 (`main.tex:450-452`).
- **Lemma 6.4 (`lem:bounded-hermite`, `main.tex:345-347`, `arXiv:2507.15129v1`)**: Refuted for all $n \ge 2$ in `Papers.arxiv_2507_15129.not_literal_lem_bounded_hermite_hnf` and `Papers.arxiv_2507_15129.not_literal_lem_bounded_hermite_unipotent` (see `## Formalization Notes` §2.3). Downstream results not formalized (depend on refuted `lem:bounded-hermite`): only the upper-bound half of Theorem 6.3 (`thm:unipotent-upper`), which is itself refuted in `Papers.arxiv_2507_15129.not_literal_thm_unipotent_upper`.
- **Section 7 Corollary (`main.tex:408-414`, `arXiv:2507.15129v1`)**: Refuted in `Papers.arxiv_2507_15129.not_literal_cor_jordan_refined`, backed by `Papers.arxiv_2507_15129.indiscrete3_stratum_lower_bound_log` and non-vacuity producers `Papers.arxiv_2507_15129.inJordanStratum_semisimple` and `Papers.arxiv_2507_15129.inJordanStratum_unipotentUpperTri_101` (see `## Formalization Notes` §2.4). Downstream results not formalized (depend on refuted Section 7 Corollary): none.
- **Lemma B.1 (`lem:stabilizer-finite`, `main.tex:522-524`, `arXiv:2507.15129v1`) and Proposition B.2 (`prop:crude-vs-reduced`, `main.tex:532-538`, `arXiv:2507.15129v1`)**: Refuted for all $n \ge 2$ in `Papers.arxiv_2507_15129.not_literal_lem_stabilizer_finite` and `Papers.arxiv_2507_15129.not_literal_prop_crude_vs_reduced`, backed by `Papers.arxiv_2507_15129.upperBlock_centralizer_infinite` and non-vacuity producer `Papers.arxiv_2507_15129.upperBlock_inhabited` (see `## Formalization Notes` §2.5). Downstream results not formalized (depend on refuted `lem:stabilizer-finite` / `prop:crude-vs-reduced`): none.

## Module Structure

- `Papers/arxiv_2507_15129.lean`: Umbrella module re-exporting all submodules below.
- `Papers/arxiv_2507_15129/Defs.lean`: Entrywise $\ell^\infty$, $\ell^p$, and Frobenius matrix heights, characteristic-polynomial counting functions, split characteristic polynomials, and normal-form matrix constructors with concrete non-vacuity producers.
- `Papers/arxiv_2507_15129/Triangularization.lean`: Constructive Bézout $\mathrm{SL}_n(\mathbb{Z})$ eigenvector reduction and general integral triangularization for matrices in $\mathrm{SL}_n(\mathbb{Z})$ with completely split integral characteristic polynomial.
- `Papers/arxiv_2507_15129/LogLowerBound.lean`: Injective rank-$1$ nilpotent parabolic families in $\mathrm{SL}_2(\mathbb{Z})$, lifting to $\mathrm{SL}_n(\mathbb{Z})$, and the universal lower bound $N_p(H) \ge \frac{1}{48} H^{\binom{n}{2}} \log H$ ($n \ge 2$, $a + b = n$, $b$ even, $H \ge 3$).
- `Papers/arxiv_2507_15129/MixedCubic.lean`: Section 2 and Appendix A for $p_1(x) = (x + 1)^2 (x - 1)$.
- `Papers/arxiv_2507_15129/UnipotentCubic.lean`: Sections 1, 3, 4, and Remark 5.2 for $p_2(x) = (x - 1)^3$.
- `Papers/arxiv_2507_15129/GeneralDim.lean`: Sections 6 and 9 and Appendix B for $p(x) = (x - 1)^a (x + 1)^b$.
- `Papers/arxiv_2507_15129/JordanAndHeights.lean`: Section 7 Jordan partition strata and Section 8 entrywise $\ell^p$ / Frobenius height norm equivalence.

## Source-to-Lean Cross-Reference

| Source location (`main.tex`) | Mathematical item | Lean declaration(s) in `Papers.arxiv_2507_15129` | Status |
|---|---|---|---|
| §1, lines 68–75 | $\|A\|_\infty$, $N_p(H)$, $p_1$, $p_2$ | `infHeight`, `charpolyCount`, `mixedPoly`, `unipotentCubicPoly`, `countingMixed`, `countingUnipotent3` | Defined |
| §1, Theorem 1.1 (`thm:main`, lines 79–86) | Claimed $N_p(H) \le C_p H^3$ for $p \in \{p_1, p_2\}$ | `not_literal_thm_main`, `not_literal_thm_main_mixed`, `not_literal_thm_main_unipotent`, `thm_main_polynomials_inhabited` | Refuted ($\ge \frac{1}{48} H^3 \log H$) |
| §2.1, Lemma 2.1 (`lem:triangular-mixed`, lines 109–115) | $\mathrm{SL}_3(\mathbb{Z})$-conjugacy to $T(a, b, c)$; $\mathbb{Q}$-diagonalizable $\iff a = 0$ | `exists_sl3_conj_mixedUpperTri`, `isQDiagonalizable_mixedUpperTriMat_iff`, `isQDiagonalizable_of_conj_mixedUpperTri_iff` | Proved |
| §2.2, Lemma 2.2 (`lem:poly-mixed`, lines 127–134) | Polynomial entries of $L T(a, b, c) L^{-1}$ and total degree | `mixedConjMvPoly`, `eval_mixedConjMvPoly`, `totalDegree_mixedConjMvPoly_one_zero`, `not_literal_lem_poly_mixed`, `repaired_lem_poly_mixed` | Refuted ($\le 2$) & Repaired (sharp $\le 4$) |
| §2.3, Lemma 2.3 (`lem:height-ineq-mixed`, lines 142–151) | Height inequalities for $B = L T(a, b, c) L^{-1}$ | `not_literal_lem_height_ineq_mixed`, `not_literal_mixed_abs_a_le_height`, `repaired_lem_height_ineq_mixed` | Refuted & Repaired |
| §2.4, Proposition 2.4 (`prop:mixed-bound`, lines 163–165) | Claimed $N_{(x+1)^2(x-1)}(H) = O(H^3)$ | `mixed_count_lower_bound_log`, `not_literal_prop_mixed_bound` | Refuted ($\ge \frac{1}{48} H^3 \log H$) |
| §3.1, lines 230–236 & Remark 5.2 (line 273) | $\mathrm{SL}_3(\mathbb{Z})$-conjugacy to $U(a, b, c)$; $(U - I)^3 = 0$; $(U - I)^2 = 0 \iff a c = 0$ | `exists_sl3_conj_unipotentUpperTri`, `unipotentUpperTriMat_sub_one_pow_three`, `unipotentUpperTriMat_sub_one_sq_eq_zero_iff` | Proved |
| §3.2, Lemma 3.1 (`lem:poly-unip`, lines 242–244) | Polynomial entries of $L U(a, b, c) L^{-1}$ | `unipotentConjMvPoly`, `eval_unipotentConjMvPoly`, `not_literal_lem_poly_unip`, `lower_entries_unipotentConj_zero_abc`, `repaired_lem_poly_unip` | Refuted ($\le 2$) & Repaired (sharp $\le 4$) |
| §3.2, Lemma 3.2 (`lem:height-unip`, lines 245–250) | Height inequalities for $B = L U(a, b, c) L^{-1}$ | `not_literal_lem_height_unip`, `not_literal_unip_abs_a_le_height`, `repaired_lem_height_unip` | Refuted & Repaired |
| §3.3, Proposition 3.3 (`prop:unipotent-bound`, lines 258–260) | Claimed $N_{(x-1)^3}(H) = O(H^3)$ | `unipotent3_count_lower_bound_log`, `not_literal_prop_unipotent_bound` | Refuted ($\ge \frac{1}{48} H^3 \log H$) |
| §6.1 & §9, lines 289–301 & 434–448 | Integral reduction to upper-block normal form for $(x - 1)^a (x + 1)^b$ ($b$ even) | `exists_sl_conj_upperTriangular_of_charpoly_prod`, `exists_sl_conj_upperBlock`, `upperBlockSL` | Proved |
| §6.1, Lemma 6.1 (`lem:block-det`, lines 303–305) | Characteristic polynomial and determinant of upper-block matrix | `charpoly_upperBlockMatrix`, `det_upperBlockMatrix` | Proved |
| §6.2, lines 316–318 | Parameter identity $\binom{a}{2} + ab + \binom{b}{2} = \binom{a+b}{2}$ | `upperBlock_param_count` | Proved |
| §6.2, Theorem 6.2 (`thm:general-upper`, lines 321–327) | Claimed $N_p(H) = O(H^{n(n-1)/2})$ | `general_upper_le_one_dim` ($n \le 1$), `splitTwoEigen_count_lower_bound_log`, `not_literal_thm_general_upper` ($n \ge 2$) | Proved ($n \le 1$) / Refuted ($n \ge 2$) |
| §6.3, Theorem 6.3 (`thm:unipotent-upper`, lines 334–342) | Lower bound $\ge H^{\binom{n}{2}}$ vs. claimed $\Theta(H^{\binom{n}{2}})$ | `unipotent_count_lower_bound_poly`, `not_literal_thm_unipotent_upper` | Lower bound proved; $\Theta$ refuted ($n \ge 2$) |
| §6.3, Lemma 6.4 (`lem:bounded-hermite`, lines 345–347) | Claimed $O(1)$-height Hermite normal form and unipotent triangularizers | `not_literal_lem_bounded_hermite_hnf`, `not_literal_lem_bounded_hermite_unipotent` | Refuted ($n \ge 2$) |
| §6.4 & Appendix C, lines 376–390 & 551–570 | Conditional asymptotic premise $N_p(H) \sim C_p H^{\binom{n}{2}}$ | `not_exists_polynomial_asymptotic_constant` | Premise refuted ($n \ge 2$) |
| §7, Lemma 7.1 (`lem:free-entries-jordan`, lines 400–406) | Jordan block sum identity vs. normalized free-entry count | `jordan_block_param_identity`, `partition_param_identity`, `two_partition_param_identity`, `not_literal_lem_free_entries_jordan_normalized` | Identity proved; normalized equality refuted |
| §7, Corollary (lines 408–414) | Claimed $O(H^{\binom{n}{2}})$ bound on each fixed Jordan stratum | `InJordanStratum`, `jordanStratumCount`, `inJordanStratum_semisimple`, `inJordanStratum_unipotentUpperTri_101`, `indiscrete3_stratum_lower_bound_log`, `not_literal_cor_jordan_refined` | Refuted ($\ge \frac{1}{96} H^3 \log H$ on $(3)$) |
| §8, lines 421–431 | $\ell^p$ / Frobenius height norm equivalence and counting sandwich | `lpHeight`, `frobeniusHeight`, `infHeight_le_lpHeight`, `lpHeight_le_rpow_infHeight`, `frobeniusHeight_bounds`, `charpolyCount_lp_sandwich`, `not_isBigO_splitTwoEigen_countLp` | Proved |
| Appendix A, lines 455–508 | Explicit $U T U^{-1}$ and $L T L^{-1}$ formulas; display & degree notes | `upperUnipotent3_conj_mixedUpperTri`, `lowerUnipotent3_conj_mixedUpperTri_apply`, `not_literal_appendix_lower_conj_upperTriangular`, `not_literal_appendix_totalDegree_le_three` | Formulas proved; typos refuted & repaired |
| Appendix B, lines 516–520 | Exact crude upper-block count $(2K + 1)^{\binom{a+b}{2}}$ | `crude_upperBlock_card_eq`, `splitTwoEigen_count_ge_crude_box` | Proved |
| Appendix B, Lemma B.1 & Prop. B.2 (`lem:stabilizer-finite`, `prop:crude-vs-reduced`, lines 522–538) | Centralizers in $\mathrm{SL}_n(\mathbb{Z})$ and $N_p(H) - (2H + 1)^{\binom{n}{2}}$ | `upperBlock_centralizer_infinite`, `not_literal_lem_stabilizer_finite`, `upperBlock_inhabited`, `not_literal_prop_crude_vs_reduced` | Refuted ($n \ge 2$) |
