# Sums, products, and exponents in two-colorings of the naturals (`arXiv:2512.09598`)

Lean 4 formalization of Ryan Alweiss, Matthew Bowen, and Marcin Sabok, *Sums, products, and exponents in two-colorings of the naturals* (`arXiv:2512.09598`, `updated.tex`), proved under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero custom axioms.

## Formalization Notes

Source paper: `updated.tex` (`arXiv:2512.09598`, Ryan Alweiss, Matthew Bowen, and Marcin Sabok, *Sums, products, and exponents in two-colorings of the naturals*).

This section logs the compiled statement and proof discrepancies in Sections 3.1 and 3.2 together with their standard-Lean-axioms counterexamples and adjusted formulations/resolutions. **Both main theorems of the paper (Theorem 1.2 and Theorem 1.3), as well as Lemma 3.10, hold unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).**

---

### Note 1 — Section 3.1, Claims 3.4 and 3.5: Literal Monomial Choice $P$ Fails for $k \ge 4$

#### 1. Exact source citation

`updated.tex`, lines 228–242 and lines 271–280 (`arXiv:2512.09598`), in the proof of Theorem 1.2:

Line 228 defines
$$P = \left\{\alpha x^j : \alpha \in \left\{\frac{a}{b} : a, b \le 2k+1\right\},\; j \le K\right\} \subseteq x\mathbb{Q}[x],$$
where $K$ is a large constant depending on $k$, and $a_0 \in R$, $a_1 \in B$, $d \in \mathbb{N}$ are chosen via Claim 3.2 so that $\{a_0 + p(d) : p \in P\} \subseteq R$ and $\{a_1 + p(d) : p \in P\} \subseteq B$.

Claim 3.4 (lines 233–242) states:
> Suppose that there are polynomials $p, q \in P$ such that $p \mid q$ in $\mathbb{Q}[x]$ and $\{\frac{q}{p}, pq, ip, iq : i \le k\} \subseteq P$ and either:
> 1. $p(d) \in R$, $q(d) \in B$, and $p(d)q(d) \in R$, or
> 2. $p(d) \in B$, $q(d) \in R$, and $p(d)q(d) \in B$.
>
> Then there is a monochromatic set of the form $\{x, y, xy, x + iy : i \le k\}$.

Claim 3.5 (lines 271–273) states:
> If the conditions of Claim 3.4 are not satisfied, then there is $e \in P(d)$ such that $\{i e^j : i \le 2k+1,\; j \le 2\}$ is monochromatic.

(Line 278 also writes $p(d) = 2q^i$ as a typographical slip for $2d^i$.)

#### 2. Mathematical discrepancy and counterexample

1. **Missing closure hypotheses in Claim 3.4**: The literal statement of Claim 3.4 omits the Claim 3.2 standing assumptions ($a_0 \in R$, $a_1 \in B$, $a_0 + P(d) \subseteq R$, $a_1 + P(d) \subseteq B$) as well as the scalar multiples $\{i \frac{q}{p}, i p q : 1 \le i \le k\}$ and two-term binomials $\{i \frac{q}{p} + j p : 1 \le i, j \le k\}$ used in Case 1 ($x = a_0 + i q(d)/p(d)$, $y = p(d)$) and Case 2 ($x = a_0$, $y = p(d)q(d)$) of its proof (`updated.tex:252–254`).
2. **Counterexample to literal Claim 3.5 for $k \ge 4$**: For $k \ge 4$ and **every** $K \ge 1$, the literal statement of Claim 3.5 for the polynomial set $P$ defined at line 228 fails, even under all standing assumptions of Section 3.1 ($R \cup B = \mathbb{N}_+$ disjoint, both $R$ and $B$ additively syndetic hence additively piecewise syndetic, and $a_0 \in R$, $a_1 \in B$, $d \in \mathbb{N}_+$ satisfying Claim 3.2 on $P$).

Specifically, write $A = \{a / b : 1 \le a, b \le 2k + 1\}$, $G = \{\alpha \in A : \forall\, 1 \le i \le k,\; i \alpha \in A\}$, and $A_{\mathrm{bad}} = A \setminus G$. Notice that any pair $p, q \in P$ satisfying $\{i p, i q : 1 \le i \le k\} \subseteq P$ must have leading coefficients in $G$. When $k = 4$ ($2k + 1 = 9$):
- Every $\alpha \in G$ has some $i \in \{1, \dots, 9\}$ with $i \alpha \in A_{\mathrm{bad}}$.
- Every $\alpha \in A_{\mathrm{bad}}$ has some $i \in \{1, \dots, 9\}$ with $i \alpha \notin A_{\mathrm{bad}}$ (either $i \alpha \in G$ or $i \alpha \notin A$).

**Counterexample (`Papers.arxiv_2512_09598.not_claim_c3_literal`)**: Fix $k = 4$, let $K \ge 1$ be arbitrary, set $d = 9! = 362880$ (so every element of $P(d)$ is even and degrees $1 \le j \le K$ are separated since $d > 9^3$), and set $M = 100 \cdot (9 d^K)^2$. Partition $\mathbb{N}_+ = R \cup B$ by placing:
- $\alpha d^j \in B$ for $\alpha \in A_{\mathrm{bad}}$ and $1 \le j \le K$, and $\alpha d^j \in R$ for $\alpha \in G$ and $1 \le j \le K$;
- all $n \le M$ outside $P(d)$ in $R$;
- all even $n > M$ in $R$ and all odd $n > M$ in $B$.

Then:
1. $R$ and $B$ partition $\mathbb{N}_+$ and are both additively syndetic (hence additively piecewise syndetic).
2. Setting $a_0 = M + 2 \in R$ (even) and $a_1 = M + 1 \in B$ (odd), every $p(d) \in P(d)$ is positive and even, so $a_0 + P(d) \subseteq R$ and $a_1 + P(d) \subseteq B$ (satisfying Claim 3.2).
3. Any $p, q \in P$ satisfying $\{i p, i q : 1 \le i \le 4\} \subseteq P$ have coefficients in $G$, so $p(d) \in R$ and $q(d) \in R$; hence `ClaimC2Condition` fails.
4. For every $e = \alpha d^j \in P(d)$, if $e \in R$ ($\alpha \in G$) then $i e \in B$ for some $i \le 9$, and if $e \in B$ ($\alpha \in A_{\mathrm{bad}}$) then $i e \in R$ for some $i \le 9$. Thus no $e \in P(d)$ makes $\{i e, i e^2 : 1 \le i \le 9\}$ monochromatic.

#### 3. Adjusted formulation

Enlarge $P$ to the finite zero-constant set `repairedPolyFinset k K` consisting of monomials $\frac{a}{b} x^j$ ($1 \le a \le (k+1)(2k+1)$, $1 \le b \le 2k+1$, $1 \le j \le K$) together with two-term sums $p_1 + p_2$ of such monomials (which also covers the two-term binomials $i \frac{q}{p} + j p$ and scalar products $j (p q)$ needed in Cases 1 and 2 of Claim 3.4's proof). With `K = reqPowerLen (2 * k + 1)`:
- `Papers.arxiv_2512_09598.claim_c2_repaired` proves the amended Claim 3.4 directly via the three-case argument of Section 3.1.
- `Papers.arxiv_2512_09598.claim_c3_repaired` proves the amended Claim 3.5 on `repairedPolyFinset k (reqPowerLen (2 * k + 1))` (applying Claim 3.4 at index $j \ge 2i + 1$ so $\deg(q/p) \ge 1$).
- `Papers.arxiv_2512_09598.theorem_t1_first_proof` completes the Section 3.1 proof of Theorem 1.2.

---

### Note 2 — Section 3.2, Lemma 3.10: Pigeonhole Transfer Step Fails for $k \ge 2$

#### 1. Exact source citation

`updated.tex`, lines 367–404 (`arXiv:2512.09598`), Lemma 3.10:

For $\mathbb{N}_+ = R \cup B$ with both $R$ and $B$ multiplicatively thick, the proof assumes for contradiction that neither color contains $\{x, y, xy, x + iy : i \le k\}$, assumes WLOG that $R$ is additively piecewise syndetic, and constructs decreasing additively piecewise syndetic sets $R_0, \dots, R_N \subseteq R$ and $t_1, \dots, t_N \in B$ satisfying:
1. (line 378): $t_j \cdots t_i \in B$ for all $j \le i$;
2. (line 379): $\forall a \in R_i,\; a t_1 \cdots t_i \in R$;
3. (line 380): $\forall a \in R_{i+1},\; n < i,\; l \le k,\; a + \frac{l t_{n+1}\cdots t_{i+1}}{t_1 \cdots t_n} \in R_i$.

Then at line 384, given $a \in R_N$, the proof chooses $s \in R$ with $t_1 \cdots t_i s \in R$ and $t_1^2 \cdots t_i^2 s \in R$ for all $i \le N$, chooses $r_i \in [1, k]$ with $a t_1 \cdots t_i + r_i t_1 \cdots t_i s \in B$, finds $i < j$ with $r = r_i = r_j$, sets $x = a t_1 \cdots t_i + r t_1 \cdots t_i s$ and $y = t_{i+1} + \ldots t_j$ (intended product $t_{i+1}\cdots t_j$), and asserts that $a' := a + \frac{l t_{i+1}\cdots t_j}{t_1\cdots t_i} \in R_{j-1} \subseteq R_i$ (`(3)`) implies $x + ly = a' t_1\cdots t_i + r t_1\cdots t_i s \in B$ via `(2)`.

#### 2. Mathematical discrepancy and obstruction counterexample

1. **Minor repairable omissions in lines 380 and 384**:
   - Line 380 writes $n < i$ instead of $n \le i$ (the boundary index $n = i$ is needed at $x + ly$ when $j = i + 1$ and in the induction at $P_{\text{cur}}$).
   - Line 384 writes $t_{i+1} + \ldots t_j$ for the product $t_{i+1} \cdots t_j$, and chooses $s \in R$ with $t_1^2\cdots t_i^2 s \in R$ without multiplying by $a$ and $a'$ so that $(a' t_1\cdots t_i)(t_1\cdots t_i s) = a' t_1^2\cdots t_i^2 s \in R$.
   Both minor points are routinely repaired in `all_thick_chain` and `lemma_all_thick_one`.
2. **Obstruction to $k \ge 2$ transfer at line 384**: Even after strengthening condition `(3)` to $n \le i$ and requiring $a' (t_1\cdots t_i)^2 s \in R$ (and local avoidance of $\{x', y', x'y', x' + r'y' : 0 \le r' \le k\}$ in $R$) for every $a' = a + \frac{l t_{i+1}\cdots t_j}{t_1\cdots t_i}$, knowing $a' \in R_i$ and $a' t_1\cdots t_i \in R$ yields only *some* $r' \in \{1, \dots, k\}$ with $a' t_1\cdots t_i + r' t_1\cdots t_i s \in B$. For $k = 1$, $r' = r = 1$ is forced (`lemma_all_thick_one`), whereas for $k \ge 2$ we may have $r' \ne r$.

**Counterexample (`Papers.arxiv_2512_09598.not_all_thick_transfer_step`)**: Fix $k = 2$ and $N = 3$. Set $t = (2, 2, 4)$ (prefix products $P_0 = 1, P_1 = 2, P_2 = 4, P_3 = 16$, segment products in $\{2, 4, 8, 16\}$), $a = 200$, $s = 10000$, and dyadic scales $\mathrm{blk}(n) = 2^{30 + 6n + n^2}$ ($\mathrm{blk}(0) = 2^{30}$). Partition $\mathbb{N}_+ = R \cup B$ by placing in $B$ every integer in an even block $[\mathrm{blk}(2n), \mathrm{blk}(2n+1))$ together with $\{2, 4, 8, 16\}$, $P_i(a + s)$ ($0 \le i \le 3$), and $P_i(a + d + 2s)$ ($0 \le i \le 3$, $1 \le d \le 32$), and placing all remaining positive integers in $R$. Define
$$R_m := [a,\, a + 40(3 - m)] \;\cup\; \bigcup_{n \ge 0} [\mathrm{blk}(2n+1) + 40m,\, 2\mathrm{blk}(2n+1) - 40m] \qquad (0 \le m \le 3).$$
Then:
1. $R$ and $B$ are disjoint, cover $\mathbb{N}_+$, and are both multiplicatively thick and additively thick.
2. Each $R_m$ is additively thick (hence additively piecewise syndetic), $R_3 \subseteq R_2 \subseteq R_1 \subseteq R_0 \subseteq R$, $a \in R_3$, $s \in R$, and `(1)–(3)` (including $c \le m$) hold for all $0 \le m \le 3$.
3. Every $P_i s$, $a P_i^2 s$, and $a' P_i^2 s$ (for $a' = a + l\cdot\mathrm{seg}(i,j)/P_i \in R_i$, $l \in \{1,2\}$) lies in $R$, and $R$ avoids `{x', y', x'y', x' + r'y' : r' ≤ 2}` at every $(a' P_i, P_i s)$ since $P_i(a' + 2s) \in B$.
4. For every $i \in \{0,1,2,3\}$, $r_i = 1$ is the unique element of $\{1, 2\}$ with $a P_i + r_i P_i s \in B$ (since $P_i(a + 2s) \in R$), so every valid pigeonhole pair $i < j$ with $r_i = r_j$ forces $r = 1$ and produces $x + y = P_i(a + \frac{t_{i+1}\cdots t_j}{t_1\cdots t_i} + s) \in R$ ($\notin B$).

#### 3. Resolution

- `Papers.arxiv_2512_09598.all_thick_chain` (in `MultiplicativeStructure.lean`) proves the inductive chain construction `(1)–(3)` for arbitrary $k \in \mathbb{N}$ and $N \in \mathbb{N}$.
- `Papers.arxiv_2512_09598.lemma_all_thick_one` proves the $k = 1$ case directly from the Section 3.2 chain.
- `Papers.arxiv_2512_09598.not_all_thick_transfer_step` (in `ThickTransferObstruction.lean`) formally witnesses the $k \ge 2$ transfer obstruction under standard Lean axioms.
- `Papers.arxiv_2512_09598.lemma_all_thick` proves Lemma 3.10 unconditionally for every $k \in \mathbb{N}$ (via `lemma_all_thick_one` for $k \le 1$ and `theorem_t1_first_proof` for $k \ge 2$), completing `Papers.arxiv_2512_09598.theorem_t1_second_proof`.

## Source & Attribution

- **Title**: *Sums, products, and exponents in two-colorings of the naturals*
- **Author(s)**: Ryan Alweiss, Matthew Bowen, Marcin Sabok
- **Copyright**: Copyright © 2025 Ryan Alweiss, Matthew Bowen, Marcin Sabok (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2512.09598 (`arXiv:2512.09598`); arXiv math.CO (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Formalization Code License**: Apache License 2.0 (`Apache-2.0`)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Formalization Notes

Every compiled definition, preliminary structural lemma, proposition, theorem, and corollary of `updated.tex` (`arXiv:2512.09598`) is formalized in `namespace Papers.arxiv_2512_09598` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), building on shared combinatorics carriers and theorems in `Mathlib` and `PaperLib` (including `PaperLib.Combinatorics.CentralSet.ProductsOfSums` and `PaperLib.Combinatorics.Ramsey.IPPolynomialExt`).

Two formalization notes apply to the internal proof chains while preserving all main theorems unconditionally:

1. **Section 3.1 statement discrepancy and adjusted formulation** (logged in `## Formalization Notes`): Claim 3.5 is false in its literal form on the monomial set `monoPolyFinset k K` for `k = 4` and all `K ≥ 1` (`not_claim_c3_literal`), and the literal statement of Claim 3.4 omits the standing shift hypotheses from Claim 3.2 as well as the two-term binomials and scalar multiples needed in Case 1 of its proof. Enlarging the finite zero-constant polynomial family to `repairedPolyFinset k K` yields the direct three-case proof `claim_c2_repaired`, the amended Claim 3.5 (`claim_c3_repaired`), and the first proof of Theorem 1.2 (`theorem_t1_first_proof`).
2. **Section 3.2 thick-cover transfer discrepancy and internal proof adaptations** (logged in `## Formalization Notes`):
   - In Proposition 3.8 (`prop_central_star`), arbitrary-degree polynomials `p ∈ P` require inner-variable scaling `p((∏_{a ≤ s < i} y_s) * X)` rather than outer multiplication, and selecting block indices strictly increasing from `central_products_of_sums` removes any need to fix `n_i` before `y_1, ..., y_{i-1}` are constructed.
   - In Lemma 3.10, the Section 3.2 inductive chain `(1)–(3)` extends to all `k : ℕ` (`all_thick_chain`, adding `c ≤ s` in condition `(3)`), and `lemma_all_thick_one` completes the Section 3.2 proof for `k = 1` (also adding the required `a, a'` factors to the thick choice of `s`). However, for `k ≥ 2`, the final pigeonhole transfer step `x + l * y ∈ B` (`updated.tex:384`) fails even when all inductive, thickness, and local-avoidance hypotheses hold, as witnessed by the explicit `k = 2, N = 3` two-coloring obstruction `not_all_thick_transfer_step`. Consequently, `lemma_all_thick` proves Lemma 3.10 unconditionally by invoking `lemma_all_thick_one` for `k ≤ 1` and `theorem_t1_first_proof` for `k ≥ 2`, and `theorem_t1_second_proof` integrates `lemma_all_thick`, `cor_all_syndetic`, and `prop_s_plus_c`.
   - In Theorem 1.3 (`theorem_t2_twoPow`), the third finite rational band bound is taken as `k ^ 2 * 2 ^ (k * d₁ + k * 2 ^ (k * d₁) * d₂)` so that `2 ^ (q₁ * d₁ + q₂ * d₂)` remains covered when `q₂ ≤ k * 2 ^ (k * d₁)`.

## Module Map

| Module | Contents | Key Declarations |
|:--- |:--- |:--- |
| `Papers.arxiv_2512_09598` | Root export module | Re-exports all five paper modules |
| `Papers.arxiv_2512_09598.Defs` | Conjecture 1.1 bridge, §2 semigroup size notions, Lemma 2.3, Theorems 2.4 & 2.7, pattern predicates | `hindmanPairSumProdConjecture_iff_pnat`, `rightQuotientSet`, `IsMultCentralStar`, `isAddPiecewiseSyndeticSet_smul_iff`, `isThickSet_stabilizer`, `isThickSet_inter_isIPrStar`, `isIPSet_of_isSyndeticSet_pnat`, `exists_isIPrStar_ratPoly_vdw`, `central_products_of_sums`, `HasMonoSumProdProg`, `HasMonoTwoPowProg`, `HasMonoExpProdProg` |
| `Papers.arxiv_2512_09598.PolynomialDistribution` | §3.1 first proof of Theorem 1.2, Claim 3.5 disproof, and adjusted formulation | `claim_c1`, `claim_common_step_size`, `not_claim_c3_literal`, `claim_c2_repaired`, `claim_c3_repaired`, `theorem_t1_first_proof` |
| `Papers.arxiv_2512_09598.MultiplicativeStructure` | §3.2 multiplicative-structure proof of Theorem 1.2 & Theorem 2.5 | `prop_central_star`, `theorem_rational_moreira`, `prop_s_plus_c`, `cor_all_syndetic`, `cor_all_syndetic_via_moreira`, `lemma_all_thick_one`, `lemma_all_thick`, `theorem_t1_second_proof` |
| `Papers.arxiv_2512_09598.ThickTransferObstruction` | §3.2 `k ≥ 2` thick-cover transfer obstruction counterexample | `not_all_thick_transfer_step` |
| `Papers.arxiv_2512_09598.ExponentialPattern` | §4 proof of Theorem 1.3 (`{x, y, x^y, x * y^i : i ≤ k}`) | `lemma_log_reduction`, `prop_exp_IPStar`, `prop_exp_syndetic`, `theorem_t2_twoPow`, `theorem_t2`, `theorem_t2_cover`, `theorem_t2_fin2` |

## Upstream Reusable Contributions (`PaperLib`)

- `PaperLib.Combinatorics.CentralSet.ProductsOfSums`: Positive-integer finite sums `PNat.finsetSum`, Folkman-based additive finite sums in multiplicatively piecewise syndetic sets, Bowen's products-of-sums theorem (`Set.IsCentralSet.exists_pairwiseDisjoint_finset_prod_sum_mem`), and cross-products of `IP_{n_m}`-sets.
- `PaperLib.Combinatorics.Ramsey.IPPolynomialExt`: Bounded `IP_r*` intersection closure (`Set.IsIPrStar.inter_exists`), multiplicative thickness stabilization under `IP_r*` intersections (`Set.IsThickSet.inter_isIPrStar_pnat`), Walters' multidimensional `IP_N` integer polynomial van der Waerden theorem, and the `IP_n*` rational polynomial van der Waerden theorem (`Set.IsAddPiecewiseSyndeticSet.exists_isIPrStar_ratPolyShiftPreimage`).
