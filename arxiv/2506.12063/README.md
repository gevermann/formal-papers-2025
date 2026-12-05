# On the Density of Prime Imbalances in the Unit Interval (`arXiv:2506.12063v1`)

Lean 4 formalization of Paul Alexander Bilokon, *On the Density of Prime Imbalances in the Unit Interval* (`arXiv:2506.12063v1`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

Theorems 1–3, Lemmas 1–3, Remark 1, and Remark 2 are proved unconditionally under standard Lean axioms. Theorem 4 (`main__2_.tex:168–179`) is not proved in its stated $O((1/\varepsilon)\log(1/\varepsilon))$ form: its proof's worst-case $O(\varepsilon^{-1/2}\log(1/\varepsilon))$ bound is shown not to hold as stated by `not_complexity_proof_bound_sqrt_log`, and unconditional PNT complexity bounds are proved in `primeImbalance_search_bound_of_pnt` and `primeImbalance_search_bound_of_pnt_uniform`; no downstream results depend on Theorem 4.

## Formalization Notes

Notes on statement and proof discrepancies encountered when formalizing Paul Alexander Bilokon, *On the Density of Prime Imbalances in the Unit Interval* (`arXiv:2506.12063v1`, `main__2_.tex`). All Lean 4 results below are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), and no downstream results in the paper depend on Theorem 4.

### 1. Search Complexity Bounds (Theorem 4, `main__2_.tex` lines 168–179)

- **Source statement (`arXiv:2506.12063v1`, `main__2_.tex` lines 168–173)**: Theorem 4 states that for any $t \in (0, 1)$ and $\varepsilon > 0$, the algorithm from Theorem 3 finds suitable primes $p, q$ with $\max(p, q) \le N$ where
  $$N = O\left(\frac{1}{\varepsilon} \log\frac{1}{\varepsilon}\right).$$
- **Proof claims (`main__2_.tex` lines 175–179)**:
  - Line 176 deduces from $\frac{\log^2 N}{N^2} < \varepsilon$ in the proof of Lemma 3 that $N > \sqrt{\frac{\log^2 N}{\varepsilon}}$, and claims that solving this implicit equation yields $N = O\left(\frac{1}{\sqrt{\varepsilon}} \log\frac{1}{\varepsilon}\right)$ in the worst case.
  - Line 178 claims that for the targeted method, the search requires $N = O(1 / \varepsilon)$ in most cases.
- **Discrepancy and mathematical analysis**:
  1. **Refutation of the proof's worst-case $O((1/\sqrt{\varepsilon})\log(1/\varepsilon))$ bound (`main__2_.tex` line 176)**: The worst-case bound $N = O\left(\frac{1}{\sqrt{\varepsilon}} \log\frac{1}{\varepsilon}\right)$ does not hold even at the fixed target $t = 1 / 3$ (where $r = (1 + t)/(1 - t) = 2$). Because $2q$ is never prime for prime $q$, every prime pair $p > q$ satisfies $|p - 2q| \ge 1$. Consequently,
     $$\left|\frac{p - q}{p + q} - \frac{1}{3}\right| = \frac{2|p - 2q|}{3(p + q)} > \frac{1}{3p},$$
     forcing $p > \frac{1}{3\varepsilon}$ (and hence $\max(p, q) > \frac{1}{3\varepsilon}$). Since $\frac{1}{3\varepsilon}$ grows strictly faster than $\frac{1}{\sqrt{\varepsilon}} \log\frac{1}{\varepsilon}$ as $\varepsilon \to 0^+$, no constant $C > 0$ satisfies $\max(p, q) \le C \varepsilon^{-1/2} \log(1 / \varepsilon)$ for all small $\varepsilon > 0$.
  2. **Lower bound as $t \to 1^-$ and uniform $o(1/\varepsilon)$ obstruction**: Along $\varepsilon = (1 - t) / 2$ as $t \to 1^-$, any valid prime pair satisfies $p > \frac{4}{3\varepsilon} - 2$, ruling out any uniform $o(1 / \varepsilon)$ bound over $t \in (0, 1)$ as well as any search bound independent of $t$ for fixed $\varepsilon$. (A uniform-in-$t$ bound $N(\varepsilon)$ does exist when $N(\varepsilon)$ is allowed to grow faster than $1 / \varepsilon$, as proved below.)
  3. **Status of the stated $O((1/\varepsilon)\log(1/\varepsilon))$ bound (`main__2_.tex` lines 168–173)**: The stated theorem bound $N = O\left(\frac{1}{\varepsilon} \log\frac{1}{\varepsilon}\right)$ is unproved in the paper and remains open in analytic number theory. Guaranteeing a prime $p$ within relative error $O(\varepsilon)$ of $rq$ at height $O\left(\frac{1}{\varepsilon}\log\frac{1}{\varepsilon}\right)$ would require prime gaps $p_{n+1} - p_n = O(\log p_n)$, which fails infinitely often by Westzynthius's theorem (*Comment. Phys.-Math. Soc. Sci. Fenn.* 5 (1931), no. 25, 1–37), and even the existential complexity bound exceeds both Baker–Harman–Pintz $O_t(\varepsilon^{-40/19})$ unconditionally (*Proc. London Math. Soc.* 83 (2001), 532–562) and the Riemann Hypothesis bound $O_t(\varepsilon^{-2} \log^2(1 / \varepsilon))$.
  4. **Unconditional classical-PNT complexity bounds**: Using the de la Vallée Poussin Prime Number Theorem error term $|\vartheta(x) - x| \le C x \exp(-c \sqrt{\log x})$ together with Bertrand's postulate (Theorem 2), unconditional complexity bounds $\max(p, q) \le C_1 \exp\bigl(C_2 (\log(1 / \varepsilon))^2\bigr)$ hold both pointwise for each fixed $t \in (0, 1)$ and uniformly over all $t \in (0, 1)$.
- **Lean formalization (`Papers/arxiv_2506_12063/ExamplesAndBounds.lean`)**:
  - `Papers.arxiv_2506_12063.primeImbalance_lower_bound_at_one_third`: proves $p > \frac{1}{3\varepsilon}$ for all primes $p > q$ with $|(p - q)/(p + q) - 1 / 3| < \varepsilon$.
  - `Papers.arxiv_2506_12063.not_complexity_proof_bound_sqrt_log`: unconditionally refutes the $O\left(\frac{1}{\sqrt{\varepsilon}} \log\frac{1}{\varepsilon}\right)$ worst-case bound from line 176.
  - `Papers.arxiv_2506_12063.primeImbalance_lower_bound_near_one`: proves $p > \frac{4}{3\varepsilon} - 2$ along $\varepsilon = (1 - t) / 2$ for $t \in (0, 1)$.
  - `Papers.arxiv_2506_12063.primeImbalance_search_bound_of_pnt`: proves $\max(p, q) \le C_1 \exp\bigl(C_2 (\log(1 / \varepsilon))^2\bigr)$ pointwise for each fixed $t \in (0, 1)$.
  - `Papers.arxiv_2506_12063.primeImbalance_search_bound_of_pnt_uniform`: proves $\max(p, q) \le C_1 \exp\bigl(C_2 (\log(1 / \varepsilon))^2\bigr)$ uniformly over all $t \in (0, 1)$.

### 2. Intermediate Algebraic Identities and Short-Interval Primes (Lemma 2, `main__2_.tex` lines 61–79)

- **Source text (`arXiv:2506.12063v1`, `main__2_.tex` lines 61–79)**: The statement of Lemma 2 (lines 61–63) holds unconditionally as written, while its proof has two discrepancies:
  1. **Incorrect intermediate algebraic identities (`main__2_.tex` lines 73–74)**: On lines 73–74, the intermediate expressions
     $$\left|\frac{(p - qr)(q + qr) + qr(q - p)}{(p + q)(qr + q)}\right| \quad \text{and} \quad \frac{q|p - qr|}{(p + q)(qr + q)} \cdot |2qr + q - p|$$
     are algebraically unequal to $\left|\frac{p - q}{p + q} - t\right|$: expanding the numerator of $\frac{p - q}{p + q} - \frac{qr - q}{qr + q}$ gives $2q(p - qr)$, not $(p - qr)(q + qr) + qr(q - p) = q(p - qr^2)$. At $(p, q) = (3, 2)$ and $t = 1 / 3$ ($r = 2$), the true error is $2 / 15$, whereas lines 73 and 74 evaluate to $1 / 3$ and $7 / 15$, respectively. With the exact numerator $2q(p - qr)$, one obtains the sharper bound $\left|\frac{p - q}{p + q} - t\right| \le 2\delta < 3\delta$.
  2. **Attribution of short-interval prime existence (`main__2_.tex` line 68)**: Line 68 attributes arbitrarily small relative prime intervals $[qr - qr\delta, qr + qr\delta]$ to "Bertrand's postulate and its refinements"; Bertrand's postulate (Theorem 2) gives fixed relative width $(n, 2n)$, whereas arbitrarily small relative prime intervals $(x(1 - \delta), x(1 + \delta)]$ follow from the de la Vallée Poussin Prime Number Theorem.
- **Lean formalization (`Papers/arxiv_2506_12063/Basic.lean`, `Density.lean`, and `ExamplesAndBounds.lean`)**:
  - `Papers.arxiv_2506_12063.lemma2_proof_algebra_counterexample`: verifies at $(p, q) = (3, 2)$ and $t = 1 / 3$ ($r = 2$) that the true error is $2 / 15$ while lines 73 and 74 evaluate to $1 / 3$ and $7 / 15$.
  - `Papers.arxiv_2506_12063.primeImbalance_sub_target_eq` and `Papers.arxiv_2506_12063.abs_primeImbalance_sub_target_lt`: prove the exact corrected identity $\frac{p - q}{p + q} - t = \frac{2q(p - qr)}{(p + q)(qr + q)}$ and the bound $\left|\frac{p - q}{p + q} - t\right| < 3\delta$ (via $\le 2\delta$).
  - `Papers.arxiv_2506_12063.exists_prime_in_rel_interval` and `Papers.arxiv_2506_12063.exists_prime_in_rel_interval_explicit`: establish short-interval prime existence from the de la Vallée Poussin Prime Number Theorem, yielding `Papers.arxiv_2506_12063.targeted_construction`.

### 3. Average-Spacing Heuristic in Direct Search (Lemma 3, `main__2_.tex` lines 81–93)

- **Source text (`arXiv:2506.12063v1`, `main__2_.tex` lines 81–93)**: The statement of Lemma 3 (lines 81–83) holds unconditionally as written, while lines 88–92 of its proof deduce $\varepsilon$-density of $S_N$ in $(0, 1)$ from cardinality $(N / (2 \log N))^2$ and average spacing $O(\log^2 N / N^2)$ (alongside the self-referential expression $N_0 = \lceil (2 \log N_0 / \varepsilon)^{1/2} \rceil$).
- **Note**: A lower bound on cardinality or an upper bound on average spacing of a subset of $(0, 1)$ does not imply $\varepsilon$-density without equidistribution; for instance, for every integer $M \ge 2$, the $M$-element subset $\{k / (2M) : 1 \le k \le M\} \subset (0, 1)$ has consecutive spacing $1 / (2M)$ while every element lies at distance at least $1 / 4$ from $3 / 4$.
- **Lean formalization (`Papers/arxiv_2506_12063/Density.lean` and `ExamplesAndBounds.lean`)**:
  - `Papers.arxiv_2506_12063.direct_search_guarantee`: proves the statement of Lemma 3 unconditionally by taking $N_0 = p$ from `Papers.arxiv_2506_12063.targeted_construction`.
  - `Papers.arxiv_2506_12063.average_spacing_not_imply_dense_counterexample`: formalizes the $M$-point counterexample showing that cardinality and average-spacing bounds alone do not imply density in $(0, 1)$.

## Source & Attribution

- **Title**: *On the Density of Prime Imbalances in the Unit Interval*
- **Author(s)**: Paul Alexander Bilokon
- **Copyright**: Copyright © 2025 Paul Alexander Bilokon (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2506.12063 (`arXiv:2506.12063v1`); arXiv math.GM (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Overview & Scope

Let
$$S = \left\{\frac{p - q}{p + q} : p, q \text{ are primes with } p > q\right\} \subset (0, 1).$$
The formalization establishes that $S$ is dense in the open unit interval $(0, 1)$ (and hence $\overline{S} = [0, 1]$ in $\mathbb{R}$), together with all preliminary estimates, constructive density statements, worked numerical examples, unconditional classical-PNT complexity bounds, and counterexamples to invalid proof steps in `arXiv:2506.12063v1` (`main__2_.tex`).

### Module Structure (`namespace Papers.arxiv_2506_12063`)

1. **`Papers/arxiv_2506_12063/Basic.lean`**:
   - `primeImbalance` (`primeImbalance_def`, `primeImbalance_apply`), `primeImbalance_pos`, `primeImbalance_lt_one`, and `primeImbalance_mem_Ioo`: normalized difference $(p - q)/(p + q)$ and its bounds in $(0, 1)$ for $0 < q < p$.
   - `primeImbalances` (`primeImbalances_def`, `mem_primeImbalances_iff`, `primeImbalance_mem_primeImbalances`), `primeImbalances_subset_Ioo`, and `primeImbalances_nonempty`: $S = \{(p - q)/(p + q) : p, q \text{ prime}, p > q\} \subseteq (0, 1)$ (Equation (1)).
   - `truncatedPrimeImbalances` (`truncatedPrimeImbalances_def`, `mem_truncatedPrimeImbalances_iff`, `truncatedPrimeImbalances_mono`, `truncatedPrimeImbalances_subset_primeImbalances`, `truncatedPrimeImbalances_finite`): finite approximation $S_N$ restricting primes to $p, q \le N$.
   - `targetPrimeRatio` (`targetPrimeRatio_def`, `targetPrimeRatio_apply`, `one_lt_targetPrimeRatio`, `targetPrimeRatio_pos`, `imbalance_eq_target_of_mul`): target ratio $r = (1 + t)/(1 - t)$ for $t \in (0, 1)$.
   - `primeImbalance_sub_target_eq` and `abs_primeImbalance_sub_target_lt`: exact error identity $(p - q)/(p + q) - t = \frac{2q(p - qr)}{(p + q)(qr + q)}$ and the bound $|(p - q)/(p + q) - t| < 3\delta$ (proved via $\le 2\delta$) whenever $|p - qr| \le \delta qr$ for $t \in (0, 1)$, $q > 0$, and $\delta > 0$.
   - `bertrand_postulate` (Theorem 2): for every integer $n \ge 2$, there exists a prime $p$ with $n < p < 2n$.
   - `primeCounting_ge_div_two_mul_log` (Lemma 1): for every real $x \ge 25$, $\pi(x) \ge \frac{x}{2 \log x}$.

2. **`Papers/arxiv_2506_12063/Density.lean`**:
   - `exists_prime_in_rel_interval_explicit` and `exists_prime_in_rel_interval`: explicit threshold and asymptotic short-interval prime existence from the de la Vallée Poussin Prime Number Theorem guaranteeing a prime $p \in (x(1 - \delta), x(1 + \delta)]$ with $|p - x| \le \delta x$.
   - `targeted_construction_for_large_prime` and `targeted_construction` (Lemma 2): for any $t \in (0, 1)$ ($t \ne 1$) and $\varepsilon > 0$, for all sufficiently large $N$ there exist primes $p > q$ with $q \le N$ and $|(p - q)/(p + q) - t| < \varepsilon$.
   - `direct_search_guarantee` and `exists_mem_truncatedPrimeImbalances_dist_lt` (Lemma 3): existence of $N_0$ such that $S_{N_0}$ intersects $(t - \varepsilon, t + \varepsilon)$.
   - `findPrimeImbalance`, `findPrimeImbalance_sound`, and `findPrimeImbalance_complete`: terminating computable search procedure over pairs $(p, q)$ with $p, q \le N$ for rational targets $t \in (0, 1)$ and tolerances $\varepsilon > 0$.
   - `constructive_density` (Theorem 3): constructive approximation of any $t \in (0, 1)$ within $\varepsilon > 0$ by prime imbalances.
   - `primeImbalances_dense_Ioo`, `dense_primeImbalances_Ioo`, and `primeImbalances_closure_eq` (Theorem 1): topological density $(0, 1) \subseteq \overline{S}$ and $\overline{S} = [0, 1]$.

3. **`Papers/arxiv_2506_12063/ExamplesAndBounds.lean`**:
   - `example1_first_candidate` and `example1_witness`: verification of Remark 1 (Example 1: $t = 1/3$, $\varepsilon = 0.01$, rejected pair $(37, 17)$ with error $1/27$, and witness $(59, 29)$ with error $1/132 < 1/100$).
   - `example2_rejected_candidates` and `example2_witness`: verification of Remark 2 (Example 2: $t = 0.1$, $\varepsilon = 0.01$, all five rejected pairs $(13, 11)$, $(53, 41)$, $(73, 61)$, $(89, 71)$, $(127, 101)$, and witness $(181, 151)$ with error $4/415 < 1/100$).
   - `primeImbalance_search_bound_of_pnt` and `primeImbalance_search_bound_of_pnt_uniform` (Theorem 4): unconditional classical-PNT bounds $\max(p, q) \le C_1 \exp\bigl(C_2 (\log(1/\varepsilon))^2\bigr)$, proved both pointwise for fixed $t \in (0, 1)$ and uniformly over all $t \in (0, 1)$.
   - `primeImbalance_lower_bound_at_one_third` and `not_complexity_proof_bound_sqrt_log`: lower bound $p > 1/(3\varepsilon)$ at $t = 1/3$ and unconditional refutation of the $O(\varepsilon^{-1/2}\log(1/\varepsilon))$ worst-case complexity bound claimed in the proof of Theorem 4.
   - `primeImbalance_lower_bound_near_one`: lower bound $p > \frac{4}{3\varepsilon} - 2$ along $\varepsilon = (1 - t)/2$ as $t \to 1^-$.
   - `lemma2_proof_algebra_counterexample`: counterexample at $(p, q) = (3, 2)$, $t = 1/3$ ($r = 2$) refuting the intermediate algebraic expressions on lines 73–74 of Lemma 2's proof.
   - `average_spacing_not_imply_dense_counterexample`: counterexample showing that cardinality and average-spacing bounds alone do not imply density in $(0, 1)$ (Lemma 3 proof heuristic).

## Formalization Context

- **Theorem 4 proof (`main__2_.tex:176`, `arXiv:2506.12063v1`) — `Papers.arxiv_2506_12063.not_complexity_proof_bound_sqrt_log`**: Unconditionally refutes the proof's worst-case bound $N = O(\varepsilon^{-1/2} \log(1/\varepsilon))$ via the lower bound $p > 1/(3\varepsilon)$ at $t = 1/3$ (`Papers.arxiv_2506_12063.primeImbalance_lower_bound_at_one_third`). The stated $O((1/\varepsilon)\log(1/\varepsilon))$ bound (`main__2_.tex:168–173`) is unproved and remains open, while unconditional classical-PNT complexity bounds are proved in `Papers.arxiv_2506_12063.primeImbalance_search_bound_of_pnt` and `Papers.arxiv_2506_12063.primeImbalance_search_bound_of_pnt_uniform`.
- **Lemma 2 proof (`main__2_.tex:73–74`, `arXiv:2506.12063v1`) — `Papers.arxiv_2506_12063.lemma2_proof_algebra_counterexample`**: Refutes the intermediate algebraic equalities at $(p, q) = (3, 2)$ and $t = 1/3$ ($r = 2$), where lines 73 and 74 evaluate to $1/3$ and $7/15$ rather than the true error $2/15$. The statement of Lemma 2 holds unconditionally (`Papers.arxiv_2506_12063.targeted_construction`) via the exact identity `Papers.arxiv_2506_12063.primeImbalance_sub_target_eq` and de la Vallée Poussin short-interval prime existence (`Papers.arxiv_2506_12063.exists_prime_in_rel_interval`).
- **Lemma 3 proof (`main__2_.tex:88–92`, `arXiv:2506.12063v1`) — `Papers.arxiv_2506_12063.average_spacing_not_imply_dense_counterexample`**: Refutes the deduction of $\varepsilon$-density in $(0, 1)$ from cardinality and average-spacing bounds without equidistribution, while Lemma 3 itself holds unconditionally (`Papers.arxiv_2506_12063.direct_search_guarantee`).
- **Downstream results not formalized (depend on Theorem 4)**: None.

For full mathematical details, see `## Formalization Notes`.
