# Formalization of *On modular representations of C-recursive integer sequences* (`arXiv:2502.16928v1`)

Lean 4 formalization of the paper *On modular representations of C-recursive integer sequences* by
Mihai Prunescu and Joseph M. Shunia (`arXiv:2502.16928v1`, February 24, 2025).

## Formalization Notes

The notes below record one statement discrepancy encountered when formalizing Mihai Prunescu and
Joseph M. Shunia, *On modular representations of C-recursive integer sequences*
(`arXiv:2502.16928v1`, February 24, 2025). All main results in Sections 3 and 4 hold as stated.

---

### 1. Base Monotonicity at $m = 1$ in Corollary 2.1 (Section 2)

- **Source location**: `main.tex`, lines 142–144 (Section 2, Corollary 2.1), in
  `arXiv:2502.16928v1`.
- **Informal statement**:
  > *If the representation stated in Theorem 2.1 holds for some $c \in \mathbb{N}$ for all
  > $n \geq m$, then it holds also if we replace $c$ with any $d \geq c$ for all $n \geq m$.*
- **Mathematical analysis**:
  - **When $m \geq 2$** ($c \geq 2$, $c^{-m} < R$): the literal implication holds unconditionally
    without assuming the growth bound $t(k) < c^{k - 2}$ of Theorem 2.1. Indeed, if
    $t(k) = \lfloor c^{k^2} f(c^{-k}) \rfloor \bmod c^k$ holds for every $k \geq m$, then
    $0 \leq t(k) \leq c^k - 1$ for every $k \geq m$. For any $n \geq m \geq 2$, this bounds the
    tail $\delta_n(c) = \sum_{j=1}^\infty t(n + j) c^{-j n}$ strictly below $c^n$, forcing
    $\lfloor \delta_n(c) \rfloor = 0$ and hence $0 \leq \delta_n(d) \leq \delta_n(c) < 1$ for
    every $d \geq c$. This is proved in
    `Papers.arxiv_2502_16928.nat_eq_floor_mul_genFunEval_emod_of_ge`.
  - **When $m = 1$**: at index $n = 1$, the remainder bound $t(1 + j) \leq c^{1 + j} - 1$ no
    longer forces $\delta_1(c) < c$. Consequently, $\lfloor \delta_1(c) \rfloor$ can equal a
    positive multiple of $c$ (so the extra carry vanishes modulo $c^1 = c$), while for a larger
    base $d > c$ the smaller tail $\delta_1(d)$ satisfies $1 \leq \lfloor \delta_1(d) \rfloor < d$
    and no longer vanishes modulo $d$.
- **Counterexample at $m = 1$ (`Prerequisites.lean`)**:
  Consider the strictly positive second-order C-recursive sequence
  `Papers.arxiv_2502_16928.corBiggerBaseCounterexample` defined by $t(0) = 3$, $t(1) = 2$, and
  $t(n + 2) = t(n + 1) + t(n)$ (`3, 2, 5, 7, 12, 19, 31, ...`), with rational generating function
  $$f(z) = \frac{3 - z}{1 - z - z^2}$$
  and radius of convergence $R = \frac{\sqrt{5} - 1}{2} > \frac{1}{3}$ (satisfying all standing
  assumptions of Section 1: $t : \mathbb{N} \to \mathbb{N}$ positive, $A(0) = 3 > 0$,
  $B(0) = 1 > 0$, $\deg A = 1 < 2 = \deg B$, and $\alpha_2 = -1 \neq 0$).
  - At base $c = 3$, $3^{-1} < R$ and $t(n) = \lfloor 3^{n^2} f(3^{-n}) \rfloor \bmod 3^n$ holds
    for **every** $n \geq 1$: at $n = 1$, $3 f(1/3) = 72/5 = 14.4$ gives $14 \bmod 3 = 2 = t(1)$
    (because $\delta_1(3) = 17/5 = 3.4$ has floor $3 \equiv 0 \pmod 3$), at $n = 2, 3, 4$ it holds
    by direct evaluation, and for all $n \geq 5$ one has $t(n) < 3^{n - 2}$ so Theorem 2.1 applies.
  - At the larger base $d = 4 > 3$ and $n = 1$, $4^{-1} < R$ and
    $4 f(1/4) = 176/11 = 16$, so $\lfloor 4^{1^2} f(4^{-1}) \rfloor \bmod 4^1 = 16 \bmod 4 = 0 \neq 2 = t(1)$.
  This is proved in `Papers.arxiv_2502_16928.corBiggerBaseCounterexample_spec`.
- **Amended statements at $m = 1$ and impact on downstream results**:
  As indicated by the authors' introductory sentence (*"The following Corollary follows easily
  from Theorem 2.1"*), base monotonicity at $m = 1$ holds whenever $c$ satisfies the sufficient
  growth condition of the second part of Theorem 2.1 ($c \geq 8$, $c^{-1} < R$, and
  $t(k) < c^{k/3}$ for all $k \geq 1$), proved in
  `Papers.arxiv_2502_16928.nat_eq_floor_mul_genFunEval_emod_of_ge_one`, and more generally
  whenever the $n = 1$ tail at base $c$ is strictly less than $1$, proved in
  `Papers.arxiv_2502_16928.nat_eq_floor_mul_genFunEval_emod_of_ge_of_tail_lt_one`. Because
  Lemma 2.1 and the second part of Theorem 2.1 always produce a threshold $c_0 \geq 8$ satisfying
  that sufficient growth condition for any C-recursive sequence, Theorem 3.1, Corollary 3.1,
  Remark 3.1, and all fourteen examples in Section 4 hold unconditionally as stated.

## Source & Attribution

- **Title**: *On modular representations of C-recursive integer sequences*
- **Author(s)**: Mihai Prunescu, Joseph M. Shunia
- **Copyright**: Copyright © 2025 Mihai Prunescu, Joseph M. Shunia (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2502.16928 (`arXiv:2502.16928v1`); arXiv math.NT (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every formalizable definition, lemma, theorem, corollary, remark, and concrete sequence example in
Sections 1–4 of `arXiv:2502.16928v1` is formalized and proved unconditionally in Lean with standard
axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry` declarations, zero external
megatheorems, and zero unproven conjecture assumptions. All paper-specific declarations reside in
`namespace Papers.arxiv_2502_16928` and are exported via `Papers/arxiv-2502.16928.lean`.

One boundary refinement at $m = 1$ in Corollary 2.1 — together with an
unconditional proof for $m \geq 2$, repaired $m = 1$ monotonicity statements, and a compiling
counterexample on a positive second-order C-recursive sequence — is documented in
`## Formalization Notes`.

## Mathematical Summary & Module Mapping

Let $t : \mathbb{N} \to \mathbb{N}$ be a nonzero C-recursive sequence whose generating function
$f(z) = \sum_{n=0}^\infty t(n) z^n = A(z) / B(z)$ has integer polynomials $A, B \in \mathbb{Z}[z]$
with $B(0) > 0$, $\deg A < \deg B = d$, reflected polynomials
$\tilde{A}(x) = x^d A(1/x)$ and $\tilde{B}(x) = x^d B(1/x)$, and nonzero constant term
$\alpha_d = \tilde{B}(0) \neq 0$. Combining the generating-function floor-modulo extraction formula
with an elementary double-remainder identity (`LemmaMain`) yields an inner-correction-free
`mod-mod` representation valid for **all** integers $n \geq 1$ at any sufficiently large base
$e \geq c$:

$$t(n) = \frac{-1 - \mathrm{sign}(\alpha_d)}{2} + \frac{1}{|\alpha_d|} \left(\left(\left(-\mathrm{sign}(\alpha_d) \cdot e^{n^2} \tilde{A}(e^n)\right) \bmod \tilde{B}(e^n)\right) \bmod e^n\right).$$

| Paper section | Lean module | Key results |
|:--- |:--- |:--- |
| §2 Technical preparations | `Papers/arxiv-2502.16928/Prerequisites.lean` | Generating-function convergence radius and evaluation (`genFunRadius`, `genFunEval`); geometric growth bound `‖t n‖ < g ^ (n + 1)` (`exists_norm_lt_pow_succ_of_isCFinite`); floor-modulo extraction (`nat_eq_floor_mul_genFunEval_emod_of_lt_pow_sub_two`, `nat_eq_floor_mul_genFunEval_emod_of_lt_rpow_div_three`); base monotonicity for $m \geq 2$ and $m = 1$ plus $m = 1$ counterexample (`nat_eq_floor_mul_genFunEval_emod_of_ge`, `nat_eq_floor_mul_genFunEval_emod_of_ge_one`, `corBiggerBaseCounterexample_spec`); double-remainder reduction (`emod_emod_eq_abs_mul_of_neg`, `neg_emod_emod_eq_mul_one_add_of_pos`). |
| §1 Div-mod bridge & §3 Applications | `Papers/arxiv-2502.16928/Applications.lean` | Rational generating-function div-mod representation (`exists_divMod_of_rational_genFun`); modular-arithmetic shortcut (`exists_ge_modMod_of_eventually_divMod`); negative, positive, and unified `mod-mod` theorems (`exists_modMod_of_coeff_zero_neg`, `exists_modMod_of_coeff_zero_pos`, `exists_ge_modMod_one_formula`); geometric shift $s(n) = t(n) + h^{n+1}$ for signed sequences $t : \mathbb{N} \to \mathbb{Z}$ (`exists_shift_pow_succ_modMod_of_int_genFun`). |
| §4 Examples | `Papers/arxiv-2502.16928/Examples.lean` | Uniform $n \geq 1$ proofs of all 14 concrete examples: Fibonacci (`fib_eq_modMod`), Lucas (`lucas_eq_modMod`), Pell (`pell_eq_modMod`), Pell–Lucas (`pellLucas_eq_modMod`), naturals (`natCast_eq_modMod`), all-twos (`allTwos_eq_modMod`), Mersenne (`mersenne_eq_modMod`), $2^n + 1$ (`two_pow_add_one_eq_modMod`), Pell's equation $X^2 - k Y^2 = 1$ and $k = 7$ fundamental solution $(8, 3)$ (`pell_x_eq_divMod`, `pell_y_eq_divMod`, `isFundamental_pellSevenFund`, `pellSeven_x_eq_modMod`, `pellSeven_y_eq_modMod`), signed Lucas sequences `A088137` and `A002249` (`gaussianFib_eq_modMod`, `lucasOneTwo_eq_modMod`), Tribonacci (`tribonacci_eq_modMod`), Padovan (`padovan_eq_modMod`), and Narayana's cows (`narayanaCows_eq_modMod`). |
| Umbrella export | `Papers/arxiv-2502.16928.lean` | Public re-export of `Prerequisites`, `Applications`, and `Examples`. |
