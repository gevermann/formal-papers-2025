# On the Context-Hiding Property of Shamir-Based Homomorphic Secret Sharing (`arXiv:2512.01604v1`)

Lean 4 formalization of Shuai Feng and Liang Feng Zhang, *On the Context-Hiding Property of
Shamir-Based Homomorphic Secret Sharing* (`arXiv:2512.01604v1`), verified unconditionally under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). Every definition, lemma, and
theorem in `main.tex` is formalized, including a counterexample and sharp repair for a
domain-quantification discrepancy in Definition 6 / Theorem 5 (see `## Formalization Notes` below).

## Source & Attribution

- **Title**: *On the Context-Hiding Property of Shamir-Based Homomorphic Secret Sharing*
- **Author(s)**: Shuai Feng, Liang Feng Zhang
- **Copyright**: Copyright © 2025 Shuai Feng, Liang Feng Zhang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2512.01604v1 (`arXiv:2512.01604v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Results

All declarations live in `namespace Papers.arxiv_2512_01604` and reuse upstream Shamir secret
sharing, negligible functions, and statistical distance from `Cslib`, `CslibFrontier`, and
`Mathlib`.

| Source item (`main.tex`) | Lean declaration(s) | Summary |
| :--- | :--- | :--- |
| Definition 1 (`main.tex:167-182`) | `ITHSS`, `ITHSS.outShareDist` | Information-theoretic homomorphic secret sharing scheme |
| Definition 2 (`main.tex:187-192`) | `ITHSS.IsCorrect` | Correctness for degree-$\le d$ polynomials |
| Definition 3 (`main.tex:198-200`) | `ITHSS.IsPrivate` | $t$-privacy for collusions of size $\le t$ |
| Definition 4 (`main.tex:215-231`) | `shamirParams`, `shamirITHSS`, `shamirITHSSZp`, `shamirITHSS_dec_eq`, `shamirITHSS_isCorrect`, `shamirITHSS_isPrivate` | Shamir-based IT-HSS on `Cslib.Crypto.Protocols.SecretSharing.Shamir`, Lagrange decoding, correctness ($dt < m$), and $t$-privacy |
| Definition 5 (`main.tex:247-285`) | `ContextHidingAdversary`, `contextHidingExp`, `contextHidingAdv`, `IsPerfectlyContextHiding`, `IsContextHidingFamily` | Context-hiding experiment, advantage, perfect and asymptotic context hiding |
| Remark 1 (`main.tex:289-292`) | `isPerfectlyContextHiding_of_injOn` | Injective (in particular bijective) functions on $\mathcal{D}_f$ are perfectly context-hiding |
| Theorem 1 (`main.tex:301-303`) | `shamirITHSS_perfectlyContextHiding_one`, `shamirITHSS_perfectlyContextHiding_var`, `theorem_one_zp` | Perfect context hiding for $f_0 = 1$ (any domain) and $f_1(x) = x$ ($\mathbb{F}_p$) |
| Theorem 2 (`main.tex:307-397`) | `multilinearAttackAdversary`, `multilinearAttackAdversary_adv`, `theorem_two_zp_adv`, `shamirITHSS_not_perfectlyContextHiding_multilinear`, `shamirITHSS_not_contextHiding_multilinear`, `theorem_two_zp_not_contextHiding` | Explicit Vandermonde attack with advantage $(p-1)^{d-1}/(2 p^{d-1}) \ge 1/2^d$; not context-hiding for $\prod_{i=1}^d x_i$ ($d \ge 2$) |
| Theorem 3 (`main.tex:402-453`) | `shamirITHSS_perfectlyContextHiding_power`, `theorem_three_zp` | Perfect context hiding for $f(x) = x^d$ on $\mathbb{F}_p$ |
| Theorem 4 (`main.tex:458-504`) | `shamirITHSS_perfectlyContextHiding_generalMonomial`, `theorem_four_zp` | Perfect context hiding for $\prod_{i=1}^n x_i^{d_i}$ on $(\mathbb{F}_p^*)^n$ |
| Definition 6 (`main.tex:511-523`) | `EquivTransform`, `DomainPolyEquiv`, `PolyEquiv` | Equivalence transformations; literal domain-restricted vs. global polynomial equivalence |
| Lemma 1 (`main.tex:526-555`) | `domainPolyEquiv_equivalence`, `polyEquiv_equivalence` | Reflexivity, symmetry, and transitivity of both equivalence relations |
| Theorem 5 (`main.tex:560-615`) | `theorem_equiv_literal_perfect_counterexample`, `theorem_equiv_literal_asymptotic_counterexample`, `shamirITHSS_perfectlyContextHiding_iff_of_polyEquiv`, `shamirITHSS_contextHiding_iff_of_polyEquiv`, `theorem_five_zp_perfect`, `theorem_five_zp_asymptotic` | Counterexample to literal domain-restricted Eq. (2); full biconditional under global Eq. (2) |
| Section 5 application (`main.tex:619-628`) | `affineMultilinearPoly`, `shamirITHSS_not_perfectlyContextHiding_affineMultilinear`, `shamirITHSS_not_contextHiding_affineMultilinear` | Failure of context hiding for affine transforms of $\prod_{i=1}^d x_i$ on $\mathbb{F}_p^d$ |

## Modules

- `Papers/arxiv_2512_01604.lean`: root re-export module.
- `Papers/arxiv_2512_01604/Defs.lean`: IT-HSS schemes, correctness, $t$-privacy, Shamir-based IT-HSS, context-hiding experiment and advantage, statistical-distance characterization, and Remark 1.
- `Papers/arxiv_2512_01604/Monomials.lean`: Section 4 monomial context-hiding results (Theorems 1–4).
- `Papers/arxiv_2512_01604/Polynomials.lean`: Section 5 polynomial equivalence (Definition 6, Lemma 1), counterexamples to literal Theorem 5, repaired Theorem 5, the affine-multilinear application corollary, and intended-domain joint non-vacuity witnesses (`intended_domain_joint_witness_mod7`, `intended_domain_asymptotic_witness`).

## Formalization Notes

### Domain Quantification in Definition 6 and Theorem 5 (`arXiv:2512.01604v1`)

In Definition 6 (`main.tex:511-523`), Eq. (2) (`main.tex:521`) requires the functional relation
$$g(\mathbf{x}) = \alpha\big(f((\mathbf{x} + \mathbf{c}) L + \mathbf{e}) + \beta\big) + \gamma$$
only for $\mathbf{x} \in \mathcal{D}_g$. However, in Shamir-based IT-HSS each server evaluates
$g$ at its randomized input share $\mathbf{s}_j = \mathbf{x}^{(b)} + \sum_{u=1}^t j^u \mathbf{r}_u^{(b)}$,
which ranges over all of $\mathbb{F}_p^n$ rather than remaining inside $\mathcal{D}_g$; the proof
of Theorem 5 (`main.tex:598-599`) applies Eq. (2) at these arbitrary share vectors in $\mathbb{F}_p^n$.

Under the literal domain-restricted Definition 6 (`Papers.arxiv_2512_01604.DomainPolyEquiv`),
Theorem 5 does not hold when $\mathcal{D}_g \subsetneq \mathbb{F}_p^n$:

- **Counterexample (`f` vs. `g` of degree $2$):** Take $n = 2$, $d = 2$,
  $f(x_1, x_2) = x_2^2$, $g(x_1, x_2) = x_1 x_2$, and
  $\mathcal{D}_f = \mathcal{D}_g = \{(x_1, 0) : x_1 \in \mathbb{F}_p\}$. Both $f$ and $g$ have
  total degree $2$ and vanish identically on $\mathcal{D}_g$, so $(f, \mathcal{D}_f) \equiv (g, \mathcal{D}_g)$
  via the identity transformation $S = (1, 0, 0, I_2, \mathbf{0}, \mathbf{0})$. For $(f, \mathcal{D}_f)$,
  every server output share depends solely on the random sharing polynomial of $x_2 = 0$, so
  Shamir-based IT-HSS is perfectly context-hiding. For $(g, \mathcal{D}_g)$, the Theorem 2
  Vandermonde distinguisher on $(0, 0), (1, 0) \in \mathcal{D}_g$ achieves advantage
  $(p - 1)/(2p) \ge 1/4$ whenever $t \ge 1$ and $2t < m < p$.
- **Verified Lean witnesses (under standard Lean axioms):**
  - `Papers.arxiv_2512_01604.theorem_equiv_literal_perfect_counterexample` (concrete degree-2
    correct, $1$-private Shamir IT-HSS instance over $\mathbb{F}_5$ with $m = 3, t = 1$).
  - `Papers.arxiv_2512_01604.theorem_equiv_literal_asymptotic_counterexample` (any prime
    sequence $p(\lambda) > m(\lambda) \ge 2 t(\lambda) + 1$ with $t(\lambda) \ge 1$).
- **Sharp repair (`PolyEquiv`):** Strengthening Eq. (2) to hold for all $\mathbf{x} \in \mathbb{F}_p^n$
  (`Papers.arxiv_2512_01604.PolyEquiv`, matching `main.tex:599` and coinciding with
  `DomainPolyEquiv` whenever $\mathcal{D}_g = \mathbb{F}_p^n$, as in `main.tex:619-628`) preserves
  Lemma 1 (`polyEquiv_equivalence`) and yields both the perfect and asymptotic biconditionals of
  Theorem 5 (`shamirITHSS_perfectlyContextHiding_iff_of_polyEquiv`,
  `shamirITHSS_contextHiding_iff_of_polyEquiv`) together with the affine-multilinear application
  corollary (`shamirITHSS_not_contextHiding_affineMultilinear`).

### Clarified Standing Parameter Conventions

- **Distinct nonzero Shamir evaluation points (`m < p`):** Definition 4 (`main.tex:215-229`) uses
  server evaluation points $1, \dots, m \in \mathbb{F}_p$; the formalization records the standard
  precondition $m < p$ (generalized to arbitrary `Cslib` `Shamir.Params F (Fin m)` over any
  finite field `F`) so that the evaluation points are distinct and nonzero.
- **Nontrivial privacy threshold (`1 ≤ t`):** In Theorem 2 (`main.tex:307-397`),
  the formalization makes explicit the standing Shamir threshold precondition $1 \le t$ (implicit
  in $[t] = \{1, \dots, t\}$ at `main.tex:157, 316`, since $t = 0$ adds no randomness).
