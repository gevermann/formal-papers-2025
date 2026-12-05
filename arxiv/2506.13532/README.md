# Formalization of `arXiv:2506.13532v4`

Lean 4 formalization of Jared Kettinger, *A Generalized Davenport Constant of the Second Kind* (`arXiv:2506.13532v4`, `arXiv math.AC`, 2026).

## Formalization Notes

1. **Theorem 2.2 (`main.tex:601–607`, `arXiv:2506.13532v4`)**: Uses $\psi_n(n)$ (typo for $\psi_d(n)$) and $(d/q)$ instead of $(\mathrm{disc}(K)/q)$; disproved at $d = -1, n = 2$ by `Papers.arxiv_2506_13532.cohn_formula_raw_d_counterexample` and amended in `Papers.arxiv_2506_13532.card_pic_quadraticSuborder_eq`.
2. **Example 2.8 (`main.tex:680–682`, `arXiv:2506.13532v4`)**: Claims $\gcd\{n_1, \dots, n_{p-1}\} \in \{n_i\}$ suffices for $\mathbb{Z}[n_1\zeta_p, \dots, n_{p-1}\zeta_p^{p-1}]$ to be Galois-invariant; disproved at $p = 5$ with weights $(2, 4, 4, 4)$ by `Papers.arxiv_2506_13532.not_isGaloisInvariant_cyclotomicFiveOrder` and amended for uniform scalars in `Papers.arxiv_2506_13532.isGaloisInvariant_cyclotomicScalarOrder`.
3. **Example 3.9 (`main.tex:849–851`, `arXiv:2506.13532v4`)**: Writes $\mathcal{P}^4 = (325 + 42\sqrt{-14})$ and states $z = 325 + 42\sqrt{-14}$ generates $\mathbb{F}_{11}[\hat{\omega}]^\times$, making $11z^{11}$ irreducible and $\rho(11^2 \cdot 19^{44}) \ge 23 = 1 + 11\rho(\mathbb{Z}[\sqrt{-14}])$. In fact $\mathcal{P}^4 = (325 - 42\sqrt{-14})$, $\overline{\mathcal{P}}^4 = (z)$, $z^6 \equiv 2 \pmod{11}$ (`orderOf` divides $60$), $11z^{11} = z^6(11z^5)$ is reducible (`Papers.arxiv_2506_13532.not_irreducible_eleven_mul_z325_pow_eleven`), and $\rho(11^2 \cdot 19^{44}) = 23/2 < 23$ (`Papers.arxiv_2506_13532.elementElasticity_eleven_sq_mul_nineteen_pow_eq`).

Three localized mathematical discrepancies remain in Jared Kettinger, *A Generalized Davenport Constant of the Second Kind* (`arXiv:2506.13532v4`, `main.tex`) between the stated claims and the actual mathematical facts under the paper's standing hypotheses (the earlier off-by-one typo $\bar{D}(\mathbb{Z}[p\omega]) = p$ in Theorem 3.2 was fixed to $p + 1$ by the author in `v4`). Each remaining discrepancy is accompanied in `Papers/arxiv-2506.13532/` by a `sorry`-free Lean 4 counterexample theorem proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) together with the amended statement and downstream proofs.

---

### 1. Theorem 2.2: Cohn's Picard Cardinality Formula (`main.tex:601–607`)

- **Source location**: `main.tex` lines 601–607 (`arXiv:2506.13532v4`, Section 2, Theorem 2.2).
- **Note**:
  1. The formula writes $\psi_n(n)$ where the notation $\psi_d(n)$ from Theorem 2.2's definition is intended.
  2. The Euler-product factor is written with the Kronecker symbol $\left(\frac{d}{q}\right)$ for squarefree $d$, rather than $\left(\frac{\mathrm{disc}(\mathbb{Q}(\sqrt{d}))}{q}\right)$. When $d \not\equiv 1 \pmod{4}$ (so $\mathrm{disc}(\mathbb{Q}(\sqrt{d})) = 4d$), the factor at $q = 2$ differs whenever $d \equiv 3, 7 \pmod{8}$.
- **Counterexample (`d = -1, n = 2`)**: For $K = \mathbb{Q}(i)$ ($h_K = 1$, $U(\mathbb{Z}[i]) / U(\mathbb{Z}[2i])$ of index $2$, $\mathrm{disc}(K) = -4$), we have $\mathbb{Z}[2i] = \mathbb{Z} + 2\mathbb{Z}[i]$ and $|\mathrm{Cl}(\mathbb{Z}[2i])| = 1$. Using $\left(\frac{-4}{2}\right) = 0$ gives $\frac{1 \cdot 2(1 - 0)}{2} = 1$, whereas substituting $\left(\frac{-1}{2}\right) = 1$ gives $\frac{1 \cdot 2(1 - 1/2)}{2} = \frac{1}{2} \neq 1$.
- **Lean declarations (`Papers.arxiv_2506_13532`, [`QuadraticOrdersAndPrimes.lean`](Papers/arxiv_2506_13532/QuadraticOrdersAndPrimes.lean))**:
  - Counterexample: `cohn_formula_raw_d_counterexample`
  - Amended theorem: `card_pic_quadraticSuborder_eq`

---

### 2. Example 2.8: Non-Uniform Cyclotomic Order Invariance (`main.tex:680–682`)

- **Source location**: `main.tex` lines 680–682 (`arXiv:2506.13532v4`, Section 2, Example 2.8).
- **Note**: The example claims that for a rational prime $p$ and positive integers $n_1, \dots, n_{p-1}$, the condition $\gcd\{n_1, \dots, n_{p-1}\} \in \{n_1, \dots, n_{p-1}\}$ implies that $\mathbb{Z}[n_1\zeta_p, n_2\zeta_p^2, \dots, n_{p-1}\zeta_p^{p-1}] \subseteq \mathbb{Q}(\zeta_p)$ is Galois-invariant. In fact, $\mathbb{Q}(\zeta_p)$-automorphisms $\zeta_p \mapsto \zeta_p^k$ permute the integral basis $\{\zeta_p, \dots, \zeta_p^{p-1}\}$ (up to sum-$0$ relations), so invariance requires equal weights $n_1 = \dots = n_{p-1}$ rather than merely containing their $\gcd$.
- **Counterexample (`p = 5`, weights `(2, 4, 4, 4)`)**: In $\mathbb{Q}(\zeta_5)$, $\gcd\{2, 4, 4, 4\} = 2 \in \{2, 4, 4, 4\}$. In the power basis $\{1, \zeta_5, \zeta_5^2, \zeta_5^3\}$ of $\mathbb{Z}[\zeta_5]$ (using $\zeta_5^4 = -1 - \zeta_5 - \zeta_5^2 - \zeta_5^3$), every element of $\mathcal{O} = \mathbb{Z}[2\zeta_5, 4\zeta_5^2, 4\zeta_5^3, 4\zeta_5^4]$ has $\zeta_5^2$-coordinate divisible by $4$, whereas the Galois automorphism $\zeta_5 \mapsto \zeta_5^2$ maps $2\zeta_5 \in \mathcal{O}$ to $2\zeta_5^2 \notin \mathcal{O}$.
- **Lean declarations (`Papers.arxiv_2506_13532`, [`GaloisInvariantOrders.lean`](Papers/arxiv_2506_13532/GaloisInvariantOrders.lean))**:
  - Counterexample: `cyclotomicFive_weights_gcd_mem`, `not_isGaloisInvariant_cyclotomicFiveOrder`
  - Uniform-scalar amendment: `cyclotomicScalarOrder`, `cyclotomicScalarOrder_eq_intAddMulOrder`, `isGaloisInvariant_cyclotomicScalarOrder`

---

### 3. Example 3.9: Non-UFD Example $\mathbb{Z}[\sqrt{-14}]$ and $\mathbb{Z}[11\sqrt{-14}]$ (`main.tex:849–851`)

- **Source location**: `main.tex` lines 849–851 (`arXiv:2506.13532v4`, Section 3, Example 3.9).
- **Note**: With $\mathcal{P} = (19, 9 + \sqrt{-14}) \subseteq \mathbb{Z}[\sqrt{-14}]$ and $z = 325 + 42\sqrt{-14}$:
  1. The preprint writes $\mathcal{P}^4 = (325 + 42\sqrt{-14})$, whereas $9 + \sqrt{-14} \equiv 0 \pmod{\mathcal{P}}$ gives $z = 325 + 42\sqrt{-14} \equiv 325 - 42\cdot 9 = -53 \not\equiv 0 \pmod{19}$. In fact, $\mathcal{P}^4 = (325 - 42\sqrt{-14})$ and $\overline{\mathcal{P}}^4 = (325 + 42\sqrt{-14})$.
  2. The preprint states that $z = 325 + 42\sqrt{-14}$ generates $\mathbb{F}_{11}[\hat{\omega}]^\times \cong (\mathcal{O}_K / (11))^\times$ (of order $120$), so $11z^{11}$ is irreducible in $\mathbb{Z}[11\sqrt{-14}]$ and $\rho(11^2 \cdot 19^{44}) \ge 23 = 1 + 11\rho(\mathbb{Z}[\sqrt{-14}])$. In reality, $z \equiv 6 + 9\sqrt{-14} \pmod{11}$ satisfies $z^6 \equiv 2 \pmod{11}$, so the multiplicative order of $z \bmod 11$ divides $60 < 120$, $z^6 \in \mathbb{Z}[11\sqrt{-14}]$, and $11z^{11} = z^6 \cdot (11z^5)$ is reducible in $\mathbb{Z}[11\sqrt{-14}]$. Consequently, $11^2 \cdot 19^{44}$ factors into $4$ irreducibles $(11z^5)(11\bar{z}^5)(z^6)(\bar{z}^6)$ as well as $46$ irreducibles $11^2 \cdot 19^{44}$, and its exact elasticity in $\mathbb{Z}[11\sqrt{-14}]$ is $\frac{23}{2} < 23$.
- **Lean declarations (`Papers.arxiv_2506_13532`, [`NonUfdQuadraticExample.lean`](Papers/arxiv_2506_13532/NonUfdQuadraticExample.lean))**:
  - Amended ideal powers: `idealP14_pow_four_eq`, `idealP14Bar_pow_four_eq`, `idealP14_pow_four_ne_add`
  - Modular order & subproduct counterexamples: `z325_pow_mod_eleven`, `z325_pow_mem_quadraticSuborder_iff`, `hasSubsetSubprod_z325_eleven`, `zpowers_z325_mod_eleven_ne_top`
  - Reducibility & exact elasticity computation: `not_irreducible_eleven_mul_z325_pow_eleven`, `elementElasticity_eleven_sq_mul_nineteen_pow_eq`

## Source & Attribution

- **Title**: *A Generalized Davenport Constant of the Second Kind*
- **Author(s)**: Jared Kettinger
- **Copyright**: Copyright © 2026 Jared Kettinger (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2506.13532 (`arXiv:2506.13532`); arXiv math.AC (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) section are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Scope

- **Compiled TeX coverage**: Formalizes every compiled definition, construction, lemma, proposition, theorem, corollary, and arithmetic example in `main.tex` (`arXiv:2506.13532v4`, `arXiv math.AC`, updated 2026-02-20) inside `namespace Papers.arxiv_2506_13532`, using canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers.
- **Formalization notes**: Three localized discrepancies in `arXiv:2506.13532v4` (Theorem 2.2, Example 2.8, and Example 3.9) are formalized with explicit counterexamples and amended statements proved under standard Lean axioms; the earlier off-by-one discrepancy in Theorem 3.2 was resolved by the author in `v4`. See [Formalization Notes](#formalization-notes) and the summary below.

## Module Map

| Module | Sections / Topics | Source Scope (`main.tex`) |
|:--- |:--- |:--- |
| [`Papers/arxiv-2506.13532.lean`](Papers/arxiv_2506_13532/) | Root export umbrella | All sections |
| [`DavenportDefs.lean`](Papers/arxiv_2506_13532/DavenportDefs.lean) | Davenport constants, subgroup Davenport, elasticity, generalized & closure Davenport $\bar{D}$ | Sec. 1, Defs. 1.1–1.3, 1.6–1.7 |
| [`RingOfIntegersOrderDefs.lean`](Papers/arxiv_2506_13532/RingOfIntegersOrderDefs.lean) | Ring-of-integers elasticity, UFD/Carlitz remarks, order units & BFM API | Sec. 1, Thm. 1.4, Def. 1.7 |
| [`QuadraticOrdersAndPrimes.lean`](Papers/arxiv_2506_13532/QuadraticOrdersAndPrimes.lean) | $\mathbb{Z}[n\omega_d]$, Cohn's Picard formula, $h=1$ ($d < -3$) lemmas, prime lifting & pull-down | Sec. 2 (Thm. 2.2), Sec. 3 (Lemmas 3.1, 3.4) |
| [`OmegaAndIntroExamples.lean`](Papers/arxiv_2506_13532/OmegaAndIntroExamples.lean) | Geroldinger's $\omega$-invariant, $\mathbb{Z}[\sqrt{-49}]$ example, $(5) \subseteq \mathbb{Z}[i]$ example | Sec. 1, Exs. 1.5, 1.8 |
| [`GaloisInvariantOrders.lean`](Papers/arxiv_2506_13532/GaloisInvariantOrders.lean) | Galois-invariant orders, normal integral bases, cyclotomic orders | Sec. 2, Def. 2.6, Prop. 2.7, Ex. 2.8 |
| [`OrderExamples.lean`](Papers/arxiv_2506_13532/OrderExamples.lean) | No NIB in $\mathbb{Q}(i)$; non-Galois-invariant $\mathbb{Z}[\alpha]$ in $\mathbb{Q}[X]/(X^6 + 3)$ | Sec. 2, Exs. 2.9, 2.10 |
| [`FiniteElasticity.lean`](Papers/arxiv_2506_13532/FiniteElasticity.lean) | Irreducibility criteria, away-from-conductor bound, finite/infinite elasticity, $\mathbb{Z}[3i]$ vs. $\mathbb{Z}[5i]$ | Sec. 2, Lem. 2.1, Thm. 2.3, Por. 2.4, Ex. 2.5, Thm. 2.11 |
| [`QuadraticDavenport.lean`](Papers/arxiv_2506_13532/QuadraticDavenport.lean) | Quotient isomorphism, $\bar{D}(\mathbb{Z}[p\omega]) = p + 1$, $d = -7, p = 5$, prime factor preservation | Sec. 3, Thm. 3.2, Ex. 3.3, Thm. 3.5 |
| [`QuadraticElasticity.lean`](Papers/arxiv_2506_13532/QuadraticElasticity.lean) | Elasticity $\rho(\mathbb{Z}[p\omega]) = 1 + p/2$, accepted elasticity, $d = -7, p = 5$ | Sec. 3 (Thm. 3.6, Ex. 3.7), Sec. 2 (Ex. 2.12) |
| [`GaussianOrderExamples.lean`](Papers/arxiv_2506_13532/GaussianOrderExamples.lean) | $\mathbb{Z}[19i]$ example and full proof $\rho(\mathbb{Z}[pi]) = (p + 3)/4$ for primes $p \equiv 3 \pmod{4}$ | Sec. 3, Ex. 3.8 |
| [`NonUfdQuadraticExample.lean`](Papers/arxiv_2506_13532/NonUfdQuadraticExample.lean) | Non-UFD $\mathbb{Z}[\sqrt{-14}]$ ($h = 4$), $\mathbb{Z}[11\sqrt{-14}]$, and $\rho(11^2 \cdot 19^{44}) = 23/2$ | Sec. 3, Ex. 3.9 |

## Theorem & Example Correspondence

All symbols below live in `namespace Papers.arxiv_2506_13532`:

### Section 1: Introduction & Generalized Davenport Constants
- **Definitions 1.1 & 1.2**: `davenportConst_eq_davenportConstant`, `davenportConst_additive_eq_davenportConstant` (`DavenportDefs.lean`).
- **Subgroup Davenport remark**: `addSubgroupDavenportConstant`, `addSubgroupDavenportConstant_eq_quotient`, `mulSubgroupDavenportConstant`, `mulSubgroupDavenportConstant_eq_quotient` (`DavenportDefs.lean`).
- **Definition 1.3 (Elasticity)**: `mem_factorizationLengths_iff_exists_prod_irreducible`, `elementElasticity_eq_iSup_prod_irreducible`, `monoidElasticity_eq_iSup_prod_irreducible` (`DavenportDefs.lean`).
- **Theorem 1.4 & Carlitz/UFD characterizations**: `primeIdealClass_surjective`, `monoidElasticity_ringOfIntegers_eq_max_davenportConst`, `monoidElasticity_ringOfIntegers_eq_davenportConst_div_two`, `monoidElasticity_ringOfIntegers_eq_davenportConstant_div_two`, `uniqueFactorizationMonoid_iff_classNumber_eq_one`, `monoidElasticity_ringOfIntegers_eq_one_of_classNumber_eq_one`, `isHalfFactorialMonoid_iff_classNumber_le_two`, `monoidElasticity_ringOfIntegers_eq_one_iff_classNumber_le_two` (`RingOfIntegersOrderDefs.lean`).
- **Example 1.5 ($\mathbb{Z}[\sqrt{-49}]$)**: `irreducible_seven_neg49`, `irreducible_two_neg49`, `irreducible_five_neg49`, `irreducible_21_neg_one_neg49`, `irreducible_21_one_neg49`, `factorizationLengths_490_neg49`, `two_le_elementElasticity_490_neg49` (`OmegaAndIntroExamples.lean`).
- **Definitions 1.6 & 1.7 ($\bar{D}(A)$ and orders)**: `IsIrreducibleProd`, `IsSubsetProd`, `HasSubsetSubprod`, `HasUnitSubsetSubprod`, `generalizedDavenportConstant`, `closureDavenportConstant`, `ringEquiv_closureDavenportConstant_congr` (`DavenportDefs.lean`); `order_isUnit_coe_iff`, `isBoundedFactorizationMonoid_toRingOfIntegers`, `not_isField_toRingOfIntegers`, `orderClosureDavenportConstant`, `orderClosureDavenportConstant_eq_toSubalgebra` (`RingOfIntegersOrderDefs.lean`).
- **Example 1.8 & Geroldinger's $\omega$-invariant**: `elementOmegaInvariant`, `domainOmegaInvariant`, `idealOmegaInvariant`, `elementOmegaInvariant_eq_idealOmegaInvariant_span`, `generalizedDavenportConstant_span_five`, `idealOmegaInvariant_span_five` (`OmegaAndIntroExamples.lean`).

### Section 2: Finite Elasticity & Galois-Invariant Orders
- **Lemma 2.1**: `conductor_mul_mem_toRingOfIntegers`, `irreducible_mul_prod_iff_not_hasUnitSubsetSubprod`, `hasUnitSubsetSubprod_iff_hasSubsetSubprod_of_orderUnitRange_eq_top`, `irreducible_mul_prod_iff_not_hasSubsetSubprod` (`FiniteElasticity.lean`).
- **Theorem 2.2 (Cohn's Picard formula, amended — see Note 1)**: `card_pic_quadraticSuborder_eq`, `finite_pic_order`, counterexample `cohn_formula_raw_d_counterexample` (`QuadraticOrdersAndPrimes.lean`).
- **Theorem 2.3 & Porism 2.4**: `elementElasticity_le_max_davenportConst_pic_div_two_of_sup_eq_top`, `elementElasticity_le_card_pic_div_two_of_sup_eq_top`, `monoidElasticity_le_max_davenportConst_pic_closureDavenportConstant`, `monoidElasticity_lt_top_of_orderClosureDavenportConstant_lt_top`, `monoidElasticity_toSubalgebra_lt_top_of_orderClosureDavenportConstant_lt_top` (`FiniteElasticity.lean`).
- **Example 2.5 ($\mathbb{Z}[3i]$ vs. $\mathbb{Z}[5i]$)**: `isPrime_conductor_quadraticSuborder_neg_one_three`, `orderClosureDavenportConstant_quadraticSuborder_neg_one_three_le_four`, `monoidElasticity_quadraticSuborder_neg_one_three_lt_top`, `monoidElasticity_quadraticSuborder_neg_one_five_eq_top`, `orderClosureDavenportConstant_quadraticSuborder_neg_one_five_eq_top` (`FiniteElasticity.lean`).
- **Definition 2.6 & Proposition 2.7**: `IsGaloisInvariant`, `isGaloisInvariant_intAddMulOrder`, `isGaloisInvariant_maximalNumberFieldOrder`, `isGaloisInvariant_of_finrank_eq_two`, `normalBasisOrder`, `isGaloisInvariant_normalBasisOrder`, `exists_linearIndependent_algEquiv_coe_ringOfIntegers` (`GaloisInvariantOrders.lean`).
- **Example 2.8 (Cyclotomic orders — see Note 2)**: `cyclotomicFive_normalIntegralBasis`, uniform-scalar amendment `cyclotomicScalarOrder` and `isGaloisInvariant_cyclotomicScalarOrder`, counterexample `cyclotomicFive_weights_gcd_mem` and `not_isGaloisInvariant_cyclotomicFiveOrder` (`GaloisInvariantOrders.lean`).
- **Example 2.9 ($\mathbb{Q}(i)$)**: `not_exists_span_pair_star_eq_top`, `isGaloisInvariant_maximalOrder_gaussianField`, `not_exists_normalIntegralBasis_gaussianField` (`OrderExamples.lean`).
- **Example 2.10 ($X^6 + 3$)**: `irreducible_X_pow_six_add_three`, `finrank_adjoinRoot_X_pow_six_add_three`, `isGalois_adjoinRoot_X_pow_six_add_three`, `zAlphaOrder`, `not_isGaloisInvariant_zAlphaOrder` (`OrderExamples.lean`).
- **Theorem 2.11**: `orderClosureDavenportConstant_lt_top_of_monoidElasticity_lt_top`, `orderClosureDavenportConstant_le_finrank_mul_monoidElasticity` (and `.toSubalgebra` variants, `FiniteElasticity.lean`).
- **Example 2.12**: `example_two_twelve_davenport_bound` (`QuadraticElasticity.lean`).

### Section 3: Computing $\bar{D}(\mathbb{Z}[p\omega])$ and $\rho(\mathbb{Z}[p\omega])$
- **Lemma 3.1**: `exists_prime_dvd_sub_of_isCoprime`, `exists_prime_dvd_sub_of_isCoprime_quadratic` (`QuadraticOrdersAndPrimes.lean`).
- **Theorem 3.2**: `orderClosureDavenportConstant_eq_add_one_of_prime_natCast`, `orderClosureDavenportConstant_quadraticSuborder_eq_add_one`, `closureDavenportConstant_quadraticSuborder_eq_add_one` (`QuadraticDavenport.lean`).
- **Example 3.3 ($d = -7, p = 5$)**: `irreducible_quadraticIntGen_neg_seven`, `quadraticIntGen_neg_seven_pow_six`, `not_hasSubsetSubprod_quadraticIntGen_neg_seven_five`, `orderClosureDavenportConstant_quadraticSuborder_neg_seven_five` (`QuadraticDavenport.lean`).
- **Lemma 3.4**: `mul_mem_intAddMulOrder_iff_mem_span_natCast`, `mul_mem_quadraticSuborder_iff_mem_span_natCast` (`QuadraticOrdersAndPrimes.lean`).
- **Theorem 3.5**: `associated_mem_of_isIrreducibleFactorization_quadraticSuborder`, `associated_mem_of_isIrreducibleFactorization_quadraticSuborder_of_irreducible`, `exists_associated_of_prod_eq_quadraticSuborder` (`QuadraticDavenport.lean`).
- **Theorem 3.6 & accepted elasticity**: `elementElasticity_le_one_add_div_two`, `monoidElasticity_quadraticSuborder_eq`, `monoidElasticity_toSubalgebra_quadraticSuborder_eq`, `monoidElasticity_quadraticSuborder_eq_closureDavenport_add_one_div_two`, `exists_elementElasticity_eq_monoidElasticity_quadraticSuborder` (`QuadraticElasticity.lean`).
- **Example 3.7 ($\mathbb{Z}[5\omega]$ in $\mathbb{Q}(\sqrt{-7})$)**: `monoidElasticity_quadraticSuborder_neg_seven_five`, `factorizationLengths_eight_hundred_quadraticSuborder_neg_seven_five`, `elementElasticity_eight_hundred_quadraticSuborder_neg_seven_five` (`QuadraticElasticity.lean`).
- **Example 3.8 ($\mathbb{Z}[19i]$ and $\mathbb{Z}[pi]$ for $p \equiv 3 \pmod{4}$)**: `orderOf_mk_two_add_three_mul_i_mod_nineteen`, `not_hasSubsetSubprod_two_add_three_mul_i_nineteen`, `quotient_mk_two_add_three_mul_i_pow_ten`, `not_irreducible_nineteen_mul_two_add_three_pow_nineteen`, `generator_pow_ten_mem_coset_nineteen`, `monoidElasticity_quadraticSuborder_neg_one_of_mod_four_eq_three`, `monoidElasticity_quadraticSuborder_neg_one_three` (`GaussianOrderExamples.lean`).
- **Example 3.9 ($\mathbb{Z}[\sqrt{-14}]$ and $\mathbb{Z}[11\sqrt{-14}]$ — see Note 3)**: `classNumber_neg_fourteen_eq_four`, `idealP14_mul_idealP14Bar`, `idealP14_pow_four_eq`, `idealP14Bar_pow_four_eq`, `orderOf_classGroup_idealP14`, `monoidElasticity_ringOfIntegers_neg_fourteen`, together with `idealP14_pow_four_ne_add`, `z325_pow_mod_eleven`, `hasSubsetSubprod_z325_eleven`, `zpowers_z325_mod_eleven_ne_top`, `not_irreducible_eleven_mul_z325_pow_eleven`, and `elementElasticity_eleven_sq_mul_nineteen_pow_eq` (`NonUfdQuadraticExample.lean`).
