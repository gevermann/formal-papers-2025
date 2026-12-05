# Formalization of *Efficient Decoding of Double-circulant and Wozencraft Codes from Square-root Errors* (`arXiv:2507.13548`)

`sorry`-free Lean 4 (`v4.36.0`, `module` system) formalization of Oren Dubin, Noam Oz, and Noga Ron-Zewi, *Efficient Decoding of Double-circulant and Wozencraft Codes from Square-root Errors* (`main.tex`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), conditional only where the paper explicitly assumes Artin's conjecture on primitive roots or the nonexistence of asymptotically good cyclic codes.

## Formalization Notes

### 1. Missing Positivity Hypothesis $s \ge 1$ in Proposition 5.5

- **Source location**: `main.tex`, Section 5.3 (Proposition 5.5, lines 713–719):
  > *"Let $q$ be a prime power, and let $k, s$ be integers so that $q^s \equiv 1 \pmod{k}$. Then if $r(x)$ is an irreducible polynomial over $\mathbb{F}_q$ which divides $x^k - 1$, then $\deg(r(x)) \le s$."*
- **Mathematical discrepancy & counterexample**: The proof in `main.tex` (lines 717–718) argues that $k \mid (q^s - 1)$ implies $(x^k - 1) \mid (x^{q^s - 1} - 1)$ and identifies the roots of $x^{q^s - 1} - 1$ with the multiplicative group $\mathbb{F}_{q^s}^\times$. At $s = 0$, there is no finite field $\mathbb{F}_{q^0}$, and $q^0 - 1 = 0$ makes $x^{q^0 - 1} - 1 = x^0 - 1 = 0$, which is divisible by *every* polynomial regardless of degree. Concretely, take $q = 2$ (prime power), $k = 3 \ge 1$, $s = 0$, and $r(x) = x^2 + x + 1 \in \mathbb{F}_2[x]$:
  1. $2^0 = 1 \equiv 1 \pmod{3}$;
  2. $r(x) = x^2 + x + 1$ is irreducible over $\mathbb{F}_2$;
  3. $r(x) \mid (x^3 - 1)$ since $(x - 1)(x^2 + x + 1) = x^3 - 1$;
  4. yet $\deg(r(x)) = 2 \not\le 0 = s$.
- **Lean 4 counterexample and formalization**:
  - `Papers.arxiv_2507_13548.counterexample_prop_five_five_at_s_zero` (`Papers/arxiv_2507_13548/Wozencraft.lean`) and `Polynomial.exists_irreducible_dvd_X_pow_sub_one_natDegree_gt_zero` (`PaperLib/NumberTheory/Cyclotomic/ArtinPrimitiveRoot.lean`): verify all remaining hypotheses at $(q, k, s, r) = (2, 3, 0, X^2 + X + 1)$ over `ZMod 2` alongside `¬ r.natDegree ≤ 0`.
  - `Papers.arxiv_2507_13548.not_forall_natDegree_le_of_irreducible_dvd_X_pow_sub_one_unrepaired` (`Papers/arxiv_2507_13548/Wozencraft.lean`): refutes the universally quantified `s : ℕ` statement lacking `1 ≤ s`.
- **Sharp amended theorem**: Adding the minimal positivity hypothesis `1 ≤ s` makes the theorem hold in full generality (and in fact yields $\deg(r(x)) \mid s$):
  - `Papers.arxiv_2507_13548.natDegree_le_of_irreducible_dvd_X_pow_sub_one_of_modEq` and `Papers.arxiv_2507_13548.natDegree_le_of_irreducible_dvd_X_pow_sub_one_of_card_eq` (`Papers/arxiv_2507_13548/Wozencraft.lean`), backed by `Polynomial.natDegree_dvd_of_irreducible_of_dvd_X_pow_sub_one` and `Polynomial.natDegree_le_of_irreducible_of_dvd_X_pow_sub_one` (`PaperLib/NumberTheory/Cyclotomic/ArtinPrimitiveRoot.lean`).

### 2. Minor Proof-Level Clarifications (No Theorem-Statement Repair Needed)

- **Figure 1 (`main.tex`, lines 366 & 390) in the proof of Lemma 3.9**: Lemma 3.9 states that any systematic code $C \subseteq \mathbb{F}_q^{2k}$ with $G = \binom{I_k}{A}$ for a $(d, b)$-design matrix $A \in \mathbb{F}_q^{k \times k}$ is decodable from fewer than $\frac{d}{2b}$ errors. On clean rows $j \in S_i \setminus (S \cup \mathrm{supp}(e_1))$, the syndrome satisfies $y_j = A_{j,i} \cdot (e_0)_i$; for general non-$\{0, 1\}$-valued design matrices over $\mathbb{F}_q$ ($q > 2$), recovering $(e_0)_i$ divides each vote by the nonzero entry $A_{j,i} \in \mathbb{F}_q^\times$ (`(A j i)⁻¹ * y j`). `Papers.arxiv_2507_13548.matrixDesignDecode` (`Papers/arxiv_2507_13548/SidonDoubleCirculant.lean`) performs this exact normalization so Lemma 3.9 holds verbatim without adding any $\{0, 1\}$ restriction on $A$, and `Papers.arxiv_2507_13548.matrixDesignDecode_eq_unnormalized_of_zero_one` proves it coincides identically with unnormalized majority voting whenever $A$ has entries in $\{0, 1\}$ (in particular for all Sidon double-circulant codes).
- **Corollary 4.2 (`main.tex`, lines 428 & 435)**: At $m = 2$ ($k = 2^2 - 1 = 3$), shortening $\mathrm{RM}(m/2 - 1, m) = \mathrm{RM}(0, 2)$ at $0$ gives the zero code (`Coding.shorten_reedMullerCode_zero_eq_bot`), whereas for all $m \ge 3$ ($1 \le m - 1 - \lfloor m / 2 \rfloor < m$) the punctured/shortened Reed–Muller instantiation has nonzero dimension and distance $2^{m - \lfloor m / 2 \rfloor} - 1 \ge \frac{1}{2}\sqrt{k}$. Handling the finite base indices $m \in \{1, 2\}$ explicitly in `Papers.arxiv_2507_13548.binaryRmDoubleCirculantCode` establishes Corollary 4.2 unconditionally across every $k = 2^m - 1$ ($m \ge 1$).
- **Prose remark on $k = q^s - 1$ (`main.tex`, line 683)**: At $(q, s) = (2, 2)$, $k = 2^2 - 1 = 3$ is prime and $2$ *is* a primitive root modulo $3$ (`Papers.arxiv_2507_13548.isPrimitiveRootMod_two_two_pow_two_sub_one`); the obstruction $\neg\mathrm{IsPrimitiveRootMod}(q, q^s - 1)$ holds whenever $s + 2 < q^s$, i.e., for all $q \ge 2, s \ge 3$ and all $q \ge 3, s \ge 2$ (`Papers.arxiv_2507_13548.not_isPrimitiveRootMod_pow_sub_one`).

## Source & Attribution

- **Title**: *Efficient Decoding of Double-Circulant and Wozencraft Codes From Square-Root Errors*
- **Author(s)**: Oren Dubin, Noam Oz, Noga Ron-Zewi
- **Copyright**: Copyright © 2025 Oren Dubin, Noam Oz, Noga Ron-Zewi (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2507.13548 (`arXiv:2507.13548`); DOI: https://doi.org/10.1109/tit.2026.3689757; IEEE Transactions on Information Theory
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Conditional Hypotheses

Open conjectures are formalized strictly as `def ... : Prop` predicates and assumed explicitly as theorem hypotheses **only** where the source paper itself assumes them:

1. `Int.ArtinPrimitiveRootDensityConjecture` (`PaperLib.NumberTheory.Cyclotomic.ArtinPrimitiveRoot`) — Artin's conjecture on primitive roots in positive-relative-prime-density form (Conjecture 5.3, Section 5.2), assumed only in `Papers.arxiv_2507_13548.artin_implies_sidon_wozencraft_family_of_odd_prime_pow`, `Papers.arxiv_2507_13548.artin_implies_sidon_wozencraft_family_of_card_prime`, and `Papers.arxiv_2507_13548.artin_implies_sidon_wozencraft_family_of_prime`.
2. `Coding.NoAsymptoticallyGoodCyclicCodesConjectureFor` / `Coding.NoAsymptoticallyGoodCyclicCodesConjecture` (`PaperLib.InformationTheory.Coding.CyclicGenerator`) — non-existence of asymptotically good cyclic codes (Conjecture 5.6, Section 5.3), assumed only in Proposition 5.7 (`Papers.arxiv_2507_13548.cyclic_min_dist_dual_isLittleO_of_conjecture`, `Papers.arxiv_2507_13548.noConstantRelDistAndDualCyclic_of_noAsymptoticallyGoodCyclic`, and variants) to deduce little-$o$ dual-distance decay and Conjecture 1.1 (`Papers.arxiv_2507_13548.NoConstantRelDistAndDualCyclicCodesConjecture`).

## Module Layout

### Reusable `PaperLib` Foundations
- `PaperLib/Combinatorics/Additive/BoseChowlaExt.lean` — signed/modular Sidon characterizations, Bose–Chowla finite-field Sidon sets, computable `Finset.explicitBoseChowlaSidon`, and unconditional $\Theta(\sqrt{k})$ interval existence.
- `PaperLib/InformationTheory/Coding/ReedMuller/MinimumDistanceExt.lean` — affine coordinate flats, binary Reed–Muller minimum distance $2^{m - r}$, and computable recursive majority-logic decoder `Coding.reedMajorityDecode`.
- `PaperLib/InformationTheory/Coding/ReedMuller/Punctured.lean` — Kasami–Lin–Peterson cyclicity (`Coding.isCyclicCode_puncturedReedMullerCyclic`), punctured/shortened Euclidean duality, minimum distances, zero–one balance, and computable `Coding.puncturedReedMullerDecode` / `Coding.shortenedReedMullerDecode`.
- `PaperLib/InformationTheory/Coding/CyclicGenerator.lean` — canonical monic `cyclicGenPoly` and `cyclicCheckPoly` of arbitrary cyclic codes, word reversal `Coding.reverseWord`, circulant–polynomial multiplication, code rate / relative distance, and `Coding.NoAsymptoticallyGoodCyclicCodesConjecture`.
- `PaperLib/NumberTheory/Cyclotomic/ArtinPrimitiveRoot.lean` — `Int.IsPrimitiveRootMod` / `Nat.IsPrimitiveRootMod`, prime-cyclotomic irreducibility and quotient fields, monic divisor classification of $X^k - 1$, finite-field order degree bounds, and `Int.ArtinPrimitiveRootDensityConjecture`.

### `Papers/arxiv_2507_13548/` Modules (`namespace Papers.arxiv_2507_13548`)
- `Preliminaries.lean` — Section 2: Proposition 2.1, column-generator vs. parity-check matrices, Facts 2.2–2.3, Proposition 2.4, Claim 2.5, $t$-circulant / double-circulant ensembles, $t$-Weldon / Wozencraft ensembles, `balancedWeight`, `IsBalancedCode`, `IsBlockBalancedCode`, and `IsBoundedDistDecoder`.
- `SidonDoubleCirculant.lean` — Section 3: $(d, b)$-design matrices, Lemmas 3.7–3.9, computable Figure 1 majority decoder `matrixDesignDecode`, Theorems 3.3–3.4, Corollary 3.5 (`explicitSidonDoubleCirculantCode`), and a non-binary `[50, 25, ≥ 4]_3` 1-error recovery witness (`k = 25, F = ZMod 3`).
- `CyclicDoubleCirculant.lean` — Section 4: Lemma 4.4, computable Figure 2 decoder `cyclicDoubleCirculantDecode`, Theorem 4.1, Corollary 4.2 via punctured/shortened binary Reed–Muller codes, and an intended-domain `[30, 15, ≥ 3]_2` 1-error recovery witness (`m = 4, k = 15`).
- `WozencraftTransform.lean` — Section 5.1: explicit $t$-circulant to $t$-Weldon transformation over $\mathbb{F}_q[X]/(\Phi_k(X))$, distance preservation, computable Figure 3 decoder `weldonDecodeWithList` / `weldonDecode` with $\le q^{t - 1}$ oracle-query bound, Lemma 5.1, and an `[8, 4, 3]_2` Wozencraft witness (`k = 5`).
- `Wozencraft.lean` — Sections 5.2–5.3 & Conjecture 1.1: Corollary 5.2 (`explicitSidonWozencraftCode`), Conjecture 5.3 and conditional Artin instantiations, an end-to-end `[56, 28, ≥ 3]_2` Sidon–Wozencraft 1-bit recovery witness (`F = ZMod 2, k = 29`), Proposition 5.4, amended Proposition 5.5 (`1 ≤ s`) + compiling `s = 0` disproof (see Formalization Notes above), Conjecture 5.6, Conjecture 1.1, and Proposition 5.7.
