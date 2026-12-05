# Zariski Topology of (Krasner) Hyperrings (`arXiv:2502.15748v1`)

Lean 4 formalization of Reza Ameri and Behnam Afshar, *Zariski topology of (Krasner) hyperrings* (`arXiv:2502.15748v1`), verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

All notes below refer to the compiled LaTeX source `main.tex` of Reza Ameri and Behnam Afshar, *Zariski topology of (Krasner) hyperrings* (`arXiv:2502.15748v1`). Machine-checked counterexamples on canonical commutative Krasner hyperrings and amended theorems are formalized in `Papers.arxiv_2502_15748.Errata` (`Papers/arxiv-2502.15748/Errata.lean`).

---

### 1. Intersection Formula for Zero Loci of Arbitrary Subsets (Remark 3.5, `main.tex` line 371)

- **Source statement**: For arbitrary subsets $S_i, S_j \subseteq R$ of a commutative Krasner hyperring $R$, Remark 3.5 states:
  $$V(S_i \cap S_j) = V(S_i) \cup V(S_j) = V(I(S_i)) \cup V(I(S_j)) = V(I(S_i) \cap I(S_j)).$$
- **Note**: While $V(I) \cup V(J) = V(I \cap J)$ holds when $I$ and $J$ are two-sided hyperideals, the equality $V(S_i \cap S_j) = V(S_i) \cup V(S_j)$ fails for general subsets $S_i, S_j \subseteq R$ because $I(S_i \cap S_j)$ can be strictly smaller than $I(S_i) \cap I(S_j)$.
- **Counterexample (`erratum1_remark3_6_counterexample`)**: Take $R = \mathrm{DiscreteHyper}(\mathbb{Z})$ with $S_1 = \{2\}$ and $S_2 = \{3\}$. Then $S_1 \cap S_2 = \emptyset$, so $V(S_1 \cap S_2) = \mathrm{Spec}(R)$ contains the zero prime ideal $(0)$, whereas $V(S_1) \cup V(S_2) = V(2\mathbb{Z}) \cup V(3\mathbb{Z}) = \{(2), (3)\}$ does not contain $(0)$.
- **Adjusted formulation (`erratum1_remark3_6_repair`)**: For arbitrary subsets $S_1, S_2 \subseteq R$, one has the inclusion $V(S_1) \cup V(S_2) \subseteq V(S_1 \cap S_2)$, and equality $V(I \cap J) = V(I) \cup V(J)$ holds whenever $I, J$ are two-sided hyperideals.

---

### 2. Normality and Inclusion-Homomorphism Formulation of the Chinese Remainder Theorem (Theorem 3.12, `main.tex` lines 475–492)

- **Source statement**: For hyperideals $I_1, I_2, \dots, I_k$ of a commutative Krasner hyperring $R$ (written "hyperrings of $R$" in `main.tex`), Theorem 3.12 states that the diagonal map $R \to R/I_1 \times \dots \times R/I_k$ given by $r \mapsto (r + I_1, \dots, r + I_k)$ is a good homomorphism with kernel $I_1 \cap \dots \cap I_k$, and that when $I_1, \dots, I_k$ are pairwise comaximal, this map is surjective, $I_1 \cap \dots \cap I_k = I_1 \cdots I_k$, and $R / (I_1 \cdots I_k) = R / (I_1 \cap \dots \cap I_k) = R/I_1 \times \dots \times R/I_k$.
- **Note**: While $I_1 \cdots I_k = I_1 \cap \dots \cap I_k$ and surjectivity hold unconditionally for pairwise comaximal hyperideals, the diagonal map $r \mapsto (r + I_1, \dots, r + I_k)$ and the induced quotient map $R/(I_1 \cdots I_k) \to R/I_1 \times \dots \times R/I_k$ are in general Krasner **inclusion homomorphisms** (`KrasnerInclHom`, satisfying $\varphi(a + b) \subseteq \varphi(a) + \varphi(b)$) rather than good homomorphisms, and the induced quotient map need not be bijective (nor an isomorphism) when the hyperideals are non-normal. For instance, on the 5-element quotient hyperring $R = (\mathbb{Z}/3\mathbb{Z} \times \mathbb{Z}/3\mathbb{Z}) / \{\pm 1\}$ (`erratum_cor3_14_thm3_16_counterexample`), the nontrivial idempotent $e = [(1, 0)]$ yields comaximal proper hyperideals $I, J$ with $I \cdot J = (0)$ (`cor3_14_idempotent_product_and_spectrum_splitting`), yet $|R / (I \cdot J)| = |R| = 5$ is prime whereas $|(R/I) \times (R/J)| = |R/I| \cdot |R/J|$ is composite ($\ge 4$), so the surjective quotient map cannot be injective. (Accordingly, our formalization of Lemma 3.14, `lem3_15_lift_idempotent_nilradical`, proves idempotent lifting modulo $\mathrm{nil}(R)$ directly via hyperaddition rather than via a CRT isomorphism.)
- **Adjusted formulation (`thm3_13_chinese_remainder_two` and `thm3_13_chinese_remainder_list`)**: The diagonal and induced quotient maps are formalized as `KrasnerInclHom` (`crtPairInclHom`, `crtQuotientInclHom`, `crtListInclHom`, `crtListQuotientInclHom`). Under pairwise comaximality, $I_1 \cdots I_k = I_1 \cap \dots \cap I_k$, the zero-fiber of the diagonal map equals $I_1 \cap \dots \cap I_k$, and both maps are surjective; bijectivity of the quotient map is established whenever at least one of $I, J$ is normal in the two-factor case (`I.IsNormal ∨ J.IsNormal`) and whenever every $I \in L$ is normal in the $k$-fold case (`∀ I ∈ L, I.IsNormal`), which holds automatically for classical commutative rings `DiscreteHyper A`.

---

### 3. Direct-Product Decomposition vs. Topological Spectrum Splitting (Corollary 3.13, `main.tex` lines 500–505, and Theorem 3.15, `main.tex` lines 526–537)

- **Source statements**: Corollary 3.13 states that a Krasner hyperring $R$ is isomorphic to a product $R_1 \times R_2$ of nontrivial hyperrings if and only if $R$ has nontrivial idempotents; Theorem 3.15 states that if $\mathrm{Spec}(R) = C \sqcup D$ is disconnected, then $R \cong R_1 \times R_2$ with $C = \mathrm{Spec}(R_1)$ and $D = \mathrm{Spec}(R_2)$.
- **Note**: While a nontrivial direct product $R_1 \times R_2$ always has nontrivial idempotents $(1, 0)$ and $(0, 1)$ with $(1, 0)(0, 1) = (0, 0)$, the converse fails for general Krasner hyperrings because the Chinese Remainder Theorem map $R / (I \cdot J) \to R / I \times R / J$ is a surjective inclusion homomorphism that need not be bijective when $I$ and $J$ are non-normal hyperideals.
- **Counterexample (`erratum_cor3_14_thm3_16_counterexample`)**: Take the 5-element commutative Krasner quotient hyperring $R = (\mathbb{Z}/3\mathbb{Z} \times \mathbb{Z}/3\mathbb{Z}) / \{\pm 1\}$. The coset $e = [(1, 0)]$ is a nontrivial idempotent ($e^2 = e$, $e \neq 0, 1$) and $\mathrm{Spec}(R)$ is disconnected, yet $R$ cannot be isomorphic (`KrasnerEquiv`) to $R_1 \times R_2$ for any nontrivial commutative Krasner hyperrings $R_1, R_2$ because $|R| = 5$ is prime while any product of nontrivial hyperrings has cardinality $|R_1| \cdot |R_2| \ge 4$ composite (or infinite).
- **Adjusted formulation (`erratum_cor3_14_thm3_16_repair`)**: Both the existence of a nontrivial idempotent and disconnectedness of $\mathrm{Spec}(R)$ yield comaximal proper hyperideals $I, J$ and a topological splitting $\mathrm{Spec}(R / I) \oplus \mathrm{Spec}(R / J) \simeq_t \mathrm{Spec}(R)$ (`cor3_14_idempotent_product_and_spectrum_splitting` and `thm3_16_disconnected_decomp`), and recover an algebraic ring-product decomposition $A \cong (A / I_0) \times (A / J_0)$ whenever $R = \mathrm{DiscreteHyper}(A)$ is a classical commutative ring (`thm3_16_classical_ring_product_decomp`).

---

### 4. Irreducibility of Localized Spectra (Proposition 3.30, `main.tex` lines 693–699)

- **Source statement**: For a multiplicative subset $S$ of a commutative Krasner hyperring $R$, Proposition 3.30 states that $\mathrm{Spec}(R)$ is irreducible and $\mathrm{nil}(R) \cap S = \emptyset$ if and only if $\mathrm{Spec}(S^{-1}R)$ is irreducible.
- **Note**: The forward implication ($\Rightarrow$) holds unconditionally, and the reverse implication ($\Leftarrow$) always gives $\mathrm{nil}(R) \cap S = \emptyset$, but $\mathrm{Spec}(S^{-1}R)$ being irreducible does not imply that $\mathrm{Spec}(R)$ is irreducible when $S$ contains zero-divisors modulo $\mathrm{nil}(R)$, because localizing at $S$ can collapse prime components disjoint from $S$.
- **Counterexample (`erratum2_prop3_33_counterexample`)**: Take $R = \mathrm{DiscreteHyper}(\mathbb{Z}/2\mathbb{Z}) \times \mathrm{DiscreteHyper}(\mathbb{Z}/3\mathbb{Z})$ and $S = \{(1, 1), (1, 0)\}$. Here $\mathrm{Spec}(R)$ has two distinct minimal primes and is therefore not irreducible, whereas $S^{-1}R \cong \mathrm{DiscreteHyper}(\mathbb{Z}/2\mathbb{Z})$ has a single prime ideal and hence an irreducible spectrum.
- **Adjusted formulation (`erratum2_prop3_33_repair`)**: If $\mathrm{Spec}(R)$ is irreducible and $\mathrm{nil}(R) \cap S = \emptyset$, then $\mathrm{Spec}(S^{-1}R)$ is irreducible; moreover, when every $s \in S$ is a non-zero-divisor modulo $\mathrm{nil}(R)$ (i.e., $sx \in \mathrm{nil}(R) \implies x \in \mathrm{nil}(R)$), the full equivalence holds.

---

### 5. Connectedness of Localized Spectra (Proposition 3.31, `main.tex` lines 705–710)

- **Source statement**: For a multiplicative subset $S$ of a commutative Krasner hyperring $R$, Proposition 3.31 states that $\mathrm{Spec}(S^{-1}R)$ is disconnected if and only if $\mathrm{Spec}(R)$ is disconnected.
- **Note**: Neither direction holds without additional assumptions on $S$:
  - $(\Leftarrow)$ Localizing at an idempotent can collapse a disconnected spectrum into a single point.
  - $(\Rightarrow)$ Localizing at non-units can create new nontrivial idempotents in $S^{-1}R / \mathrm{nil}(S^{-1}R)$ even when $\mathrm{Spec}(R)$ is connected.
- **Counterexamples**:
  - **Direction $(\Leftarrow)$ (`erratum3_prop3_34_counterexample_mpr`)**: For $R = \mathrm{DiscreteHyper}(\mathbb{Z}/2\mathbb{Z}) \times \mathrm{DiscreteHyper}(\mathbb{Z}/3\mathbb{Z})$ and $S = \{(1, 1), (1, 0)\}$, $\mathrm{Spec}(R)$ is disconnected (two clopen points), whereas $\mathrm{Spec}(S^{-1}R)$ is a singleton and hence connected.
  - **Direction $(\Rightarrow)$ (`erratum3_prop3_34_counterexample_mp`)**: For $R = \mathrm{DiscreteHyper}(\{(a, b) \in \mathbb{Z} \times \mathbb{Z} \mid 2 \mid (b - a)\})$ localized at $S = \{(2^m, 2^m) \mid m \ge 0\}$, the only idempotents of $R$ are $(0, 0)$ and $(1, 1)$, so $\mathrm{Spec}(R)$ is connected; however, in $S^{-1}R$, the element $u = (0, 2) / (2, 2)$ satisfies $u^2 = u$ with $u, u - 1 \notin \mathrm{nil}(S^{-1}R)$, splitting $\mathrm{Spec}(S^{-1}R)$ into two nonempty clopen pieces.
- **Adjusted formulation (`erratum3_prop3_34_repair`)**: $\mathrm{Spec}(S^{-1}R)$ is disconnected if and only if $(S^{-1}R) / \mathrm{nil}(S^{-1}R)$ admits a nontrivial idempotent (equivalently, $\mathrm{Spec}(S^{-1}R)$ decomposes as a disjoint union of two nonempty clopen subspaces $V(I) \sqcup V(J)$).

---

### 6. Normality Restriction in the Spectrum of the Fundamental Ring (Theorem 4.10, `main.tex` lines 977–982)

- **Source statement**: Theorem 4.10 states that for any commutative Krasner hyperring $R$, $\mathrm{Spec}(R/\gamma^*) = \{P/\gamma^* \mid P \in \mathrm{Spec}(R)\}$.
- **Note**: As established in Proposition 4.2, Theorem 4.5, and Corollary 4.7 earlier in Section 4 (`main.tex` lines 785–892), ideals of the fundamental ring $R/\gamma^*$ correspond via preimage along the canonical projection $\pi_R : R \to R/\gamma^*$ to **normal** hyperideals of $R$ (those containing $\gamma^*(0)$). While every prime ideal $Q \in \mathrm{Spec}(R/\gamma^*)$ pulls back to a normal prime hyperideal $\pi_R^{-1}(Q) \in V(\gamma^*(0)) \subseteq \mathrm{Spec}(R)$, a non-normal prime hyperideal $P \in \mathrm{Spec}(R) \setminus V(\gamma^*(0))$ does not correspond to a prime ideal of $R/\gamma^*$.
- **Counterexample (`erratum4_thm4_6_counterexample`)**: On the 8-element commutative Krasner hyperring `Ex8` (Example 4.9, `main.tex` lines 927–966), the maximal hyperideal $M = \{0, b, d, f\}$ (`ex8MaxNonNormal`, encoded as $\{0, 3, 5, 7\}$ in `Fin 8`) is prime ($M \in \mathrm{Spec}(\mathrm{Ex8})$) but does not contain $\gamma^*(0) = \{0, c\}$ (`{0, 4}` in `Fin 8`), and its image in $\mathrm{Ex8}/\gamma^* \cong \mathbb{Z}/4\mathbb{Z}$ contains $f/\gamma^* = 1/\gamma^*$ and generates the unit ideal $\top$.
- **Adjusted formulation (`thm4_3_fundamentalRing_spectrum_homeomorph` and `thm4_3_range_comap_fundamentalRing`)**: Pullback along `fundamentalRingUnitalHom R` induces a closed topological embedding of $\mathrm{Spec}(\mathrm{DiscreteHyper}(R/\gamma^*))$ onto the closed locus $V(\gamma^*(0)) \subseteq \mathrm{Spec}(R)$ of normal prime hyperideals, yielding a canonical homeomorphism $\mathrm{Spec}(\mathrm{DiscreteHyper}(R/\gamma^*)) \simeq_t V(\gamma^*(0))$.

---

### 7. Domain of the Fundamental-Relation Quotient Map on $\mathrm{Spec}(R)$ (Theorem 4.13(ii), `main.tex` lines 1047–1071)

- **Source statement**: Theorem 4.13(ii) asserts a commutative square of continuous maps between $\mathrm{Spec}(R) \to \mathrm{Spec}(S)$ and $\mathrm{Spec}(R/\gamma^*) \to \mathrm{Spec}(S/\gamma^*)$ with vertical projections $\pi_R : \mathrm{Spec}(R) \to \mathrm{Spec}(R/\gamma^*)$ given by $P \mapsto P/\gamma^*$.
- **Note**: As established in Proposition 4.2, Theorem 4.5, and Corollary 4.7 earlier in Section 4 (`main.tex` lines 785–892) and noted for Theorem 4.10 (`main.tex` lines 977–982), the quotient correspondence identifies $\mathrm{Spec}(R/\gamma^*)$ with the closed subspace $V(\gamma^*(0)) \subseteq \mathrm{Spec}(R)$ of normal prime hyperideals ($\gamma^*(0) \subseteq P$). If $P \in \mathrm{Spec}(R)$ is a non-normal prime hyperideal ($\gamma^*(0) \nsubseteq P$), then $P$ does not lie in the image of $\mathrm{Spec}(R/\gamma^*) \hookrightarrow \mathrm{Spec}(R)$ and need not yield a prime ideal of $R/\gamma^*$. Thus the natural projection $\pi_R$ is defined on the closed subspace $V(\gamma^*(0)) \subseteq \mathrm{Spec}(R)$ rather than on all of $\mathrm{Spec}(R)$.
- **Counterexample (`erratum4_thm4_6_counterexample`)**: On the 8-element commutative Krasner hyperring `Ex8` constructed in Example 4.9 of the paper (`main.tex` lines 927–966), the maximal hyperideal $M = \{0, b, d, f\}$ (`ex8MaxNonNormal`, encoded as $\{0, 3, 5, 7\}$ in `Fin 8`) is prime ($M \in \mathrm{Spec}(\mathrm{Ex8})$) but does not contain $\gamma^*(0) = \{0, c\}$ (`{0, 4}` in `Fin 8`), and its image in $\mathrm{Ex8}/\gamma^* \cong \mathbb{Z}/4\mathbb{Z}$ contains $f/\gamma^* = 1/\gamma^*$ and generates the unit ideal.
- **Adjusted formulation (`erratum4_thm4_6_repair`)**: Restricting to the closed locus $V(\gamma^*(0)) \subseteq \mathrm{Spec}(R)$ of normal prime hyperideals yields a natural homeomorphism $\mathrm{Spec}(\mathrm{DiscreteHyper}(R/\gamma^*)) \simeq_t V(\gamma^*(0))$ (`thm4_3_fundamentalRing_spectrum_homeomorph` and `thm4_6_fundamentalRing_functoriality_and_naturality`).

## Source & Attribution

- **Title**: *Zariski topology of (Krasner) hyperrings*
- **Author(s)**: Reza Ameri, Behnam Afshar
- **Copyright**: Copyright © 2025 Reza Ameri, Behnam Afshar (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2502.15748 (`arXiv:2502.15748v1`); arXiv math.GM (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

This formalization covers all definitions, examples, lemmas, propositions, theorems, and corollaries in Sections 2–5 of `arXiv:2502.15748v1` on canonical commutative Krasner hyperring, hyperideal, localization, fundamental equivalence, and prime spectrum carriers (`CommKrasnerHyperring`, `Hyperideal`, `KrasnerLocalization`, `KrasnerQuotient`, `StronglyRegularRel`, `FundamentalRing`, `KrasnerSpectrum`, `KrasnerMaxSpectrum`). All theorems are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

Six claims in `arXiv:2502.15748v1` (Remark 3.5, Corollary 3.13, Theorem 3.15, Proposition 3.30, Proposition 3.31, and Theorem 4.13(ii)) do not hold unconditionally as stated and are paired with machine-checked counterexamples and amended theorems in `Papers.arxiv_2502_15748.Errata`, while two further statements (Theorem 3.12 and Theorem 4.10) require inclusion-homomorphism or normality restrictions in their formalization. All eight adjustments (grouped into seven entries) are documented in `## Formalization Notes`.

## Module Map

All public declarations live inside `namespace Papers.arxiv_2502_15748` and are re-exported by `Papers/arxiv-2502.15748.lean`:

- **`Papers.arxiv_2502_15748.Preliminaries`** (`Papers/arxiv-2502.15748/Preliminaries.lean`)
  - Section 2 definitions and preliminaries (`def2_1_*`–`thm2_13_*`): canonical hypergroups, Krasner hyperrings and hyperfields, good and unital hyperring homomorphisms, two-sided hyperideals, prime and maximal hyperideals, nilradical and Jacobson radical, radical of a hyperideal, Krull's maximal-hyperideal existence theorem, and topological properties (sober, spectral, irreducible, Noetherian, connected spaces).
- **`Papers.arxiv_2502_15748.ZariskiTopology`** (`Papers/arxiv-2502.15748/ZariskiTopology.lean`)
  - Section 3 Zariski topology (`Spec`, `mSpec`, `residueHyperfield`, `quotientBotEquiv`, `rem3_2_*`–`rem3_20_*`): zero loci `V(S)` and vanishing ideals `I(Y)`, closure/irredundant union properties, radical correspondence `V(I) ⊆ V(J) ↔ √J ⊆ √I`, two-factor and `k`-fold Chinese Remainder Theorems (`thm3_13_chinese_remainder_two` and `thm3_13_chinese_remainder_list`), idempotent lifting modulo `nil(R)` (`lem3_15_lift_idempotent_nilradical`), clopen decomposition of disconnected spectra, basic open basis `W(x)`, `T₀` separation, quotient homeomorphism `Spec(R / I) ≃ₜ V(I)`, maximal-spectrum density and `T₁` characterization, and irreducibility of `Spec(R)` iff `nil(R)` is prime.
- **`Papers.arxiv_2502_15748.DimensionNoetherian`** (`Papers/arxiv-2502.15748/DimensionNoetherian.lean`)
  - Section 3 Krull dimension, compactness, Artinian/Noetherian hyperrings, and local hyperrings (`def3_21_*`–`thm3_30_*`): height `ht(P)` and Krull dimension `dim(R)`, equivalence of `T₁`, `T₂`, `mSpec(R) = Spec(R)`, and `dim(R) ≤ 0`, quasi-compactness of `Spec(R)` and `W(x)`, Artinian vs. Noetherian equivalence (`dim(R) ≤ 0` and Noetherian iff Artinian), irreducible components as minimal primes, and connectedness of spectra of local Krasner hyperrings.
- **`Papers.arxiv_2502_15748.LocalizationQuotients`** (`Papers/arxiv-2502.15748/LocalizationQuotients.lean`)
  - Section 3 localization and multiplicative-subgroup quotients (`rem3_32_*`–`ex3_38_*`): prime correspondence for `S⁻¹R`, non-zero-divisor condition for irreducibility of `Spec(S⁻¹R)`, order isomorphism of ideals and homeomorphism `Spec(R / G) ≃ₜ Spec(R)` for multiplicative subgroups `G ≤ Rˣ`, and explicit computations for `ℤ / {±1}` and `K[x] / Kˣ`.
- **`Papers.arxiv_2502_15748.FundamentalRelations`** (`Papers/arxiv-2502.15748/FundamentalRelations.lean`)
  - Section 4 fundamental equivalence `γ*` and strongly regular relations (`def4_1_*`–`ex8_summary`): smallest strongly regular relation `γ*`, normal hyperideals (`γ*(0) ⊆ I`), lattice isomorphism `𝒮ℛ(R) ≃o {I : Hyperideal R // γ*(0) ≤ I}`, quotient ring equivalence `(R / ρ) ≃+* (R / γ*) / (I_ρ / γ*)`, prime and primitive strongly regular relations, and a complete constructive formalization of the paper's 8-element commutative Krasner hyperring `Ex8` (`Ex8 / γ* ≃+* ZMod 4`, normal vs. non-normal maximal hyperideals, and full classification of `Spec(Ex8)`).
- **`Papers.arxiv_2502_15748.Functoriality`** (`Papers/arxiv-2502.15748/Functoriality.lean`)
  - Section 4 functoriality (`thm4_3_*`–`thm4_8_*`) and Section 5 prime strongly regular relations (`sec5_*`): closed embedding `Spec(R / γ*) ↪ Spec(R)` onto `V(γ*(0))`, closure `cl(f*(Y)) = V(⋂_{Q ∈ Y} f⁻¹(Q))`, functoriality of `R ↦ R / γ*` and contravariant functoriality of `Spec(-)`, naturality diagram restricted to `V(γ*(0))`, and Zariski topology and functoriality on the space `V_R` of prime strongly regular relations (`V_R ≃ₜ V(γ*(0))`).
- **`Papers.arxiv_2502_15748.Errata`** (`Papers/arxiv-2502.15748/Errata.lean`)
  - Machine-checked counterexamples and amended statements for Remark 3.5, Corollary 3.13, Theorem 3.15, Proposition 3.30, Proposition 3.31, and Theorem 4.13(ii).
