# $(\Theta, \Delta_\Theta, \mathbf{a})$-Cyclic Codes over $\mathbb{F}_q^l$ and Their Applications in the Construction of Quantum Codes

## Formalization Notes

Source: Akanksha, Anuj Kumar Bhagat, Ritumoni Sarma, *$(\Theta, \Delta_\Theta, \mathbf{a})$-cyclic codes over $\mathbb{F}_q^l$ and their applications in the construction of quantum codes*, [arXiv:2501.01708v1](https://arxiv.org/abs/2501.01708).

All three items below concern compiled statements in `main.tex` (`arXiv:2501.01708v1`).

### 1. Theorem 6.8: Omitted Gray-Matrix Orthogonality Hypothesis and Encoded Dimension Formula (`main.tex:566`)

- **Compiled source statement**: Theorem 6.8 (`main.tex:565–569`) constructs a quantum CSS code from a $(\Theta, 0, \mathbf{a})$-cyclic code $\mathcal{C} = \bigoplus_{i=1}^l \mathbf{e}_i \mathcal{C}_i$ over $\mathcal{R} = \mathbb{F}_q^l$ (with $\mathcal{C}_i = \langle g_i(x) \rangle$ of dimension $k_i = n - \deg g_i$, $x^n - a_i = h_i(x) g_i(x) = g_i(x) h_i(x)$, and $g_i \mid_r h_i^\dagger$) by applying the Gray map $\Phi$, without imposing the orthogonal-type Gray-matrix condition $M_i M_i^T = \lambda I_l$ ($\lambda \in \mathbb{F}_q^\times$) from Theorem 5.4, and states the quantum code parameters as $[[nl, \sum_{i=1}^l k_i - nl, d']]_q$.
- **Note**:
  1. Without $M_i M_i^T = \lambda I_l$ (or an equivalent dual-preservation hypothesis on $\Phi$), Euclidean dual-containment $\mathcal{C}^\perp \subseteq \mathcal{C}$ over $\mathcal{R}$ does not guarantee $\Phi(\mathcal{C})^\perp \subseteq \Phi(\mathcal{C})$ over $\mathbb{F}_q$.
  2. For a self-orthogonal CSS construction applied to $\Phi(\mathcal{C})^\perp \subseteq \Phi(\mathcal{C})$ where $\dim_{\mathbb{F}_q} \Phi(\mathcal{C}) = \sum_{i=1}^l k_i$ and $\dim_{\mathbb{F}_q} \Phi(\mathcal{C})^\perp = nl - \sum_{i=1}^l k_i$, the encoded quantum dimension is $2\sum_{i=1}^l k_i - nl$, whereas $\sum_{i=1}^l k_i - nl \le 0$ whenever $\sum_{i=1}^l k_i \le nl$ (e.g., $-3 < 0$ in Example 5 at `main.tex:671–688`, where the paper itself obtains $[[8, 2, 4]]_9$ with $2(3 + 2) - 8 = 2$).
- **Verified Lean counterexample**: `erratum_thm68_missing_orthogonal_gray_and_dim` in `Papers/arxiv-2501.01708/Examples.lean` instantiates Example 5's dual-containing code $\mathcal{C} = \mathbf{e}_1 \mathcal{C}_1 \oplus \mathbf{e}_2 \mathcal{C}_2$ over $\mathbb{F}_9^2$ with the invertible non-orthogonal Gray matrix $M_{\mathrm{bad}} = \begin{pmatrix} 1 & 1 \\ 0 & 1 \end{pmatrix} \in \mathrm{GL}_2(\mathbb{F}_9)$, proving $\mathcal{C}^\perp \subseteq \mathcal{C}$ yet $\Phi_{M_{\mathrm{bad}}}(\mathcal{C})^\perp \not\subseteq \Phi_{M_{\mathrm{bad}}}(\mathcal{C})$, while $(3 + 2) - 8 < 0$ and $2(3 + 2) - 8 = 2$.
- **Formalized statement**: `quantum_code_from_prod_skewConstacyclic` in `Papers/arxiv-2501.01708/QuantumCSS.lean` retains the two-sided factorization hypothesis $h_i(x) g_i(x) = x^n - a_i = g_i(x) h_i(x)$ (`hfac`, `hfac_comm`), adds the orthogonal-type Gray-matrix condition $M_j M_j^T = \lambda I_l$ (`hM`, with $\lambda \in F^\times$), omits any $nl < 2\sum k_i$ restriction (so $2\sum k_i = nl$ is included, as in Example 4's $[[12, 0, \ge 6]]_8$ code), and proves $\dim_{\mathbb{C}} Q = |F|^{2\sum_{i=1}^l (n - \deg g_i) - nl}$, `IsQuantumCodeOfDist α β Q ΦC.hammingMinDist`, and `ΦC.hammingMinDist = grayMinDist M C`.

### 2. Equation (6.3) and Lemma 6.9: Bilinearity and Quotient Well-Definedness of the Annihilator Pairing (`main.tex:573–584`)

- **Compiled source statement**: Subsubsection 6.1.1 defines $\langle f(x) \mid g(x) \rangle = (f(x) g(x) \bmod (x^n - \alpha))_0$ on $\mathbb{F}_q[x; \theta, \delta] / \langle x^n - \alpha \rangle$ (`main.tex:575–577`), and Lemma 6.9 (`main.tex:579–584`) asserts that this pairing is a symmetric nondegenerate $\mathbb{F}_q$-bilinear form in general (assuming $o(\theta) \mid n$ and $\theta(\alpha) = \alpha$).
- **Note**:
  1. When $\delta \neq 0$, the left ideal $\langle x^n - \alpha \rangle$ need not be two-sided, so changing a representative of $f(x)$ modulo left multiples of $x^n - \alpha$ alters $f(x)g(x) \bmod (x^n - \alpha)$ and its constant term.
  2. Even when $\delta = 0$, $o(\theta) \mid n$, and $\theta(\alpha) = \alpha$, if $\theta \neq \mathrm{id}$ then $\langle X \mid w X \rangle = \alpha \theta(w) \neq w \alpha = w \langle X \mid X \rangle$, violating right $\mathbb{F}_q$-linearity and symmetry $\langle w X \mid X \rangle = \alpha w \neq \alpha \theta(w) = \langle X \mid w X \rangle$. (In Remark 6.10 at `main.tex:599`, the paper restricts Theorems 6.11–6.13 to $\theta = \mathrm{id}$ and $\delta = 0$, where the form is indeed well-defined, symmetric, nondegenerate, and $\mathbb{F}_q$-bilinear.)
- **Verified Lean counterexample**: `erratum_lem69_skew_annihilator_pairing` in `Papers/arxiv-2501.01708/Examples.lean` verifies both failures over $\mathbb{F}_4$ with $\theta = \sigma_2$, $n = 2$, $\alpha = 1$: (1) with $\delta = \delta_{\sigma_2, w}$, $(X^2 - 1) \cdot C w \bmod (X^2 - 1)$ has nonzero constant term $w \neq 0$; (2) with $\delta = 0$, $\langle X \mid C w \cdot X \rangle \neq w \langle X \mid X \rangle$ and $\langle C w \cdot X \mid X \rangle \neq \langle X \mid C w \cdot X \rangle$.
- **Formalized statement**: `nondegenerate_annihilatorBilinForm` and `nondegenerate_annihilatorQuotPairing` in `Papers/arxiv-2501.01708/AnnihilatorDual.lean` establish symmetry, $\mathbb{F}_q$-bilinearity, quotient well-definedness, and nondegeneracy under $\theta = \mathrm{id}$ and $\delta = 0$.

### 3. Example 5: Field Notation Typo (`main.tex:672`)

- **Compiled source text**: Line 672 writes *"Consider the field $\mathbb{F}_9 := \mathbb{F}_2[w]$, where $w^2 + 2w + 2 = 0$"* (and $\mathcal{R}_3 := \mathbb{F}_9^2$).
- **Note**: $\mathbb{F}_2[w]$ has characteristic 2, whereas $\mathbb{F}_9$ is $\mathbb{F}_3[w]/(w^2 + 2w + 2)$, consistent with the mod-3 coefficients in lines 674–686 (`2x + w + 1`, etc.).
- **Formalization**: `ConcreteF9` in `Papers/arxiv-2501.01708/ConcreteFields.lean` and `example3_skewConstacyclic_f9` in `Papers/arxiv-2501.01708/Examples.lean` use $\mathbb{F}_3[w]/(w^2 + 2w + 2)$.

## Source & Attribution

- **Title**: *$(\Theta, \Delta_\Theta, \mathbf{a})$-cyclic codes over $\mathbb{F}_q^l$ and their applications in the construction of quantum codes*
- **Author(s)**: Akanksha, Anuj Kumar Bhagat, Ritumoni Sarma
- **Copyright**: Copyright © 2025 Akanksha, Anuj Kumar Bhagat, Ritumoni Sarma (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2501.01708 (`arXiv:2501.01708v1`); arXiv cs.IT (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This directory contains a Lean 4 formalization of `arXiv:2501.01708v1` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). It formalizes all definitions, lemmas, propositions, theorems, remarks, and Section 7 Examples 3–6 of the preprint (with amended statements for the three discrepancies documented in `## Formalization Notes`). In Section 7, Examples 3–6 (and a general prime-length repeated-root MDS theorem underlying Example 6) are formalized in full, while the remaining parameter-search rows of Tables 1–3 (generated in MAGMA/SageMath) and external `codetables.de` optimality comparisons are not formalized individually.

1. **Skew Derivations and Automorphisms on $\mathbb{F}_q^l$ (Sections 2–3)**:
   - Inner $\theta$-derivations `innerSigmaDeriv` ($\delta_{\theta,a}(r) = a(\theta(r) - r)$), proof that every $\theta$-derivation of a finite field is inner (`exists_eq_innerSigmaDeriv_of_finite`), and Frobenius-power characterization of finite-field automorphisms (`exists_pow_frobenius_of_finite`).
   - Product ring $\mathcal{R} = \mathrm{Fin}\, l \to F$, product automorphisms `prodAlgEquiv`, product skew derivations `prodInnerSigmaDeriv` (Lemma 3.1), componentwise decomposition (Lemma 3.2), commutation criterion $\Theta(\mathbf{s}) = \mathbf{s}$ (Lemma 3.3), and the prime-subfield specialization (Corollary 3.4).

2. **$(\Theta, \Delta_{\Theta,\mathbf{s}}, \mathbf{a})$-Cyclic Codes over $\mathbb{F}_q$ and $\mathbb{F}_q^l$ (Section 4)**:
   - Companion matrix `companionMatrix`, pseudo-linear shift `pseudoLinearTransform`, `IsSkewConstacyclic`, quotient linear equivalence `wordToOreQuot`, shift intertwining (Propositions 4.2 and 4.7), left submodule characterizations (Theorems 4.3 and 4.8), and unique monic right-divisor generator polynomial over a field with dimension $n - \deg g$ (Theorem 4.4).
   - Product decomposition $\mathcal{C} = \bigoplus_{i=1}^l \mathbf{e}_i \mathcal{C}_i$ (Theorem 4.10), generator tuple $\bar{g}(x) = \sum_{i=1}^l \mathbf{e}_i g_i(x)$ and cardinality $|\mathcal{C}| = |F|^{nl - \sum_i \deg g_i}$ (Theorem 4.11), and mixed prime-power product extension (`mixedProd_isSkewConstacyclic_decomp`, Remark 4.12).

3. **Gray Maps and Orthogonality Preservation (Section 5)**:
   - General Gray maps `IsGrayMap` (Definition 5.1) and invertible matrix-family Gray map `matrixGrayEquiv` / `matrixGrayFinEquiv` (Theorem 5.2).
   - Gray weight `grayWeight`, distance `grayMinDist`, $[nl, k, d_G]_q$ parameter preservation (Theorem 5.3), and Euclidean dual-containment preservation when $M_i M_i^T = \lambda I_l$ with $\lambda \in F^\times$ (`euclideanDual_matrixGrayFinEquiv_le`, Theorem 5.4).

4. **Euclidean Duals, Quantum CSS Constructions, and Annihilator Duals (Section 6)**:
   - Center criterion `X_pow_sub_C_mem_center`, Lemma 6.1 (`commute_of_mul_mem_center`), $(\theta, 0, \alpha^{-1})$-cyclicity of the Euclidean dual (Theorem 6.2), Boucher–Ulmer reciprocal `skewDagger` and dual generator (Theorem 6.3), Euclidean dual-containment criteria (Theorems 6.4 and 6.6), and product criterion `euclideanDual_le_prod_iff` (Lemma 6.5).
   - $q$-ary qudit space `QuditSpace`, Knill–Laflamme Pauli error detection `DetectsPauliError`, minimum distance `quantumMinDist`, `HasQuantumCodeParams`, `IsQuantumMDS`, `IsQuantumAlmostMDS`, and a proof of the $q$-ary Quantum Singleton Bound (`quantum_singleton_bound`).
   - Joint-stabilizer CSS code `cssCode`, Theorem 6.7 (`css_construction`, `css_selfDualContaining`), and amended Theorem 6.8 (`quantum_code_from_prod_skewConstacyclic`).
   - Annihilator pairing `annihilatorPairing` (Equation 6.3), Gram matrix `annihilatorGramMatrix`, repaired nondegeneracy and bilinearity for $(\mathrm{id}, 0, \alpha)$ (Lemma 6.9), non-invariance remark over $\mathbb{F}_4[x; \sigma_2, 0]/\langle x^6 - 1\rangle$ (Remark 6.10, Example 2), annihilator dual-containment (Theorem 6.11), and annihilator CSS constructions (`annihilator_css_construction`, `annihilator_dual_containing_quantum_code`, Theorems 6.12 and 6.13).

5. **Section 7 Examples and Formalization Notes Counterexamples (Section 7)**:
   - Explicit decidable finite fields `ConcreteF4`, `ConcreteF8`, `ConcreteF9`, verifying Example 3 ($[12, 3, 8]_4$ code over $\mathbb{F}_4$), Example 4 (self-dual $[12, 6, 6]_8$ and quantum $[[12, 0, \ge 6]]_8$ almost-MDS codes over $\mathbb{F}_8$), and Example 5 (dual-containing MDS $[8, 5, 4]_9$ and quantum MDS $[[8, 2, 4]]_9$ codes over $\mathbb{F}_9$).
   - General prime-length repeated-root MDS theorem (`repeatedRoot_constacyclic_isMDS`) and Example 6 ($[17, 10, 8]_{17}$ MDS code and $[[17, 3, 8]]_{17}$ MDS quantum code over $\mathbb{F}_{17}$).
   - Compiling Lean counterexamples (`erratum_thm68_missing_orthogonal_gray_and_dim`, `erratum_lem69_skew_annihilator_pairing`) backing `## Formalization Notes`.

## Section-to-Module Mapping

| Paper Section | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Sections 2–3 (Skew derivations on $\mathbb{F}_q^l$) | `Papers/arxiv-2501.01708/ProductSkewDerivations.lean` | `innerSigmaDeriv`, `exists_eq_innerSigmaDeriv_of_finite`, `exists_pow_frobenius_of_finite`, `prodAlgEquiv`, `prodInnerSigmaDeriv`, `prodInnerSigmaDeriv_comm_of_fix` |
| Subsection 4.1 (Codes over $\mathbb{F}_q$) | `Papers/arxiv-2501.01708/SkewConstacyclicField.lean` | `companionMatrix`, `pseudoLinearTransform`, `IsSkewConstacyclic`, `wordToOreQuot`, `skewConstacyclicCodeOfGen`, `existsUnique_monic_generator_skewConstacyclic`, `finrank_skewConstacyclicCodeOfGen` |
| Subsection 4.2 (Codes over $\mathbb{F}_q^l$) | `Papers/arxiv-2501.01708/SkewConstacyclicProduct.lean` | `stdIdemp`, `codewordProj`, `prodCodeOfComponents`, `isSkewConstacyclic_prod_iff`, `prod_skewConstacyclic_generator_and_card`, `mixedProd_isSkewConstacyclic_decomp` |
| Section 5 (Gray maps) | `Papers/arxiv-2501.01708/GrayMap.lean` | `IsGrayMap`, `matrixGrayEquiv`, `matrixGrayFinEquiv`, `grayWeight`, `grayMinDist`, `image_matrixGrayFinEquiv_parameters`, `euclideanDual_matrixGrayFinEquiv_le` |
| Subsection 6.1 (Euclidean duals) | `Papers/arxiv-2501.01708/EuclideanDualCyclic.lean` | `commute_of_mul_mem_center`, `X_pow_sub_C_mem_center`, `skewDagger`, `euclideanDual_eq_skewConstacyclicCodeOfGen_skewDagger`, `euclideanDual_le_iff_rightDvd_skewDagger`, `euclideanDual_le_prod_iff_rightDvd_skewDagger` |
| Section 2 & Subsection 6.1 (Quantum CSS) | `Papers/arxiv-2501.01708/QuantumCSS.lean` | `QuditSpace`, `DetectsPauliError`, `quantumMinDist`, `HasQuantumCodeParams`, `quantum_singleton_bound`, `cssCode`, `css_construction`, `quantum_code_from_prod_skewConstacyclic`, `gram_css_construction` |
| Subsubsection 6.1.1 (Annihilator duals) | `Papers/arxiv-2501.01708/AnnihilatorDual.lean` | `annihilatorPairing`, `annihilatorGramMatrix`, `mulGramEquiv`, `nondegenerate_annihilatorQuotPairing`, `annihilatorDual`, `annihilatorDual_le_iff_rightDvd`, `annihilator_css_construction`, `annihilator_dual_containing_quantum_code` |
| Section 7 Examples 3–5 & Formalization Notes | `Papers/arxiv-2501.01708/ConcreteFields.lean`, `Papers/arxiv-2501.01708/Examples.lean` | `ConcreteF4`, `ConcreteF8`, `ConcreteF9`, `example1_skewConstacyclic_f4`, `example2_skewConstacyclic_f8`, `example2_quantum_f8`, `example3_skewConstacyclic_f9`, `example3_quantum_f9`, `erratum_thm68_missing_orthogonal_gray_and_dim`, `erratum_lem69_skew_annihilator_pairing` |
| Section 7 Example 6 (Prime-length MDS) | `Papers/arxiv-2501.01708/RepeatedRootMDS.lean` | `card_support_ge_of_X_sub_C_pow_dvd`, `repeatedRoot_constacyclic_isMDS`, `example4_annihilator_mds_f17`, `example4_quantum_f17` |

## Axioms

- **Standard Lean axioms**: `propext`, `Classical.choice`, `Quot.sound`
- **Megatheorem axioms**: None.
