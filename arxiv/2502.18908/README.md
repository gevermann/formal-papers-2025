# Almost Sure Linear Independence of Hilbert Space-Valued Random Vectors (`arXiv:2502.18908`)

Lean 4 formalization of Nizar El Idrissi and Hicham Zoubeir, *"Almost sure linear independence of absolutely continuous Hilbert space-valued random vectors with respect to a special class of Hilbert space probability measures"* (`arXiv:2502.18908`, revision dated `2025-10-05`, updated `2025-10-07`).

## Formalization Notes

### 1. Statement Discrepancy in Appendix B (`article.tex`, lines 309 and 314)

- **Source location**: `article.tex`, Appendix B (*"Finite dimensional affine subspaces are negligible in $H^k$ if they are in $H$"*), lines 309 and 314 (`arXiv:2502.18908`, revision dated `2025-10-05`).
- **Source statement**: Line 309 states:
  > *"We claim that under the condition that $Q(A) = 0$ for every finite dimensional affine subspace of $H$, we have $Q^{\otimes k}(A) = 0$ for every strict affine subspace of $H^k$ and for all $k \in \mathbb{N}^*$."*
- **Note**: Under the hypothesis that $Q$ vanishes only on *finite-dimensional* affine subspaces of $H$, the conclusion $Q^{\otimes k}(A) = 0$ holds for every *finite-dimensional* affine subspace $A$ of $H^k$ (matching the title of Appendix B and the inductive proof on lines 324–335, which verifies that the sections $C^A(v_k)$ are empty or finite-dimensional affine subspaces of $H^{k-1}$), and does **not** hold for arbitrary *strict* (infinite-dimensional closed) affine subspaces $A$ of $H^k$ when $\dim H = \infty$. (The corresponding result for *strict* affine subspaces $A$ of $H^k$ requires $Q$ to vanish on all *strict* affine subspaces of $H$, which is the subject of Appendix C.)
- **Counterexample in Lean**: `Papers.arxiv_2502_18908.appendixB_literal_counterexample` in `Papers/arxiv_2502_18908/AffineNegligibility.lean` constructs, on the infinite-dimensional real Hilbert space $H = \ell^2(\mathbb{N}, \mathbb{R})$ (`lp (fun _ : ℕ ↦ ℝ) 2`), the Borel probability measure $Q = \gamma_*(\mathrm{Leb}_{[0,1]})$ (`l2MomentMeasure 1`) supported on the shifted moment curve $\gamma(t) = (0, t/2, (t/2)^2, (t/2)^3, \dots)$. Because any nonzero linear relation among finitely many coordinates $j \ge 1$ reduces to a nonzero real polynomial with finitely many roots, $Q(F) = 0$ for every finite-dimensional affine subspace $F \subset H$. However, for every $k \ge 1$, the closed hyperplane
  $$A := \{(v_0, \dots, v_{k-1}) \in H^k : (v_0)_0 = 0\}$$
  is a measurable strict affine subspace of $H^k$ ($A \neq \top$) with $Q^{\otimes k}(A) = 1 \neq 0$.
- **Amended formalization**: `Papers.arxiv_2502_18908.measure_pi_eq_zero_of_finiteDimensional_affineSubspace` in `Papers/arxiv_2502_18908/AffineNegligibility.lean` formalizes the corrected Appendix B statement for finite-dimensional affine subspaces $A$ of $H^k$.

### 2. Added Separability Hypothesis in Theorem 1.1 and Appendix B

- **Affected declarations**:
  - Theorem 1.1 (`Papers.arxiv_2502_18908.almost_sure_linearIndependent`, `Papers.arxiv_2502_18908.prob_linearIndependent_eq_one`, `Papers.arxiv_2502_18908.measure_pi_det_gram_eq_zero`) in `Papers/arxiv_2502_18908/AlmostSureLinearIndependence.lean`.
  - Appendix B (`Papers.arxiv_2502_18908.measure_pi_eq_zero_of_finiteDimensional_affineSubspace`) in `Papers/arxiv_2502_18908/AffineNegligibility.lean`.
- **Note**: The formalization adds `[SecondCountableTopology H]` (separability) alongside `[BorelSpace H]`. In Lean/Mathlib, second-countability ensures that the Borel $\sigma$-algebra on the finite product $H^k$ (or $H^{k+1}$) coincides with the product $\sigma$-algebra (`Pi.borelSpace`), which is needed so that the continuous Gram determinant map $\det \circ \mathrm{Gram}$ (in Theorem 1.1) and closed finite-dimensional affine subspaces of $H^k$ (in Appendix B) are measurable with respect to the product $\sigma$-algebra before applying Fubini's theorem. Without separability (or a tightness/Radon assumption on $Q$), product-measurability of $\det \circ \mathrm{Gram}$ does not follow from continuity alone. Completeness of $H$ and completeness of $Q$ are not needed and are relaxed in the Lean statements, while `_hH : ¬ FiniteDimensional ℝ H` is retained to match Theorem 1.1 as stated (it is implied by `IsProbabilityMeasure Q` together with `hQ`).

### 3. Explicit Measurability Hypothesis in Appendix C

- **Affected declaration**: `Papers.arxiv_2502_18908.measure_pi_eq_zero_of_strict_affineSubspace` in `Papers/arxiv_2502_18908/AffineNegligibility.lean`.
- **Note**: Appendix C of `article.tex` applies Fubini's theorem to the indicator of an arbitrary strict affine subspace $A \subseteq H^{k+1}$, implicitly assuming that $A$ is measurable in the product $\sigma$-algebra. Because an infinite-dimensional strict affine subspace need not be closed or measurable in general, the Lean formalization adds the explicit hypothesis `MeasurableSet (A : Set (Fin k → H))` while avoiding any measurability assumption on the exceptional set $\alpha$ via outer-measure monotonicity.

## Source & Attribution

- **Title**: Almost sure linear independence of absolutely continuous Hilbert space-valued random vectors with respect to a special class of Hilbert space probability measures
- **Authors**: Nizar El Idrissi, Hicham Zoubeir
- **Copyright**: Copyright © 2025 Nizar El Idrissi and Hicham Zoubeir (retained under CC BY 4.0)
- **Source**: <https://arxiv.org/abs/2502.18908> (`arXiv:2502.18908`, revision dated `2025-10-05`, updated `2025-10-07`, `math.FA`, `math.PR`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`) — <https://creativecommons.org/licenses/by/4.0/> (legal code: <https://creativecommons.org/licenses/by/4.0/legalcode>)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (see Section 5 of <https://creativecommons.org/licenses/by/4.0/legalcode>).
- **Modifications / Adaptation Notice**: The Lean 4 source files (`Papers/arxiv_2502_18908.lean`, `Papers/arxiv_2502_18908/*.lean`) and documentation (`README.md`) are an AI-generated formalization adapted from the preprint, translating the mathematical definitions, statements, and proofs into Lean 4. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All declarations live in `namespace Papers.arxiv_2502_18908` and are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with no `sorry`s and no additional axioms. The formalization covers every proposition, theorem, equation, remark, and appendix in `article.tex` (`arXiv:2502.18908`, revision dated `2025-10-05`, updated `2025-10-07`), together with a non-vacuity witness on $\ell^2(\mathbb{N}, \mathbb{R})$ (`mainTheorem_joint_satisfiability`) and a counterexample and amended statement for the strict-vs-finite-dimensional typo in Appendix B (see `## Formalization Notes`).

## Module Map

- `Papers/arxiv_2502_18908.lean`: Root module re-exporting all three formalization modules.
- `Papers/arxiv_2502_18908/GramDeterminant.lean`:
  - `christensen_hasannasab_linearIndependent`: Christensen–Hasannasab shift criterion (Proposition 1.1).
  - `det_gram_eq_mul_infDist_sq`: Successive Gram determinant ratio formula $\det \mathrm{Gram}(v_0,\dots,v_k) = \det \mathrm{Gram}(v_0,\dots,v_{k-1})\, d(v_k, \mathrm{span}(v_0,\dots,v_{k-1}))^2$ (Appendix A).
  - `det_gram_fin_one`, `det_gram_nonneg`, `det_gram_pos_iff_linearIndependent`, `det_gram_eq_zero_iff_not_linearIndependent`, `det_gram_eq_zero_iff_exists_infDist_zero`, `infDist_span_eq_zero_iff_mem`, `continuous_gram`, `continuous_det_gram`.
- `Papers/arxiv_2502_18908/AffineNegligibility.lean`:
  - `measure_pi_finSucc_eq_map_snoc`: Product-measure Fubini decomposition along `Fin.snoc`.
  - `measure_pi_eq_zero_of_finiteDimensional_affineSubspace`: Repaired Appendix B theorem showing that finite-dimensional affine subspaces of $H^k$ are $Q^{\otimes k}$-null whenever $Q$ vanishes on finite-dimensional affine subspaces of $H$.
  - `l2MomentVec`, `l2MomentMeasure`, `l2MomentMeasure_affineSubspace_eq_zero`, `infiniteDimensional_l2`, `appendixB_literal_counterexample`: Explicit Borel probability measure on $\ell^2(\mathbb{N}, \mathbb{R})$ refuting the literal strict-subspace wording in Appendix B (`article.tex`, line 309).
  - `measure_pi_eq_zero_of_strict_affineSubspace`: Appendix C theorem showing that measurable strict affine subspaces of $H^k$ are $Q^{\otimes k}$-null whenever $Q$ vanishes on strict affine subspaces of $H$.
- `Papers/arxiv_2502_18908/AlmostSureLinearIndependence.lean`:
  - `measure_pi_det_gram_eq_zero`: Equation (1), $Q^{\otimes (k+1)}(\{(v_0,\dots,v_k) : \det \mathrm{Gram}(v_0,\dots,v_k) = 0\}) = 0$.
  - `integral_comp_prefix_eq_integral_rnDeriv`: Equation (2), Radon–Nikodym expectation identity.
  - `prob_det_gram_gt_ge_one_sub_exp`, `tendsto_integral_exp_neg_mul_det_gram`, `prob_det_gram_pos_eq_one`: Markov lower bound and Dominated Convergence Laplace limit yielding $P(\det G_k > 0) = 1$.
  - `almost_sure_linearIndependent`, `prob_linearIndependent_eq_one`: Main Theorem 1.1 ($P$-almost sure linear independence of $(e_n)_{n \in \mathbb{N}}$).
  - `prefix_map_absolutelyContinuous_pi_of_iIndepFun`, `rnDeriv_prefix_map_pi_ae_eq_prod`: Remark 2.1 (joint absolute continuity and product Radon–Nikodym derivative for independent random vectors).
  - `mainTheorem_joint_satisfiability`: Joint satisfiability of all hypotheses and conclusions of Theorem 1.1 on `lp (fun _ : ℕ ↦ ℝ) 2`.
