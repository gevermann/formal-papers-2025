module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Huiwen Zheng, Yifei Lou, Guoliang Tian,
   Chao Wang, "Tensor robust principal component analysis via the tensor nuclear over Frobenius
   norm", arXiv:2505.04063 (v1), https://arxiv.org/abs/2505.04063, DOI:
   https://doi.org/10.1007/s10915-025-02944-8. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2505_04063/README.md.
-/

public import Papers.arxiv_2505_04063.Defs
public import Papers.arxiv_2505_04063.Norms
public import Papers.arxiv_2505_04063.Recovery
public import Papers.arxiv_2505_04063.Subproblems
public import Papers.arxiv_2505_04063.TNFConvergence
public import Papers.arxiv_2505_04063.TNFCounterexamples
public import Papers.arxiv_2505_04063.TNFDescent
public import Papers.arxiv_2505_04063.TNFPlusConvergence
public import Papers.arxiv_2505_04063.TNFPlusDescent
public import Papers.arxiv_2505_04063.TNFPlusSubgrad
public import Papers.arxiv_2505_04063.TNFScalarOrbit
public import Papers.arxiv_2505_04063.TSVD

/-!
# Tensor Robust Principal Component Analysis via the Tensor Nuclear over Frobenius Norm

Formalization of Huiwen Zheng, Yifei Lou, Guoliang Tian, and Chao Wang, *Tensor robust principal
component analysis via the tensor nuclear over Frobenius norm*, *Journal of Scientific Computing*
(2025), DOI `10.1007/s10915-025-02944-8`, `arXiv:2505.04063v1`, under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`) with zero megatheorems.

## Summary of Results and Case-2 / Case-1 Findings

* **Case-2 refutation of Theorem 1 (`thm:TRPCA1`) and infeasibility of dual system `(S.14)`**
  (`Papers.arxiv_2505_04063.Recovery`):
  - `theorem_1_refuted` proves `¬ IsLocalMinTNF lam L₀ E₀` whenever `E₀ ≠ 0`, `r ≥ 1`, and `lam`
    satisfies the lower bound of the stated interval (perturbing along a single nonzero entry of
    `E₀` strictly decreases the objective at rate at least `lam - (1 + √r) / ‖L₀‖_F > 0`), and
    `theorem_1_standing_nonvacuous` exhibits an explicit `128 × 128 × 1` rank-`1` witness
    satisfying all standing and local hypotheses simultaneously with `¬ IsLocalMinTNF lam L₀ E₀`.
  - `dualCertS14_impossible_of_ne_zero` proves that the dual certificate system `(S.14)` of
    Theorem S.1 (`thm:PtPo`) is infeasible whenever `E₀ ≠ 0` and `r ≥ 1`, while
    `theorem_S1_ptpo` proves deterministic local minimality whenever `(S.14)` is satisfied (with
    concrete `128 × 128 × 1` non-vacuity witness `dualCertS14_nonvacuous_at_zero` at `E₀ = 0`).
  - Strictly dependent broken internal proof steps of Theorem 1 (`lemmabernoulli`,
    `lemmaomega1`–`lemmaomega3`, `inequality:Ber`, Lemmas S.8–S.10, and the golfing-scheme
    construction) are omitted without conditional wrappers.
* **Algorithmic subproblems and Case-1 repaired convergence theory for TNF-ADMM and TNF+-ADMM**
  (`Subproblems`, `TNFDescent`, `TNFCounterexamples`, `TNFConvergence`, `TNFPlusDescent`,
  `TNFPlusSubgrad`, `TNFPlusConvergence`):
  - Exact closed-form proximal operators (`tSVT`, `tensorShrink`, `cardanoScale`), strong-convexity
    gaps, Fermat conditions, and Lemma S.11 (`con:lemmaA4`).
  - Case-1 repairs and explicit `1 × 1 × 1` counterexamples for Lemma 1 (`lemma_1_tnf_Y_diff_sq_le`,
    `lemma_1_counterexample_at_zero`, `lemma_1_counterexample_four_coeff`), Lemma 2
    (`lemma_2_tnfLagrangian_descent`), Lemma 4 (`lemma_4_tnfPlus_YU_diff_sq_le`), and Lemma 5
    (`lemma_5_tnfPlusLagrangian_descent`, `lemma_5_paper_c8_missing_lambda_counterexample`).
  - Complete proofs of Lemma 3 (`lemma_3_tnfLagrangian_subgrad_bound`), Theorem 2
    (`theorem_2_tnf_admm_convergence`, `theorem_2_nonvacuous`), Lemma 6
    (`lemma_6_tnfPlusLagrangian_subgrad_bound`), and Theorem 3
    (`theorem_3_tnfPlus_admm_convergence`, `theorem_3_nonvacuous`).
-/

public section

namespace Papers.arxiv_2505_04063

end Papers.arxiv_2505_04063

end
