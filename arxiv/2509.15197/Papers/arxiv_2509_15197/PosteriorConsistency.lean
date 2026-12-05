module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anamitra Chaudhuri, Yang Ni, and Anirban
   Bhattacharya, "Consistent causal discovery with equal error variances: a least-squares
   perspective" (arXiv listing: "Consistent Bayesian causal discovery for structural equation
   models with equal error variances"), arXiv:2509.15197 (2026-03-23 revision),
   https://arxiv.org/abs/2509.15197. Original paper copyright (c) 2026 the authors, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md. -/

public import Papers.arxiv_2509_15197.MisspecifiedWilks

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Posterior DAG Selection Consistency (`arXiv:2509.15197`, Theorem 2)

Bayesian posterior odds, posterior DAG probabilities, unconditional asymptotic posterior tail
bounds, and posterior DAG selection consistency (`arXiv:2509.15197`, Section 3
`\label{thm:post_const}` and Appendix 1 lines 710–776):

1. **Posterior odds and posterior DAG probabilities**: `posteriorOdds` (`Π_n(γ₁, γ₂)`),
   `posteriorProb` (`π(γ | D_n)`), unconditional bounds `posteriorProb_nonneg` and
   `posteriorProb_le_one`, ratio identity `posteriorProb_div_posteriorProb`, reciprocal odds
   decomposition `one_sub_posteriorProb_le_sum_inv_posteriorOdds`, and disjoint partition of
   `Finset.univ.erase γ₀` into `strictSupergraphFinset` and `nonSupergraphFinset`.
2. **Posterior tail bounds (Theorem 2 `\label{thm:post_const}`)**:
   `posterior_inconsistency_bound`, establishing unconditionally for all `n ≥ 1` and all sample
   outcomes `ω` that
   `1 - π(γ* | D_n) ≤ n ^ (-1/2) * exp(U_n) + exp(-(np/2)(δ* + W_n)) * (1 + n) ^ (|γ*|/2)`
   with `U_n = O_p(1)` (`ProbabilityTheory.IsBigOProb`), `W_n = o_p(1)` (`TendstoInProb`), `g = n`,
   and bounded prior ratios `π(γ) / π(γ') ≤ C`, together with the complete-DAG refinement
   `posterior_inconsistency_bound_of_isCompleteDAG` and the empty-DAG boundary case
   `posterior_inconsistency_bound_of_eq_bot`.
3. **Posterior DAG selection consistency**: `tendstoInProb_posteriorProb_one` (`π(γ* | D_n) → 1`
   in `P*`-probability for every `0 < p` and every positive DAG prior `π`), together with
   non-vacuous instantiations on the non-Gaussian Rademacher chain witness `chainSEMFinThree` and
   complete-DAG witness `completeSEMFinThree` under `uniformDAGPrior 3`.

## Main declarations

- `Papers.arxiv_2509_15197.posteriorOdds`, `Papers.arxiv_2509_15197.posteriorProb`,
  `Papers.arxiv_2509_15197.posteriorProb_nonneg`,
  `Papers.arxiv_2509_15197.posteriorProb_le_one`,
  `Papers.arxiv_2509_15197.posteriorProb_div_posteriorProb`,
  `Papers.arxiv_2509_15197.one_sub_posteriorProb_le_sum_inv_posteriorOdds`
- `Papers.arxiv_2509_15197.posterior_inconsistency_bound`,
  `Papers.arxiv_2509_15197.posterior_inconsistency_bound_of_isCompleteDAG`,
  `Papers.arxiv_2509_15197.posterior_inconsistency_bound_of_eq_bot`,
  `Papers.arxiv_2509_15197.tendstoInProb_posteriorProb_one`
- `Papers.arxiv_2509_15197.chainSEMFinThree_posterior_inconsistency_bound`,
  `Papers.arxiv_2509_15197.chainSEMFinThree_tendstoInProb_posteriorProb_one`,
  `Papers.arxiv_2509_15197.completeSEMFinThree_posterior_inconsistency_bound`

## Source correspondence

- `BCDBiometrika.tex`:
  - Section 3 (`\eqref{eq:post_prob}`, lines 398–401) and Appendix 1 (lines 714–723):
    `posteriorOdds`, `posteriorProb`, `posteriorProb_nonneg`, `posteriorProb_le_one`,
    `posteriorProb_div_posteriorProb`.
  - Section 3 (`\label{thm:post_const}`, lines 404–419) and Appendix 1 (lines 724–776):
    `one_sub_posteriorProb_le_sum_inv_posteriorOdds`, `posterior_inconsistency_bound`,
    `posterior_inconsistency_bound_of_isCompleteDAG`,
    `posterior_inconsistency_bound_of_eq_bot`, `tendstoInProb_posteriorProb_one`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2509_15197

open Filter MeasureTheory ProbabilityTheory Topology
open scoped BigOperators Matrix ENNReal

/-! ### 1. Posterior Odds and Posterior DAG Probabilities -/

section PosteriorDefinitions

variable {n p : ℕ}

/-- Posterior odds `Π_n(γ₁, γ₂) = BF_n(γ₁, γ₂) * (π(γ₁) / π(γ₂))` in favor of `γ₁` over `γ₂`
(`arXiv:2509.15197`, Appendix 1, line 718). -/
noncomputable def posteriorOdds (X : Matrix (Fin n) (Fin p) ℝ)
    (π : AcyclicDigraph (Fin p) → ℝ) (g : ℝ)
    (γ₁ γ₂ : AcyclicDigraph (Fin p)) : ℝ :=
  bayesFactor X g (γ₁ : Digraph (Fin p)) (γ₂ : Digraph (Fin p)) * (π γ₁ / π γ₂)

/-- Definitional unfolding of `posteriorOdds`. -/
lemma posteriorOdds_def (X : Matrix (Fin n) (Fin p) ℝ)
    (π : AcyclicDigraph (Fin p) → ℝ) (g : ℝ)
    (γ₁ γ₂ : AcyclicDigraph (Fin p)) :
    posteriorOdds X π g γ₁ γ₂ =
      bayesFactor X g (γ₁ : Digraph (Fin p)) (γ₂ : Digraph (Fin p)) * (π γ₁ / π γ₂) := rfl

/-- Posterior probability `π(γ | D_n) ∝ m(D_n | γ) π(γ)` over `AcyclicDigraph (Fin p)`
(`arXiv:2509.15197`, Section 3, Equation `\eqref{eq:post_prob}`). -/
noncomputable def posteriorProb (X : Matrix (Fin n) (Fin p) ℝ)
    (π : AcyclicDigraph (Fin p) → ℝ) (g : ℝ)
    (γ : AcyclicDigraph (Fin p)) : ℝ :=
  (marginalLikelihood X g (γ : Digraph (Fin p)) * π γ) /
    ∑ γ' : AcyclicDigraph (Fin p), marginalLikelihood X g (γ' : Digraph (Fin p)) * π γ'

/-- Definitional unfolding of `posteriorProb`. -/
lemma posteriorProb_def (X : Matrix (Fin n) (Fin p) ℝ)
    (π : AcyclicDigraph (Fin p) → ℝ) (g : ℝ)
    (γ : AcyclicDigraph (Fin p)) :
    posteriorProb X π g γ =
      (marginalLikelihood X g (γ : Digraph (Fin p)) * π γ) /
        ∑ γ' : AcyclicDigraph (Fin p), marginalLikelihood X g (γ' : Digraph (Fin p)) * π γ' := rfl

/-- Unconditional nonnegativity of `posteriorProb X π g γ` for all `X`, `n`, `p`, and `0 < g`. -/
theorem posteriorProb_nonneg {g : ℝ} (hg : 0 < g) (X : Matrix (Fin n) (Fin p) ℝ)
    (π : AcyclicDigraph (Fin p) → ℝ) (hπ_pos : ∀ γ, 0 < π γ) (γ : AcyclicDigraph (Fin p)) :
    0 ≤ posteriorProb X π g γ := by
  rw [posteriorProb_def]
  exact div_nonneg (mul_nonneg (marginalLikelihood_nonneg hg X _) (hπ_pos γ).le)
    (Finset.sum_nonneg fun γ' _ ↦ mul_nonneg (marginalLikelihood_nonneg hg X _) (hπ_pos γ').le)

/-- Unconditional upper bound `posteriorProb X π g γ ≤ 1` for all `X`, `n`, `p`, and `0 < g`. -/
theorem posteriorProb_le_one {g : ℝ} (hg : 0 < g) (X : Matrix (Fin n) (Fin p) ℝ)
    (π : AcyclicDigraph (Fin p) → ℝ) (hπ_pos : ∀ γ, 0 < π γ) (γ : AcyclicDigraph (Fin p)) :
    posteriorProb X π g γ ≤ 1 := by
  rw [posteriorProb_def]
  refine div_le_one_of_le₀
    (Finset.single_le_sum (fun γ' _ ↦ mul_nonneg (marginalLikelihood_nonneg hg X _) (hπ_pos γ').le)
      (Finset.mem_univ γ))
    (Finset.sum_nonneg fun γ' _ ↦ mul_nonneg (marginalLikelihood_nonneg hg X _) (hπ_pos γ').le)

/-- Ratio of posterior probabilities equals posterior odds (`arXiv:2509.15197`, line 719). -/
theorem posteriorProb_div_posteriorProb (X : Matrix (Fin n) (Fin p) ℝ)
    (π : AcyclicDigraph (Fin p) → ℝ) (g : ℝ) (γ₁ γ₂ : AcyclicDigraph (Fin p))
    (hZ : ∑ γ' : AcyclicDigraph (Fin p), marginalLikelihood X g (γ' : Digraph (Fin p)) * π γ' ≠ 0) :
    posteriorProb X π g γ₁ / posteriorProb X π g γ₂ = posteriorOdds X π g γ₁ γ₂ := by
  rw [posteriorProb_def, posteriorProb_def, posteriorOdds_def, bayesFactor_def,
    div_div_div_cancel_right₀ hZ]
  ring

/-- Reciprocal posterior odds formula `(posteriorOdds X π g γ₀ γ)⁻¹`. -/
theorem inv_posteriorOdds_eq (X : Matrix (Fin n) (Fin p) ℝ)
    (π : AcyclicDigraph (Fin p) → ℝ) (g : ℝ) (γ₀ γ : AcyclicDigraph (Fin p)) :
    (posteriorOdds X π g γ₀ γ)⁻¹ =
      bayesFactor X g (γ : Digraph (Fin p)) (γ₀ : Digraph (Fin p)) * (π γ / π γ₀) := by
  rw [posteriorOdds_def, bayesFactor_def, bayesFactor_def, mul_inv, inv_div, inv_div]

/-- Posterior tail probability bound `1 - π(γ₀ | D_n) ≤ ∑_{γ ≠ γ₀} Π_n(γ₀, γ)⁻¹`
(`arXiv:2509.15197`, Appendix 1, line 766). -/
theorem one_sub_posteriorProb_le_sum_inv_posteriorOdds
    (X : Matrix (Fin n) (Fin p) ℝ)
    (π : AcyclicDigraph (Fin p) → ℝ) (g : ℝ) (γ₀ : AcyclicDigraph (Fin p))
    (hm_pos : ∀ γ : AcyclicDigraph (Fin p), 0 < marginalLikelihood X g (γ : Digraph (Fin p)))
    (hπ_pos : ∀ γ : AcyclicDigraph (Fin p), 0 < π γ) :
    1 - posteriorProb X π g γ₀ ≤
      ∑ γ ∈ (by classical exact Finset.univ.erase γ₀), (posteriorOdds X π g γ₀ γ)⁻¹ := by
  classical
  let w : AcyclicDigraph (Fin p) → ℝ := fun γ ↦ marginalLikelihood X g (γ : Digraph (Fin p)) * π γ
  have hw_pos : ∀ γ : AcyclicDigraph (Fin p), 0 < w γ := fun γ ↦ mul_pos (hm_pos γ) (hπ_pos γ)
  let Z : ℝ := ∑ γ : AcyclicDigraph (Fin p), w γ
  have hZ_eq : Z = w γ₀ + ∑ γ ∈ Finset.univ.erase γ₀, w γ :=
    (Finset.add_sum_erase Finset.univ w (Finset.mem_univ γ₀)).symm
  have hZ_pos : 0 < Z := by
    rw [hZ_eq]
    exact add_pos_of_pos_of_nonneg (hw_pos γ₀)
      (Finset.sum_nonneg fun γ _ ↦ (hw_pos γ).le)
  have hsum_eq :
      ∑ γ ∈ Finset.univ.erase γ₀, (posteriorOdds X π g γ₀ γ)⁻¹ =
        (∑ γ ∈ Finset.univ.erase γ₀, w γ) / w γ₀ := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun γ _ ↦ ?_
    rw [inv_posteriorOdds_eq, bayesFactor_def]
    dsimp only [w]
    field_simp [(hm_pos γ₀).ne', (hπ_pos γ₀).ne']
  have hsub_eq :
      1 - posteriorProb X π g γ₀ = (∑ γ ∈ Finset.univ.erase γ₀, w γ) / Z := by
    rw [posteriorProb_def]
    change 1 - w γ₀ / Z = (∑ γ ∈ Finset.univ.erase γ₀, w γ) / Z
    rw [one_sub_div hZ_pos.ne', hZ_eq, add_sub_cancel_left]
  rw [hsub_eq, hsum_eq]
  have hle_Z : w γ₀ ≤ Z := by
    rw [hZ_eq]
    exact le_add_of_nonneg_right (Finset.sum_nonneg fun γ _ ↦ (hw_pos γ).le)
  exact div_le_div_of_nonneg_left
    (Finset.sum_nonneg fun γ _ ↦ (hw_pos γ).le) (hw_pos γ₀) hle_Z

/-- Disjoint decomposition of `Finset.univ.erase γ₀` into strict acyclic supergraphs and acyclic
non-supergraphs of `γ₀` (`arXiv:2509.15197`, line 766). -/
theorem sum_erase_eq_sum_strictSupergraph_add_nonSupergraph
    (γ₀ : AcyclicDigraph (Fin p)) (f : AcyclicDigraph (Fin p) → ℝ) :
    ∑ γ ∈ (by classical exact Finset.univ.erase γ₀), f γ =
      (∑ γ ∈ strictSupergraphFinset (γ₀ : Digraph (Fin p)), f γ) +
        (∑ γ ∈ nonSupergraphFinset (γ₀ : Digraph (Fin p)), f γ) := by
  classical
  have hunion :
      Finset.univ.erase γ₀ =
        strictSupergraphFinset (γ₀ : Digraph (Fin p)) ∪
          nonSupergraphFinset (γ₀ : Digraph (Fin p)) := by
    ext γ
    simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_union,
      mem_strictSupergraphFinset_iff, mem_nonSupergraphFinset_iff]
    constructor
    · intro hne
      by_cases hle : (γ₀ : Digraph (Fin p)) ≤ (γ : Digraph (Fin p))
      · left
        refine lt_of_le_of_ne hle ?_
        intro heq
        exact hne (AcyclicDigraph.ext heq.symm)
      · exact Or.inr hle
    · rintro (hlt | hnot) heq
      · subst heq; exact lt_irrefl _ hlt
      · subst heq; exact hnot le_rfl
  have hdisj :
      Disjoint (strictSupergraphFinset (γ₀ : Digraph (Fin p)))
        (nonSupergraphFinset (γ₀ : Digraph (Fin p))) := by
    rw [Finset.disjoint_left]
    intro γ hlt hnot
    rw [mem_strictSupergraphFinset_iff] at hlt
    rw [mem_nonSupergraphFinset_iff] at hnot
    exact hnot hlt.le
  rw [hunion, Finset.sum_union hdisj]

end PosteriorDefinitions

/-! ### 2. Posterior Inconsistency Tail Bounds and Selection Consistency (Theorem 2) -/

section Theorem2

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {p : ℕ}

private noncomputable def lrSupergraphTerm (M : LinearEqualVarSEM Ω P p)
    (γ : Digraph (Fin p)) (n : ℕ) (ω : Fin n → Ω) : ℝ :=
  -((n * p : ℝ) / 2) *
    (Real.log (empiricalTotalVar (sampleMatrix M n ω) +
        (n : ℝ) * empiricalTotalRSS (sampleMatrix M n ω) M.dag) -
      Real.log (empiricalTotalVar (sampleMatrix M n ω) +
        (n : ℝ) * empiricalTotalRSS (sampleMatrix M n ω) γ))

private noncomputable def excessLogRatioErr (M : LinearEqualVarSEM Ω P p)
    (γ : Digraph (Fin p)) (n : ℕ) (ω : Fin n → Ω) : ℝ :=
  (Real.log (empiricalTotalVar (sampleMatrix M n ω) / (n : ℝ) +
      empiricalTotalRSS (sampleMatrix M n ω) γ) -
    Real.log (empiricalTotalVar (sampleMatrix M n ω) / (n : ℝ) +
      empiricalTotalRSS (sampleMatrix M n ω) M.dag)) -
    M.excessLogRisk γ

private lemma tendstoInProb_excessLogRatioErr (M : LinearEqualVarSEM Ω P p)
    {γ : Digraph (Fin p)} (hγ : γ.IsAcyclic) (hnot : ¬ M.dag ≤ γ) :
    TendstoInProb (sampleMeasure P) (excessLogRatioErr M γ) 0 := by
  have h1 := tendstoInProb_log_ratio_of_not_le M hγ hnot
  have h2 := h1.neg.sub (TendstoInProb.const (sampleMeasure P) (M.excessLogRisk γ))
  intro ε hε
  refine (h2 ε hε).congr' (Eventually.of_forall fun n ↦ ?_)
  congr 1; ext ω
  simp only [Set.mem_ofPred_eq, sub_zero, neg_neg, sub_self, excessLogRatioErr]
  have hr :
      -(Real.log (empiricalTotalVar (sampleMatrix M n ω) / (n : ℝ) +
          empiricalTotalRSS (sampleMatrix M n ω) M.dag) -
        Real.log (empiricalTotalVar (sampleMatrix M n ω) / (n : ℝ) +
          empiricalTotalRSS (sampleMatrix M n ω) γ)) - M.excessLogRisk γ =
      (Real.log (empiricalTotalVar (sampleMatrix M n ω) / (n : ℝ) +
          empiricalTotalRSS (sampleMatrix M n ω) γ) -
        Real.log (empiricalTotalVar (sampleMatrix M n ω) / (n : ℝ) +
          empiricalTotalRSS (sampleMatrix M n ω) M.dag)) - M.excessLogRisk γ := by ring
  rw [hr]

omit [IsProbabilityMeasure P] in
private lemma marginalLikelihood_pos_of_goodSampleEvent (hp : 0 < p) {n : ℕ} (hn : 0 < n)
    (M : LinearEqualVarSEM Ω P p) {ω : Fin n → Ω} (hgood : ω ∈ goodSampleEvent M n)
    (γ : AcyclicDigraph (Fin p)) :
    0 < marginalLikelihood (sampleMatrix M n ω) (n : ℝ) (γ : Digraph (Fin p)) := by
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hc₀ : 0 < ((p : ℝ) * M.σ ^ 2) / 2 := by
    have hσ : 0 < M.σ ^ 2 := pow_pos M.σ_pos 2
    positivity
  exact marginalLikelihood_pos hn hp hnR (sampleMatrix M n ω) (γ : Digraph (Fin p))
    (fun j ↦ hgood.1 γ j)
    (add_pos_of_nonneg_of_pos (empiricalTotalVar_nonneg _) (mul_pos hnR (hc₀.trans (hgood.2 γ))))

omit [IsProbabilityMeasure P] in
private lemma inv_posteriorOdds_strictSupergraph_le (hp : 0 < p) {n : ℕ} (hn : 0 < n)
    (M : LinearEqualVarSEM Ω P p) (π : AcyclicDigraph (Fin p) → ℝ)
    (hπ_pos : ∀ γ : AcyclicDigraph (Fin p), 0 < π γ)
    {C : ℝ} (_hC : 0 < C) (hπ_ratio : ∀ γ γ' : AcyclicDigraph (Fin p), π γ / π γ' ≤ C)
    {ω : Fin n → Ω} (hgood : ω ∈ goodSampleEvent M n)
    {γ : AcyclicDigraph (Fin p)} (hγ : γ ∈ strictSupergraphFinset M.dag) :
    (posteriorOdds (sampleMatrix M n ω) π (n : ℝ) M.acyclicDag γ)⁻¹ ≤
      (n : ℝ) ^ (-(1 : ℝ) / 2) * (C * Real.exp |lrSupergraphTerm M (γ : Digraph (Fin p)) n ω|) := by
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hc₀ : 0 < ((p : ℝ) * M.σ ^ 2) / 2 := by
    have hσ : 0 < M.σ ^ 2 := pow_pos M.σ_pos 2
    positivity
  have hDγ : ∀ j : Fin p,
      IsUnit (gramMatrix (parentDesignMatrix (sampleMatrix M n ω) (γ : Digraph (Fin p)) j)).det :=
    fun j ↦ hgood.1 γ j
  have hDstar : ∀ j : Fin p,
      IsUnit (gramMatrix (parentDesignMatrix (sampleMatrix M n ω) M.dag j)).det :=
    fun j ↦ hgood.1 M.acyclicDag j
  have hposγ : 0 < empiricalTotalVar (sampleMatrix M n ω) +
      (n : ℝ) * empiricalTotalRSS (sampleMatrix M n ω) (γ : Digraph (Fin p)) :=
    add_pos_of_nonneg_of_pos (empiricalTotalVar_nonneg _) (mul_pos hnR (hc₀.trans (hgood.2 γ)))
  have hposstar : 0 < empiricalTotalVar (sampleMatrix M n ω) +
      (n : ℝ) * empiricalTotalRSS (sampleMatrix M n ω) (M.acyclicDag : Digraph (Fin p)) :=
    add_pos_of_nonneg_of_pos (empiricalTotalVar_nonneg _)
      (mul_pos hnR (hc₀.trans (hgood.2 M.acyclicDag)))
  rw [inv_posteriorOdds_eq, bayesFactor_eq (p := p) hn hp hnR (sampleMatrix M n ω)
    (γ : Digraph (Fin p)) (M.acyclicDag : Digraph (Fin p)) hDγ hDstar hposγ hposstar]
  have hlt : M.dag < (γ : Digraph (Fin p)) := mem_strictSupergraphFinset_iff.mp hγ
  have harc_lt : M.dag.arcCount < (γ : Digraph (Fin p)).arcCount := arcCount_lt_of_lt hlt
  have hexp_le : (((M.dag.arcCount : ℝ) - (γ : Digraph (Fin p)).arcCount) / 2) ≤ -(1 : ℝ) / 2 := by
    have h1 : (M.dag.arcCount : ℝ) + 1 ≤ ((γ : Digraph (Fin p)).arcCount : ℝ) := by
      exact_mod_cast harc_lt
    linarith
  have hn1_ge1 : (1 : ℝ) ≤ 1 + (n : ℝ) := by linarith
  have hn_le_n1 : (n : ℝ) ≤ 1 + (n : ℝ) := by linarith
  have hpow_le :
      (1 + (n : ℝ)) ^ (((M.dag.arcCount : ℝ) - (γ : Digraph (Fin p)).arcCount) / 2) ≤
        (n : ℝ) ^ (-(1 : ℝ) / 2) := by
    calc (1 + (n : ℝ)) ^ (((M.dag.arcCount : ℝ) - (γ : Digraph (Fin p)).arcCount) / 2)
        ≤ (1 + (n : ℝ)) ^ (-(1 : ℝ) / 2) := Real.rpow_le_rpow_of_exponent_le hn1_ge1 hexp_le
      _ ≤ (n : ℝ) ^ (-(1 : ℝ) / 2) :=
          Real.rpow_le_rpow_of_nonpos hnR hn_le_n1 (by norm_num)
  have hlr_eq :
      ((empiricalTotalVar (sampleMatrix M n ω) +
          (n : ℝ) * empiricalTotalRSS (sampleMatrix M n ω) (γ : Digraph (Fin p))) /
        (empiricalTotalVar (sampleMatrix M n ω) +
          (n : ℝ) * empiricalTotalRSS (sampleMatrix M n ω) (M.acyclicDag : Digraph (Fin p)))) ^
          (-((n * p : ℝ) / 2)) =
        Real.exp (-lrSupergraphTerm M (γ : Digraph (Fin p)) n ω) := by
    rw [Real.rpow_def_of_pos (div_pos hposγ hposstar), Real.log_div hposγ.ne' hposstar.ne',
      mul_comm]
    congr 1
    dsimp only [lrSupergraphTerm]
    ring_nf
    rfl
  rw [hlr_eq]
  have hexp_bound :
      Real.exp (-lrSupergraphTerm M (γ : Digraph (Fin p)) n ω) ≤
        Real.exp |lrSupergraphTerm M (γ : Digraph (Fin p)) n ω| :=
    Real.exp_le_exp.mpr (neg_le_abs _)
  have h1 :
      Real.exp (-lrSupergraphTerm M (γ : Digraph (Fin p)) n ω) *
          (1 + (n : ℝ)) ^ (((M.dag.arcCount : ℝ) - (γ : Digraph (Fin p)).arcCount) / 2) ≤
        Real.exp |lrSupergraphTerm M (γ : Digraph (Fin p)) n ω| * (n : ℝ) ^ (-(1 : ℝ) / 2) :=
    mul_le_mul hexp_bound hpow_le (Real.rpow_nonneg (by positivity) _) (Real.exp_pos _).le
  have h2 :
      (Real.exp (-lrSupergraphTerm M (γ : Digraph (Fin p)) n ω) *
          (1 + (n : ℝ)) ^ (((M.dag.arcCount : ℝ) - (γ : Digraph (Fin p)).arcCount) / 2)) *
        (π γ / π M.acyclicDag) ≤
        (Real.exp |lrSupergraphTerm M (γ : Digraph (Fin p)) n ω| * (n : ℝ) ^ (-(1 : ℝ) / 2)) * C :=
    mul_le_mul h1 (hπ_ratio γ M.acyclicDag)
      (div_nonneg (hπ_pos γ).le (hπ_pos M.acyclicDag).le)
      (mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg hnR.le _))
  calc (Real.exp (-lrSupergraphTerm M (γ : Digraph (Fin p)) n ω) *
          (1 + (n : ℝ)) ^ (((M.dag.arcCount : ℝ) - (γ : Digraph (Fin p)).arcCount) / 2)) *
        (π γ / π M.acyclicDag)
      ≤ (Real.exp |lrSupergraphTerm M (γ : Digraph (Fin p)) n ω| * (n : ℝ) ^ (-(1 : ℝ) / 2)) * C :=
        h2
    _ = (n : ℝ) ^ (-(1 : ℝ) / 2) *
          (C * Real.exp |lrSupergraphTerm M (γ : Digraph (Fin p)) n ω|) := by ring

omit [IsProbabilityMeasure P] in
private lemma inv_posteriorOdds_nonSupergraph_le (hp : 0 < p) {n : ℕ} (hn : 0 < n)
    (M : LinearEqualVarSEM Ω P p) (π : AcyclicDigraph (Fin p) → ℝ)
    (hπ_pos : ∀ γ : AcyclicDigraph (Fin p), 0 < π γ)
    {C : ℝ} (_hC : 0 < C) (hπ_ratio : ∀ γ γ' : AcyclicDigraph (Fin p), π γ / π γ' ≤ C)
    {ω : Fin n → Ω} (hgood : ω ∈ goodSampleEvent M n)
    {γ : AcyclicDigraph (Fin p)} (hγ : γ ∈ nonSupergraphFinset M.dag) :
    (posteriorOdds (sampleMatrix M n ω) π (n : ℝ) M.acyclicDag γ)⁻¹ ≤
      C * Real.exp (-((n * p : ℝ) / 2) *
          (M.minExcessLogRisk - |excessLogRatioErr M (γ : Digraph (Fin p)) n ω|)) *
        (1 + (n : ℝ)) ^ ((M.dag.arcCount : ℝ) / 2) := by
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hc₀ : 0 < ((p : ℝ) * M.σ ^ 2) / 2 := by
    have hσ : 0 < M.σ ^ 2 := pow_pos M.σ_pos 2
    positivity
  have hDγ : ∀ j : Fin p,
      IsUnit (gramMatrix (parentDesignMatrix (sampleMatrix M n ω) (γ : Digraph (Fin p)) j)).det :=
    fun j ↦ hgood.1 γ j
  have hDstar : ∀ j : Fin p,
      IsUnit (gramMatrix (parentDesignMatrix (sampleMatrix M n ω) M.dag j)).det :=
    fun j ↦ hgood.1 M.acyclicDag j
  have hposγ : 0 < empiricalTotalVar (sampleMatrix M n ω) +
      (n : ℝ) * empiricalTotalRSS (sampleMatrix M n ω) (γ : Digraph (Fin p)) :=
    add_pos_of_nonneg_of_pos (empiricalTotalVar_nonneg _) (mul_pos hnR (hc₀.trans (hgood.2 γ)))
  have hposstar : 0 < empiricalTotalVar (sampleMatrix M n ω) +
      (n : ℝ) * empiricalTotalRSS (sampleMatrix M n ω) M.dag :=
    add_pos_of_nonneg_of_pos (empiricalTotalVar_nonneg _)
      (mul_pos hnR (hc₀.trans (hgood.2 M.acyclicDag)))
  rw [inv_posteriorOdds_eq, bayesFactor_eq (p := p) hn hp hnR (sampleMatrix M n ω)
    (γ : Digraph (Fin p)) (M.acyclicDag : Digraph (Fin p)) hDγ hDstar hposγ hposstar]
  have hnot : ¬ M.dag ≤ (γ : Digraph (Fin p)) := mem_nonSupergraphFinset_iff.mp hγ
  have hgap : M.minExcessLogRisk ≤ M.excessLogRisk (γ : Digraph (Fin p)) :=
    M.minExcessLogRisk_le_excessLogRisk hnot
  have hnum_div : 0 < empiricalTotalVar (sampleMatrix M n ω) / (n : ℝ) +
      empiricalTotalRSS (sampleMatrix M n ω) (γ : Digraph (Fin p)) :=
    add_pos_of_nonneg_of_pos (div_nonneg (empiricalTotalVar_nonneg _) hnR.le)
      (hc₀.trans (hgood.2 γ))
  have hden_div : 0 < empiricalTotalVar (sampleMatrix M n ω) / (n : ℝ) +
      empiricalTotalRSS (sampleMatrix M n ω) M.dag :=
    add_pos_of_nonneg_of_pos (div_nonneg (empiricalTotalVar_nonneg _) hnR.le)
      (hc₀.trans (hgood.2 M.acyclicDag))
  have hratio_eq :
      (empiricalTotalVar (sampleMatrix M n ω) +
          (n : ℝ) * empiricalTotalRSS (sampleMatrix M n ω) (γ : Digraph (Fin p))) /
        (empiricalTotalVar (sampleMatrix M n ω) +
          (n : ℝ) * empiricalTotalRSS (sampleMatrix M n ω) M.dag) =
        (empiricalTotalVar (sampleMatrix M n ω) / (n : ℝ) +
            empiricalTotalRSS (sampleMatrix M n ω) (γ : Digraph (Fin p))) /
          (empiricalTotalVar (sampleMatrix M n ω) / (n : ℝ) +
            empiricalTotalRSS (sampleMatrix M n ω) M.dag) := by
    field_simp [hnR.ne']
  have hlog_eq :
      Real.log ((empiricalTotalVar (sampleMatrix M n ω) +
          (n : ℝ) * empiricalTotalRSS (sampleMatrix M n ω) (γ : Digraph (Fin p))) /
        (empiricalTotalVar (sampleMatrix M n ω) +
          (n : ℝ) * empiricalTotalRSS (sampleMatrix M n ω) M.dag)) =
        M.excessLogRisk (γ : Digraph (Fin p)) +
          excessLogRatioErr M (γ : Digraph (Fin p)) n ω := by
    rw [hratio_eq, Real.log_div hnum_div.ne' hden_div.ne']
    dsimp only [excessLogRatioErr]
    ring
  have hlog_ge :
      M.minExcessLogRisk - |excessLogRatioErr M (γ : Digraph (Fin p)) n ω| ≤
        Real.log ((empiricalTotalVar (sampleMatrix M n ω) +
            (n : ℝ) * empiricalTotalRSS (sampleMatrix M n ω) (γ : Digraph (Fin p))) /
          (empiricalTotalVar (sampleMatrix M n ω) +
            (n : ℝ) * empiricalTotalRSS (sampleMatrix M n ω) M.dag)) := by
    rw [hlog_eq]
    linarith [neg_abs_le (excessLogRatioErr M (γ : Digraph (Fin p)) n ω)]
  have hexp_arg :
      -((n * p : ℝ) / 2) *
          Real.log ((empiricalTotalVar (sampleMatrix M n ω) +
              (n : ℝ) * empiricalTotalRSS (sampleMatrix M n ω) (γ : Digraph (Fin p))) /
            (empiricalTotalVar (sampleMatrix M n ω) +
              (n : ℝ) * empiricalTotalRSS (sampleMatrix M n ω) M.dag)) ≤
        -((n * p : ℝ) / 2) *
          (M.minExcessLogRisk - |excessLogRatioErr M (γ : Digraph (Fin p)) n ω|) := by
    have hnonpos : -((n * p : ℝ) / 2) ≤ 0 := by nlinarith
    exact mul_le_mul_of_nonpos_left hlog_ge hnonpos
  have hrpow1 :
      ((empiricalTotalVar (sampleMatrix M n ω) +
          (n : ℝ) * empiricalTotalRSS (sampleMatrix M n ω) (γ : Digraph (Fin p))) /
        (empiricalTotalVar (sampleMatrix M n ω) +
          (n : ℝ) * empiricalTotalRSS (sampleMatrix M n ω) M.dag)) ^ (-((n * p : ℝ) / 2)) ≤
        Real.exp (-((n * p : ℝ) / 2) *
          (M.minExcessLogRisk - |excessLogRatioErr M (γ : Digraph (Fin p)) n ω|)) := by
    rw [Real.rpow_def_of_pos (div_pos hposγ hposstar), mul_comm]
    exact Real.exp_le_exp.mpr hexp_arg
  have hn1_ge1 : (1 : ℝ) ≤ 1 + (n : ℝ) := by linarith
  have harc_exp_le :
      (((M.dag.arcCount : ℝ) - (γ : Digraph (Fin p)).arcCount) / 2) ≤
        (M.dag.arcCount : ℝ) / 2 := by
    have hnonneg : (0 : ℝ) ≤ ((γ : Digraph (Fin p)).arcCount : ℝ) := Nat.cast_nonneg _
    linarith
  have hrpow2 :
      (1 + (n : ℝ)) ^ (((M.dag.arcCount : ℝ) - (γ : Digraph (Fin p)).arcCount) / 2) ≤
        (1 + (n : ℝ)) ^ ((M.dag.arcCount : ℝ) / 2) :=
    Real.rpow_le_rpow_of_exponent_le hn1_ge1 harc_exp_le
  have h1 :
      ((empiricalTotalVar (sampleMatrix M n ω) +
          (n : ℝ) * empiricalTotalRSS (sampleMatrix M n ω) (γ : Digraph (Fin p))) /
        (empiricalTotalVar (sampleMatrix M n ω) +
          (n : ℝ) * empiricalTotalRSS (sampleMatrix M n ω) M.dag)) ^ (-((n * p : ℝ) / 2)) *
        (1 + (n : ℝ)) ^ (((M.dag.arcCount : ℝ) - (γ : Digraph (Fin p)).arcCount) / 2) ≤
        Real.exp (-((n * p : ℝ) / 2) *
            (M.minExcessLogRisk - |excessLogRatioErr M (γ : Digraph (Fin p)) n ω|)) *
          (1 + (n : ℝ)) ^ ((M.dag.arcCount : ℝ) / 2) :=
    mul_le_mul hrpow1 hrpow2 (Real.rpow_nonneg (by positivity) _) (Real.exp_pos _).le
  have h2 :
      (((empiricalTotalVar (sampleMatrix M n ω) +
          (n : ℝ) * empiricalTotalRSS (sampleMatrix M n ω) (γ : Digraph (Fin p))) /
        (empiricalTotalVar (sampleMatrix M n ω) +
          (n : ℝ) * empiricalTotalRSS (sampleMatrix M n ω) M.dag)) ^ (-((n * p : ℝ) / 2)) *
        (1 + (n : ℝ)) ^ (((M.dag.arcCount : ℝ) - (γ : Digraph (Fin p)).arcCount) / 2)) *
        (π γ / π M.acyclicDag) ≤
        (Real.exp (-((n * p : ℝ) / 2) *
            (M.minExcessLogRisk - |excessLogRatioErr M (γ : Digraph (Fin p)) n ω|)) *
          (1 + (n : ℝ)) ^ ((M.dag.arcCount : ℝ) / 2)) * C :=
    mul_le_mul h1 (hπ_ratio γ M.acyclicDag)
      (div_nonneg (hπ_pos γ).le (hπ_pos M.acyclicDag).le)
      (mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg (by positivity) _))
  calc (((empiricalTotalVar (sampleMatrix M n ω) +
          (n : ℝ) * empiricalTotalRSS (sampleMatrix M n ω) (γ : Digraph (Fin p))) /
        (empiricalTotalVar (sampleMatrix M n ω) +
          (n : ℝ) * empiricalTotalRSS (sampleMatrix M n ω) M.dag)) ^ (-((n * p : ℝ) / 2)) *
        (1 + (n : ℝ)) ^ (((M.dag.arcCount : ℝ) - (γ : Digraph (Fin p)).arcCount) / 2)) *
        (π γ / π M.acyclicDag)
      ≤ (Real.exp (-((n * p : ℝ) / 2) *
            (M.minExcessLogRisk - |excessLogRatioErr M (γ : Digraph (Fin p)) n ω|)) *
          (1 + (n : ℝ)) ^ ((M.dag.arcCount : ℝ) / 2)) * C := h2
    _ = C * Real.exp (-((n * p : ℝ) / 2) *
          (M.minExcessLogRisk - |excessLogRatioErr M (γ : Digraph (Fin p)) n ω|)) *
        (1 + (n : ℝ)) ^ ((M.dag.arcCount : ℝ) / 2) := by ring

private lemma tendstoInProb_abs_zero {α : ℕ → Type*} [∀ n, MeasurableSpace (α n)]
    {μ : ∀ n, Measure (α n)} {Z : ∀ n, α n → ℝ} (hZ : TendstoInProb μ Z 0) :
    TendstoInProb μ (fun n ω ↦ |Z n ω|) 0 := by
  intro ε hε
  simpa only [sub_zero, abs_abs] using hZ ε hε

private lemma isBigOProb_log_one_add_mul_exp_sum {α : ℕ → Type*} [∀ n, MeasurableSpace (α n)]
    {μ : ∀ n, Measure (α n)} [∀ n, IsProbabilityMeasure (μ n)] {ι : Type*} (s : Finset ι)
    {C : ℝ} (hC : 0 ≤ C) {X : ι → ∀ n, α n → ℝ}
    (hX : ∀ i ∈ s, IsBigOProb μ (X i) (fun _ _ ↦ 1)) :
    IsBigOProb μ (fun n ω ↦ Real.log (1 + C * ∑ i ∈ s, Real.exp |X i n ω|)) (fun _ _ ↦ 1) := by
  have hsum : IsBigOProb μ (fun n ω ↦ ∑ i ∈ s, |X i n ω|) (fun _ _ ↦ 1) :=
    IsBigOProb.sum s fun i hi ↦ (hX i hi).mono_left fun n ω ↦ by rw [abs_abs]
  have hconst : IsBigOProb μ (fun _ _ ↦ Real.log (1 + C * (s.card : ℝ))) (fun _ _ ↦ 1) :=
    (TendstoInProb.const μ _).isBigOProb_one
  refine (hconst.add hsum).mono_left fun n ω ↦ ?_
  have hsum_exp_nn : 0 ≤ ∑ i ∈ s, Real.exp |X i n ω| :=
    Finset.sum_nonneg fun i _ ↦ (Real.exp_pos _).le
  have harg_ge1 : 1 ≤ 1 + C * ∑ i ∈ s, Real.exp |X i n ω| := by nlinarith
  have hlog_nn : 0 ≤ Real.log (1 + C * ∑ i ∈ s, Real.exp |X i n ω|) :=
    Real.log_nonneg harg_ge1
  rw [abs_of_nonneg hlog_nn]
  have hexp_le :
      ∑ i ∈ s, Real.exp |X i n ω| ≤ (s.card : ℝ) * Real.exp (∑ i ∈ s, |X i n ω|) := by
    calc ∑ i ∈ s, Real.exp |X i n ω|
        ≤ ∑ _i ∈ s, Real.exp (∑ j ∈ s, |X j n ω|) := by
          refine Finset.sum_le_sum fun i hi ↦ Real.exp_le_exp.mpr ?_
          exact Finset.single_le_sum (f := fun j ↦ |X j n ω|) (fun j _ ↦ abs_nonneg _) hi
      _ = (s.card : ℝ) * Real.exp (∑ j ∈ s, |X j n ω|) := by simp
  have hexp_ge1 : 1 ≤ Real.exp (∑ i ∈ s, |X i n ω|) :=
    Real.one_le_exp (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
  have hprod_le :
      1 + C * ∑ i ∈ s, Real.exp |X i n ω| ≤
        (1 + C * (s.card : ℝ)) * Real.exp (∑ i ∈ s, |X i n ω|) := by
    nlinarith
  have hlog_le :
      Real.log (1 + C * ∑ i ∈ s, Real.exp |X i n ω|) ≤
        Real.log ((1 + C * (s.card : ℝ)) * Real.exp (∑ i ∈ s, |X i n ω|)) :=
    Real.log_le_log (by linarith) hprod_le
  rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp] at hlog_le
  exact hlog_le.trans (le_abs_self _)

private noncomputable def supergraphUpperBound (M : LinearEqualVarSEM Ω P p) (C : ℝ)
    (n : ℕ) (ω : Fin n → Ω) : ℝ := by
  classical
  exact if ω ∈ goodSampleEvent M n then
    Real.log (1 + C * ∑ γ ∈ strictSupergraphFinset M.dag,
      Real.exp |lrSupergraphTerm M (γ : Digraph (Fin p)) n ω|)
  else Real.log (n : ℝ) / 2

private lemma isBigOProb_supergraphUpperBound (hp : 0 < p) (M : LinearEqualVarSEM Ω P p)
    {C : ℝ} (hC : 0 < C) :
    IsBigOProb (sampleMeasure P) (supergraphUpperBound M C) (fun _ _ ↦ 1) := by
  classical
  have hU₀ :
      IsBigOProb (sampleMeasure P)
        (fun n ω ↦ Real.log (1 + C * ∑ γ ∈ strictSupergraphFinset M.dag,
          Real.exp |lrSupergraphTerm M (γ : Digraph (Fin p)) n ω|))
        (fun _ _ ↦ 1) :=
    isBigOProb_log_one_add_mul_exp_sum (strictSupergraphFinset M.dag) hC.le fun γ hγ ↦
      isBigOProb_shifted_lr_of_le hp M γ.isAcyclic
        (mem_strictSupergraphFinset_iff.mp hγ).le
  refine isBigOProb_one_congr_of_tendsto_prob_one (measurableSet_goodSampleEvent M)
    (tendsto_prob_goodSampleEvent hp M) hU₀ (Eventually.of_forall fun n ω hω ↦ ?_)
  dsimp only [supergraphUpperBound]
  exact ite_eq_left_iff.mpr fun hnot ↦ absurd hω hnot

omit [IsProbabilityMeasure P] in
private lemma sum_strictSupergraph_inv_posteriorOdds_le (hp : 0 < p) {n : ℕ} (hn : 0 < n)
    (M : LinearEqualVarSEM Ω P p) (π : AcyclicDigraph (Fin p) → ℝ)
    (hπ_pos : ∀ γ : AcyclicDigraph (Fin p), 0 < π γ)
    {C : ℝ} (hC : 0 < C) (hπ_ratio : ∀ γ γ' : AcyclicDigraph (Fin p), π γ / π γ' ≤ C)
    {ω : Fin n → Ω} (hgood : ω ∈ goodSampleEvent M n) :
    (∑ γ ∈ strictSupergraphFinset M.dag,
        (posteriorOdds (sampleMatrix M n ω) π (n : ℝ) M.acyclicDag γ)⁻¹) ≤
      (n : ℝ) ^ (-(1 : ℝ) / 2) * Real.exp (supergraphUpperBound M C n ω) := by
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  dsimp only [supergraphUpperBound]
  split_ifs
  calc ∑ γ ∈ strictSupergraphFinset M.dag,
          (posteriorOdds (sampleMatrix M n ω) π (n : ℝ) M.acyclicDag γ)⁻¹
      ≤ ∑ γ ∈ strictSupergraphFinset M.dag,
          (n : ℝ) ^ (-(1 : ℝ) / 2) *
            (C * Real.exp |lrSupergraphTerm M (γ : Digraph (Fin p)) n ω|) := by
        refine Finset.sum_le_sum fun γ hγ ↦ ?_
        exact inv_posteriorOdds_strictSupergraph_le hp hn M π hπ_pos hC hπ_ratio hgood hγ
    _ = (n : ℝ) ^ (-(1 : ℝ) / 2) *
          (C * ∑ γ ∈ strictSupergraphFinset M.dag,
            Real.exp |lrSupergraphTerm M (γ : Digraph (Fin p)) n ω|) := by
        rw [← Finset.mul_sum, ← Finset.mul_sum]
    _ ≤ (n : ℝ) ^ (-(1 : ℝ) / 2) *
          Real.exp (Real.log (1 + C * ∑ γ ∈ strictSupergraphFinset M.dag,
            Real.exp |lrSupergraphTerm M (γ : Digraph (Fin p)) n ω|)) := by
        refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hnR.le _)
        have harg_pos :
            0 < 1 + C * ∑ γ ∈ strictSupergraphFinset M.dag,
              Real.exp |lrSupergraphTerm M (γ : Digraph (Fin p)) n ω| := by
          have hnn : 0 ≤ ∑ γ ∈ strictSupergraphFinset M.dag,
              Real.exp |lrSupergraphTerm M (γ : Digraph (Fin p)) n ω| :=
            Finset.sum_nonneg fun _ _ ↦ (Real.exp_pos _).le
          have hmul : 0 ≤ C * ∑ γ ∈ strictSupergraphFinset M.dag,
              Real.exp |lrSupergraphTerm M (γ : Digraph (Fin p)) n ω| :=
            mul_nonneg hC.le hnn
          linarith
        rw [Real.exp_log harg_pos]
        linarith

omit [IsProbabilityMeasure P] in
private lemma supergraphUpperBound_of_not_mem (M : LinearEqualVarSEM Ω P p) (C : ℝ)
    {n : ℕ} {ω : Fin n → Ω} (hgω : ω ∉ goodSampleEvent M n) :
    supergraphUpperBound M C n ω = Real.log (n : ℝ) / 2 := by
  classical
  dsimp only [supergraphUpperBound]
  exact ite_eq_right_iff.mpr fun h ↦ absurd h hgω

private lemma rpow_neg_half_mul_exp_log_div_two {n : ℕ} (hn : 0 < n) :
    (n : ℝ) ^ (-(1 : ℝ) / 2) * Real.exp (Real.log (n : ℝ) / 2) = 1 := by
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  rw [Real.rpow_def_of_pos hnR, ← Real.exp_add]
  have hexp0 : Real.log (n : ℝ) * (-(1 : ℝ) / 2) + Real.log (n : ℝ) / 2 = 0 := by ring
  rw [hexp0, Real.exp_zero]

private noncomputable def nonSupergraphErrShift (M : LinearEqualVarSEM Ω P p) (C : ℝ)
    (n : ℕ) (ω : Fin n → Ω) : ℝ :=
  if n = 0 then 0
  else -((∑ γ ∈ nonSupergraphFinset M.dag, |excessLogRatioErr M (γ : Digraph (Fin p)) n ω|) +
    (2 / ((n * p : ℝ))) * Real.log (1 + C * ((nonSupergraphFinset M.dag).card : ℝ)))

private lemma tendstoInProb_nonSupergraphErrShift (hp : 0 < p) (M : LinearEqualVarSEM Ω P p)
    (C : ℝ) :
    TendstoInProb (sampleMeasure P) (nonSupergraphErrShift M C) 0 := by
  let nonSupSet := nonSupergraphFinset M.dag
  have hsum_err :
      TendstoInProb (sampleMeasure P)
        (fun n ω ↦ ∑ γ ∈ nonSupSet, |excessLogRatioErr M (γ : Digraph (Fin p)) n ω|) 0 := by
    simpa using tendstoInProb_finset_sum nonSupSet fun γ hγ ↦
      tendstoInProb_abs_zero (tendstoInProb_excessLogRatioErr M γ.isAcyclic
        (mem_nonSupergraphFinset_iff.mp hγ))
  have hdet_tendsto :
      Tendsto (fun n : ℕ ↦ (2 / ((n * p : ℝ))) * Real.log (1 + C * (nonSupSet.card : ℝ)))
        atTop (nhds 0) := by
    have hpR : (0 : ℝ) < p := Nat.cast_pos.mpr hp
    have hdiv :
        Tendsto (fun n : ℕ ↦ (2 * Real.log (1 + C * (nonSupSet.card : ℝ)) / (p : ℝ)) / (n : ℝ))
          atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    refine hdiv.congr fun n ↦ ?_
    ring
  have hdet_prob :
      TendstoInProb (sampleMeasure P)
        (fun n _ ↦ (2 / ((n * p : ℝ))) * Real.log (1 + C * (nonSupSet.card : ℝ))) 0 := by
    intro ε hε
    have hev := hdet_tendsto.eventually (Metric.ball_mem_nhds 0 hε)
    refine tendsto_atTop_of_eventually_const (i₀ := Classical.choose (eventually_atTop.mp hev))
      fun n hn ↦ ?_
    have hball := Classical.choose_spec (eventually_atTop.mp hev) n hn
    rw [Real.dist_eq, sub_zero] at hball
    have hemp : {ω : Fin n → Ω |
        ε ≤ |(2 / ((n * p : ℝ))) * Real.log (1 + C * (nonSupSet.card : ℝ)) - 0|} = ∅ := by
      ext ω; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
      simpa [sub_zero] using hball
    rw [hemp]; simp
  have hneg_sum := (hsum_err.add hdet_prob).neg
  simp only [add_zero, neg_zero] at hneg_sum
  intro ε hε
  have hev : ∀ᶠ n : ℕ in atTop,
      (sampleMeasure P n).real {ω | ε ≤ |nonSupergraphErrShift M C n ω - 0|} =
        (sampleMeasure P n).real
          {ω | ε ≤ |-((∑ γ ∈ nonSupSet, |excessLogRatioErr M (γ : Digraph (Fin p)) n ω|) +
            (2 / ((n * p : ℝ))) * Real.log (1 + C * (nonSupSet.card : ℝ))) - 0|} := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    congr 1; ext ω
    simp [nonSupergraphErrShift, nonSupSet, Nat.ne_of_gt (by omega : 0 < n)]
  exact (hneg_sum ε hε).congr' (hev.mono fun _ h ↦ h.symm)

omit [IsProbabilityMeasure P] in
private lemma sum_nonSupergraph_inv_posteriorOdds_le (hp : 0 < p) {n : ℕ} (hn : 0 < n)
    (M : LinearEqualVarSEM Ω P p) (π : AcyclicDigraph (Fin p) → ℝ)
    (hπ_pos : ∀ γ : AcyclicDigraph (Fin p), 0 < π γ)
    {C : ℝ} (hC : 0 < C) (hπ_ratio : ∀ γ γ' : AcyclicDigraph (Fin p), π γ / π γ' ≤ C)
    {ω : Fin n → Ω} (hgood : ω ∈ goodSampleEvent M n) :
    (∑ γ ∈ nonSupergraphFinset M.dag,
        (posteriorOdds (sampleMatrix M n ω) π (n : ℝ) M.acyclicDag γ)⁻¹) ≤
      Real.exp (-((n * p : ℝ) / 2) * (M.minExcessLogRisk + nonSupergraphErrShift M C n ω)) *
        (1 + (n : ℝ)) ^ ((M.dag.arcCount : ℝ) / 2) := by
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hpR : (0 : ℝ) < p := Nat.cast_pos.mpr hp
  let nonSupSet := nonSupergraphFinset M.dag
  let S_err : ℝ := ∑ γ ∈ nonSupSet, |excessLogRatioErr M (γ : Digraph (Fin p)) n ω|
  calc ∑ γ ∈ nonSupSet, (posteriorOdds (sampleMatrix M n ω) π (n : ℝ) M.acyclicDag γ)⁻¹
      ≤ ∑ γ ∈ nonSupSet,
          C * Real.exp (-((n * p : ℝ) / 2) *
              (M.minExcessLogRisk - |excessLogRatioErr M (γ : Digraph (Fin p)) n ω|)) *
            (1 + (n : ℝ)) ^ ((M.dag.arcCount : ℝ) / 2) := by
        refine Finset.sum_le_sum fun γ hγ ↦ ?_
        exact inv_posteriorOdds_nonSupergraph_le hp hn M π hπ_pos hC hπ_ratio hgood hγ
    _ ≤ ∑ _γ ∈ nonSupSet,
          C * Real.exp (-((n * p : ℝ) / 2) * (M.minExcessLogRisk - S_err)) *
            (1 + (n : ℝ)) ^ ((M.dag.arcCount : ℝ) / 2) := by
        refine Finset.sum_le_sum fun γ hγ ↦ ?_
        have hle_sum : |excessLogRatioErr M (γ : Digraph (Fin p)) n ω| ≤ S_err :=
          Finset.single_le_sum
            (f := fun γ : AcyclicDigraph (Fin p) ↦
              |excessLogRatioErr M (γ : Digraph (Fin p)) n ω|)
            (fun _ _ ↦ abs_nonneg _) hγ
        refine mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hC.le)
          (Real.rpow_nonneg (by positivity) _)
        have hnonpos : -((n * p : ℝ) / 2) ≤ 0 := by nlinarith
        exact mul_le_mul_of_nonpos_left (by linarith) hnonpos
    _ = (C * (nonSupSet.card : ℝ)) *
          Real.exp (-((n * p : ℝ) / 2) * (M.minExcessLogRisk - S_err)) *
          (1 + (n : ℝ)) ^ ((M.dag.arcCount : ℝ) / 2) := by
        simp only [Finset.sum_const, nsmul_eq_mul]
        ring
    _ ≤ Real.exp (-((n * p : ℝ) / 2) *
            (M.minExcessLogRisk + nonSupergraphErrShift M C n ω)) *
          (1 + (n : ℝ)) ^ ((M.dag.arcCount : ℝ) / 2) := by
        refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (by positivity) _)
        have hn0 : n ≠ 0 := hn.ne'
        have harg_pos : 0 < 1 + C * (nonSupSet.card : ℝ) := by positivity
        have hexp_ident :
            -((n * p : ℝ) / 2) * (M.minExcessLogRisk + nonSupergraphErrShift M C n ω) =
              Real.log (1 + C * (nonSupSet.card : ℝ)) +
                (-((n * p : ℝ) / 2) * (M.minExcessLogRisk - S_err)) := by
          simp only [nonSupergraphErrShift, nonSupSet, hn0, ↓reduceIte, S_err]
          field_simp [hnR.ne', hpR.ne']
          ring
        rw [hexp_ident, Real.exp_add, Real.exp_log harg_pos]
        exact mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le

/-- **Theorem 2**: under `g = n` and any DAG prior `π` on
`AcyclicDigraph (Fin p)` with `0 < π γ` and bounded ratios `π γ / π γ' ≤ C`, there exist
an `O_p(1)` sequence `U` (`IsBigOProb (sampleMeasure P) U (fun _ _ ↦ 1)`) and an `o_p(1)` sequence
`W` (`TendstoInProb (sampleMeasure P) W 0`) such that unconditionally for all `n ≥ 1` and all
sample outcomes `ω : Fin n → Ω`,
`1 - π(γ* | D_n) ≤ n ^ (-1/2) * exp(U_n) + exp(-(np/2)(δ* + W_n)) * (1 + n) ^ (|γ*|/2)`
with `δ* = M.minExcessLogRisk > 0` (`arXiv:2509.15197`, Section 3, lines 404–418). -/
theorem posterior_inconsistency_bound (hp : 0 < p) (M : LinearEqualVarSEM Ω P p)
    (hne : M.dag ≠ ⊥) (π : AcyclicDigraph (Fin p) → ℝ)
    (hπ_pos : ∀ γ : AcyclicDigraph (Fin p), 0 < π γ)
    {C : ℝ} (hC : 0 < C) (hπ_ratio : ∀ γ γ' : AcyclicDigraph (Fin p), π γ / π γ' ≤ C) :
    0 < M.minExcessLogRisk ∧
      ∃ (U W : ∀ n, (Fin n → Ω) → ℝ),
        IsBigOProb (sampleMeasure P) U (fun _ _ ↦ 1) ∧
        TendstoInProb (sampleMeasure P) W 0 ∧
        (∀ n ≥ 1, ∀ ω : Fin n → Ω,
          1 - posteriorProb (sampleMatrix M n ω) π (n : ℝ) M.acyclicDag ≤
            (n : ℝ) ^ (-(1 : ℝ) / 2) * Real.exp (U n ω) +
              Real.exp (-((n * p : ℝ) / 2) * (M.minExcessLogRisk + W n ω)) *
                (1 + (n : ℝ)) ^ ((M.dag.arcCount : ℝ) / 2)) := by
  classical
  refine ⟨M.minExcessLogRisk_pos hne, supergraphUpperBound M C, nonSupergraphErrShift M C,
    isBigOProb_supergraphUpperBound hp M hC, tendstoInProb_nonSupergraphErrShift hp M C, ?_⟩
  intro n hn ω
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  by_cases hgω : ω ∈ goodSampleEvent M n
  · have htail := one_sub_posteriorProb_le_sum_inv_posteriorOdds
      (sampleMatrix M n ω) π (n : ℝ) M.acyclicDag
      (marginalLikelihood_pos_of_goodSampleEvent hp (by omega) M hgω) hπ_pos
    rw [sum_erase_eq_sum_strictSupergraph_add_nonSupergraph M.acyclicDag] at htail
    exact htail.trans (add_le_add
      (sum_strictSupergraph_inv_posteriorOdds_le hp (by omega) M π hπ_pos hC hπ_ratio hgω)
      (sum_nonSupergraph_inv_posteriorOdds_le hp (by omega) M π hπ_pos hC hπ_ratio hgω))
  · have hprob_nn : 0 ≤ posteriorProb (sampleMatrix M n ω) π (n : ℝ) M.acyclicDag :=
      posteriorProb_nonneg hnR (sampleMatrix M n ω) π hπ_pos M.acyclicDag
    have hterm1 : (n : ℝ) ^ (-(1 : ℝ) / 2) * Real.exp (supergraphUpperBound M C n ω) = 1 := by
      rw [supergraphUpperBound_of_not_mem M C hgω]
      exact rpow_neg_half_mul_exp_log_div_two (by omega)
    have hterm2 :
        0 ≤ Real.exp (-((n * p : ℝ) / 2) *
            (M.minExcessLogRisk + nonSupergraphErrShift M C n ω)) *
          (1 + (n : ℝ)) ^ ((M.dag.arcCount : ℝ) / 2) :=
      mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg (by positivity) _)
    linarith

/-- **Theorem 2 (`\label{thm:post_const}`, complete-DAG refinement)**: when `γ*` is a complete
DAG (`IsCompleteDAG M.dag`) and `2 ≤ p`, there are no strict supergraphs of `γ*`, so the
`n ^ (-1/2) * exp(O_p(1))` term is dispensable unconditionally for all `n ≥ 1` and all
`ω : Fin n → Ω` (`arXiv:2509.15197`, Section 3, line 418). -/
theorem posterior_inconsistency_bound_of_isCompleteDAG (hp : 2 ≤ p)
    (M : LinearEqualVarSEM Ω P p) (hcomp : IsCompleteDAG M.dag)
    (π : AcyclicDigraph (Fin p) → ℝ)
    (hπ_pos : ∀ γ : AcyclicDigraph (Fin p), 0 < π γ)
    {C : ℝ} (hC : 0 < C) (hπ_ratio : ∀ γ γ' : AcyclicDigraph (Fin p), π γ / π γ' ≤ C) :
    0 < M.minExcessLogRisk ∧
      ∃ W : ∀ n, (Fin n → Ω) → ℝ,
        TendstoInProb (sampleMeasure P) W 0 ∧
        (∀ n ≥ 1, ∀ ω : Fin n → Ω,
          1 - posteriorProb (sampleMatrix M n ω) π (n : ℝ) M.acyclicDag ≤
            Real.exp (-((n * p : ℝ) / 2) * (M.minExcessLogRisk + W n ω)) *
              (1 + (n : ℝ)) ^ ((M.dag.arcCount : ℝ) / 2)) := by
  classical
  have hp0 : 0 < p := by omega
  have hne : M.dag ≠ ⊥ := hcomp.ne_bot_of_one_lt_card (by simp only [Fintype.card_fin]; omega)
  refine ⟨M.minExcessLogRisk_pos hne, ?_⟩
  let W : ∀ n, (Fin n → Ω) → ℝ := fun n ω ↦
    if ω ∈ goodSampleEvent M n then nonSupergraphErrShift M C n ω else -M.minExcessLogRisk
  refine ⟨W, ?_, ?_⟩
  · refine tendstoInProb_congr_of_tendsto_prob_one (measurableSet_goodSampleEvent M)
      (tendsto_prob_goodSampleEvent hp0 M) (tendstoInProb_nonSupergraphErrShift hp0 M C)
      (Eventually.of_forall fun n ω hω ↦ ?_)
    exact ite_eq_left_iff.mpr fun hnot ↦ absurd hω hnot
  · intro n hn ω
    have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    by_cases hgω : ω ∈ goodSampleEvent M n
    · have htail := one_sub_posteriorProb_le_sum_inv_posteriorOdds
        (sampleMatrix M n ω) π (n : ℝ) M.acyclicDag
        (marginalLikelihood_pos_of_goodSampleEvent hp0 (by omega) M hgω) hπ_pos
      rw [sum_erase_eq_sum_strictSupergraph_add_nonSupergraph M.acyclicDag] at htail
      change 1 - posteriorProb (sampleMatrix M n ω) π (n : ℝ) M.acyclicDag ≤
        (∑ γ ∈ strictSupergraphFinset M.dag,
          (posteriorOdds (sampleMatrix M n ω) π (n : ℝ) M.acyclicDag γ)⁻¹) +
        (∑ γ ∈ nonSupergraphFinset M.dag,
          (posteriorOdds (sampleMatrix M n ω) π (n : ℝ) M.acyclicDag γ)⁻¹) at htail
      rw [(strictSupergraphFinset_eq_empty_iff M.isAcyclic_dag).mpr hcomp,
        Finset.sum_empty, zero_add] at htail
      have hW_eq : W n ω = nonSupergraphErrShift M C n ω :=
        ite_eq_left_iff.mpr fun hnot ↦ absurd hgω hnot
      rw [hW_eq]
      exact htail.trans
        (sum_nonSupergraph_inv_posteriorOdds_le hp0 (by omega) M π hπ_pos hC hπ_ratio hgω)
    · have hprob_nn : 0 ≤ posteriorProb (sampleMatrix M n ω) π (n : ℝ) M.acyclicDag :=
        posteriorProb_nonneg hnR (sampleMatrix M n ω) π hπ_pos M.acyclicDag
      have hW_eq : W n ω = -M.minExcessLogRisk :=
        ite_eq_right_iff.mpr fun h ↦ absurd h hgω
      rw [hW_eq, add_neg_cancel, mul_zero, Real.exp_zero, one_mul]
      have hrpow_ge1 : (1 : ℝ) ≤ (1 + (n : ℝ)) ^ ((M.dag.arcCount : ℝ) / 2) :=
        Real.one_le_rpow (by linarith) (by positivity)
      linarith

/-- **Theorem 2 (`\label{thm:post_const}`, empty-DAG boundary case)**: when `M.dag = ⊥`,
`nonSupergraphFinset ⊥ = ∅`, so the exponential non-supergraph tail term is dispensable
unconditionally for all `n ≥ 1` and all `ω : Fin n → Ω`. -/
theorem posterior_inconsistency_bound_of_eq_bot (hp : 0 < p) (M : LinearEqualVarSEM Ω P p)
    (hbot : M.dag = ⊥) (π : AcyclicDigraph (Fin p) → ℝ)
    (hπ_pos : ∀ γ : AcyclicDigraph (Fin p), 0 < π γ)
    {C : ℝ} (hC : 0 < C) (hπ_ratio : ∀ γ γ' : AcyclicDigraph (Fin p), π γ / π γ' ≤ C) :
    ∃ U : ∀ n, (Fin n → Ω) → ℝ,
      IsBigOProb (sampleMeasure P) U (fun _ _ ↦ 1) ∧
      (∀ n ≥ 1, ∀ ω : Fin n → Ω,
        1 - posteriorProb (sampleMatrix M n ω) π (n : ℝ) M.acyclicDag ≤
          (n : ℝ) ^ (-(1 : ℝ) / 2) * Real.exp (U n ω)) := by
  classical
  refine ⟨supergraphUpperBound M C, isBigOProb_supergraphUpperBound hp M hC, ?_⟩
  intro n hn ω
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  by_cases hgω : ω ∈ goodSampleEvent M n
  · have htail := one_sub_posteriorProb_le_sum_inv_posteriorOdds
      (sampleMatrix M n ω) π (n : ℝ) M.acyclicDag
      (marginalLikelihood_pos_of_goodSampleEvent hp (by omega) M hgω) hπ_pos
    rw [sum_erase_eq_sum_strictSupergraph_add_nonSupergraph M.acyclicDag] at htail
    have hns_empty : nonSupergraphFinset M.dag = ∅ := by rw [hbot, nonSupergraphFinset_bot]
    change 1 - posteriorProb (sampleMatrix M n ω) π (n : ℝ) M.acyclicDag ≤
      (∑ γ ∈ strictSupergraphFinset M.dag,
        (posteriorOdds (sampleMatrix M n ω) π (n : ℝ) M.acyclicDag γ)⁻¹) +
      (∑ γ ∈ nonSupergraphFinset M.dag,
        (posteriorOdds (sampleMatrix M n ω) π (n : ℝ) M.acyclicDag γ)⁻¹) at htail
    rw [hns_empty, Finset.sum_empty, add_zero] at htail
    exact htail.trans
      (sum_strictSupergraph_inv_posteriorOdds_le hp (by omega) M π hπ_pos hC hπ_ratio hgω)
  · have hprob_nn : 0 ≤ posteriorProb (sampleMatrix M n ω) π (n : ℝ) M.acyclicDag :=
      posteriorProb_nonneg hnR (sampleMatrix M n ω) π hπ_pos M.acyclicDag
    rw [supergraphUpperBound_of_not_mem M C hgω, rpow_neg_half_mul_exp_log_div_two (by omega)]
    linarith

private lemma tendsto_rpow_neg_half_mul_exp_atTop (a : ℝ) (ha : 0 < a) (d : ℕ) :
    Tendsto (fun n : ℕ ↦ Real.exp (-a * (n : ℝ)) * (1 + (n : ℝ)) ^ ((d : ℝ) / 2))
      atTop (nhds 0) := by
  have h1 : Tendsto (fun x : ℝ ↦ (1 + x) ^ ((d : ℝ) / 2) * Real.exp (-a * x)) atTop (nhds 0) := by
    have h2 : Tendsto (fun x : ℝ ↦ x ^ ((d : ℝ) / 2) * Real.exp (-a * x)) atTop (nhds 0) :=
      tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero ((d : ℝ) / 2) a ha
    have hshift := h2.comp (tendsto_id.atTop_add (tendsto_const_nhds (x := (1 : ℝ))))
    have hmul := hshift.const_mul (Real.exp a)
    rw [mul_zero] at hmul
    refine hmul.congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
    simp only [Function.comp_apply, id_eq]
    rw [add_comm 1 x, ← mul_assoc, mul_comm (Real.exp a), mul_assoc, ← Real.exp_add]
    congr 2
    ring
  convert h1.comp tendsto_natCast_atTop_atTop using 2
  simp [mul_comm]

/-- **Posterior DAG selection consistency (`arXiv:2509.15197`, Section 3)**: under `g = n` and
any positive DAG prior `π` on `AcyclicDigraph (Fin p)` (`0 < p`), the posterior probability of the
true data-generating DAG `M.acyclicDag` converges in `P*`-probability to `1` as `n → ∞`. -/
theorem tendstoInProb_posteriorProb_one (hp : 0 < p) (M : LinearEqualVarSEM Ω P p)
    (π : AcyclicDigraph (Fin p) → ℝ) (hπ_pos : ∀ γ : AcyclicDigraph (Fin p), 0 < π γ) :
    TendstoInProb (sampleMeasure P)
      (fun n ω ↦ posteriorProb (sampleMatrix M n ω) π (n : ℝ) M.acyclicDag) 1 := by
  classical
  have hnonempty : (Finset.univ : Finset (AcyclicDigraph (Fin p))).Nonempty :=
    ⟨M.acyclicDag, Finset.mem_univ _⟩
  let maxπ : ℝ := (Finset.univ : Finset (AcyclicDigraph (Fin p))).sup' hnonempty π
  let minπ : ℝ := (Finset.univ : Finset (AcyclicDigraph (Fin p))).inf' hnonempty π
  have hmaxπ_pos : 0 < maxπ :=
    (hπ_pos M.acyclicDag).trans_le (Finset.le_sup' π (Finset.mem_univ _))
  have hminπ_pos : 0 < minπ := (Finset.lt_inf'_iff hnonempty).mpr fun γ _ ↦ hπ_pos γ
  let C : ℝ := maxπ / minπ
  have hC : 0 < C := div_pos hmaxπ_pos hminπ_pos
  have hπ_ratio : ∀ γ γ' : AcyclicDigraph (Fin p), π γ / π γ' ≤ C := fun γ γ' ↦
    div_le_div₀ hmaxπ_pos.le (Finset.le_sup' π (Finset.mem_univ γ)) hminπ_pos
      (Finset.inf'_le π (Finset.mem_univ γ'))
  by_cases hbot : M.dag = ⊥
  · obtain ⟨U, hU_bnd, hbound⟩ :=
      posterior_inconsistency_bound_of_eq_bot hp M hbot π hπ_pos hC hπ_ratio
    intro ε hε
    rw [Metric.tendsto_atTop]; intro δ hδ
    let δ₀ : ℝ := min (δ / 2) (1 / 2)
    have hδ₀ : 0 < δ₀ := lt_min (half_pos hδ) (by norm_num)
    have hδ₀_lt : δ₀ < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
    obtain ⟨N₁, B, _, hU_ev⟩ :=
      (isBigOProb_def (sampleMeasure P) U (fun _ _ ↦ 1)).mp hU_bnd δ₀ hδ₀ hδ₀_lt
    have hrpow_lim :
        Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (-(1 : ℝ) / 2) * Real.exp B) atTop (nhds 0) := by
      have h0 : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (-(1 : ℝ) / 2)) atTop (nhds 0) :=
        ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp
          tendsto_natCast_atTop_atTop).congr fun n ↦ by simp [neg_div]
      simpa using h0.mul_const (Real.exp B)
    have hrpow_ev := hrpow_lim.eventually (Iio_mem_nhds hε)
    obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp ((eventually_ge_atTop 1).and hrpow_ev)
    refine ⟨max (N₁ + 1) N₂, fun n hn ↦ ?_⟩
    have hn1 : N₁ < n := by omega
    have hn2 : N₂ ≤ n := by omega
    obtain ⟨hn_ge1, hBn⟩ := hN₂ n hn2
    have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    dsimp only; rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]
    have hsub : {ω : Fin n → Ω |
        ε ≤ |posteriorProb (sampleMatrix M n ω) π (n : ℝ) M.acyclicDag - 1|} ⊆
        {ω | B * |(1 : ℝ)| < |U n ω|} := by
      intro ω hω
      simp only [Set.mem_ofPred_eq, abs_one, mul_one] at hω ⊢
      have hprob_le1 : posteriorProb (sampleMatrix M n ω) π (n : ℝ) M.acyclicDag ≤ 1 :=
        posteriorProb_le_one hnR (sampleMatrix M n ω) π hπ_pos M.acyclicDag
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hprob_le1)] at hω
      have hb := hbound n hn_ge1 ω
      by_contra hnotB; push Not at hnotB
      have hexp_le : Real.exp (U n ω) ≤ Real.exp B :=
        Real.exp_le_exp.mpr ((le_abs_self _).trans hnotB)
      have hprod_lt : (n : ℝ) ^ (-(1 : ℝ) / 2) * Real.exp (U n ω) < ε :=
        (mul_le_mul_of_nonneg_left hexp_le (Real.rpow_nonneg hnR.le _)).trans_lt hBn
      linarith
    calc (sampleMeasure P n).real
          {ω | ε ≤ |posteriorProb (sampleMatrix M n ω) π (n : ℝ) M.acyclicDag - 1|}
        ≤ (sampleMeasure P n).real {ω | B * |(1 : ℝ)| < |U n ω|} :=
          measureReal_mono hsub
      _ < δ₀ := hU_ev n hn1
      _ ≤ δ / 2 := min_le_left _ _
      _ < δ := half_lt_self hδ
  · obtain ⟨hδstar, U, W, hU_bnd, hW_lim, hbound⟩ :=
      posterior_inconsistency_bound hp M hbot π hπ_pos hC hπ_ratio
    intro ε hε
    rw [Metric.tendsto_atTop]; intro δ hδ
    let δ₀ : ℝ := min (δ / 2) (1 / 2)
    have hδ₀ : 0 < δ₀ := lt_min (half_pos hδ) (by norm_num)
    have hδ₀_lt : δ₀ < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
    obtain ⟨N₁, B, _, hU_ev⟩ :=
      (isBigOProb_def (sampleMeasure P) U (fun _ _ ↦ 1)).mp hU_bnd δ₀ hδ₀ hδ₀_lt
    have hW_ev := (hW_lim (M.minExcessLogRisk / 2) (half_pos hδstar)).eventually
      (Iio_mem_nhds (half_pos hδ))
    have ht1_lim : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (-(1 : ℝ) / 2) * Real.exp B) atTop (nhds 0) := by
      have h0 : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (-(1 : ℝ) / 2)) atTop (nhds 0) :=
        ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp
          tendsto_natCast_atTop_atTop).congr fun n ↦ by simp [neg_div]
      simpa using h0.mul_const (Real.exp B)
    have hpR : (0 : ℝ) < p := Nat.cast_pos.mpr hp
    have ht2_lim :
        Tendsto (fun n : ℕ ↦
            Real.exp (-((p : ℝ) * (M.minExcessLogRisk / 2) / 2) * (n : ℝ)) *
              (1 + (n : ℝ)) ^ ((M.dag.arcCount : ℝ) / 2))
          atTop (nhds 0) :=
      tendsto_rpow_neg_half_mul_exp_atTop ((p : ℝ) * (M.minExcessLogRisk / 2) / 2)
        (by positivity) M.dag.arcCount
    have ht1_ev := ht1_lim.eventually (Iio_mem_nhds (half_pos hε))
    have ht2_ev := ht2_lim.eventually (Iio_mem_nhds (half_pos hε))
    obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp
      ((eventually_ge_atTop 1).and (hW_ev.and (ht1_ev.and ht2_ev)))
    refine ⟨max (N₁ + 1) N₂, fun n hn ↦ ?_⟩
    have hn1 : N₁ < n := by omega
    have hn2 : N₂ ≤ n := by omega
    obtain ⟨hn_ge1, hWn, ht1_n, ht2_n⟩ := hN₂ n hn2
    have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    dsimp only; rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]
    have hsub : {ω : Fin n → Ω |
        ε ≤ |posteriorProb (sampleMatrix M n ω) π (n : ℝ) M.acyclicDag - 1|} ⊆
        {ω | B * |(1 : ℝ)| < |U n ω|} ∪ {ω | M.minExcessLogRisk / 2 ≤ |W n ω - 0|} := by
      intro ω hω
      simp only [Set.mem_ofPred_eq, abs_one, mul_one, Set.mem_union] at hω ⊢
      by_cases hUω : B < |U n ω|
      · exact Or.inl hUω
      · right
        by_contra hWω
        push Not at hUω hWω
        rw [sub_zero] at hWω
        have hprob_le1 : posteriorProb (sampleMatrix M n ω) π (n : ℝ) M.acyclicDag ≤ 1 :=
          posteriorProb_le_one hnR (sampleMatrix M n ω) π hπ_pos M.acyclicDag
        rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hprob_le1)] at hω
        have hb := hbound n hn_ge1 ω
        have hU_le : Real.exp (U n ω) ≤ Real.exp B :=
          Real.exp_le_exp.mpr ((le_abs_self _).trans hUω)
        have ht1_bound : (n : ℝ) ^ (-(1 : ℝ) / 2) * Real.exp (U n ω) < ε / 2 :=
          (mul_le_mul_of_nonneg_left hU_le (Real.rpow_nonneg hnR.le _)).trans_lt ht1_n
        have hW_ge : M.minExcessLogRisk / 2 ≤ M.minExcessLogRisk + W n ω := by
          linarith [neg_abs_le (W n ω)]
        have hexp_arg_le :
            -((n * p : ℝ) / 2) * (M.minExcessLogRisk + W n ω) ≤
              -((p : ℝ) * (M.minExcessLogRisk / 2) / 2) * (n : ℝ) := by
          have hnonpos : -((n * p : ℝ) / 2) ≤ 0 := by nlinarith
          calc -((n * p : ℝ) / 2) * (M.minExcessLogRisk + W n ω)
              ≤ -((n * p : ℝ) / 2) * (M.minExcessLogRisk / 2) :=
                mul_le_mul_of_nonpos_left hW_ge hnonpos
            _ = -((p : ℝ) * (M.minExcessLogRisk / 2) / 2) * (n : ℝ) := by ring
        have ht2_bound :
            Real.exp (-((n * p : ℝ) / 2) * (M.minExcessLogRisk + W n ω)) *
                (1 + (n : ℝ)) ^ ((M.dag.arcCount : ℝ) / 2) < ε / 2 :=
          (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hexp_arg_le)
            (Real.rpow_nonneg (by positivity) _)).trans_lt ht2_n
        linarith
    calc (sampleMeasure P n).real
          {ω | ε ≤ |posteriorProb (sampleMatrix M n ω) π (n : ℝ) M.acyclicDag - 1|}
        ≤ (sampleMeasure P n).real
            ({ω | B * |(1 : ℝ)| < |U n ω|} ∪ {ω | M.minExcessLogRisk / 2 ≤ |W n ω - 0|}) :=
          measureReal_mono hsub
      _ ≤ (sampleMeasure P n).real {ω | B * |(1 : ℝ)| < |U n ω|} +
            (sampleMeasure P n).real {ω | M.minExcessLogRisk / 2 ≤ |W n ω - 0|} :=
          measureReal_union_le _ _
      _ < δ₀ + δ / 2 := add_lt_add (hU_ev n hn1) hWn
      _ ≤ δ / 2 + δ / 2 := add_le_add (min_le_left _ _) le_rfl
      _ = δ := add_halves δ

end Theorem2

/-! ### 3. Concrete Non-Gaussian Witnesses (`Fin 3` Rademacher SEMs with Uniform DAG Prior) -/

section WitnessConsistency

/-- Uniform unnormalized prior `π(γ) = 1` over `AcyclicDigraph (Fin p)`. -/
def uniformDAGPrior (p : ℕ) : AcyclicDigraph (Fin p) → ℝ := fun _ ↦ 1

/-- Definitional unfolding of `uniformDAGPrior`. -/
lemma uniformDAGPrior_def (p : ℕ) (γ : AcyclicDigraph (Fin p)) : uniformDAGPrior p γ = 1 := rfl

/-- Evaluation of `uniformDAGPrior`. -/
@[simp, grind =] theorem uniformDAGPrior_apply (p : ℕ) (γ : AcyclicDigraph (Fin p)) :
    uniformDAGPrior p γ = 1 := rfl

/-- Theorem 2 instantiated on the 3-node non-Gaussian Rademacher chain witness
`chainSEMFinThree` with `uniformDAGPrior 3`. -/
theorem chainSEMFinThree_posterior_inconsistency_bound :
    0 < chainSEMFinThree.minExcessLogRisk ∧
      ∃ (U W : ∀ n, (Fin n → Fin 3 → ℝ) → ℝ),
        IsBigOProb (sampleMeasure (Measure.pi fun _ : Fin 3 ↦
          TauCeti.Probability.rademacherMeasure)) U (fun _ _ ↦ 1) ∧
        TendstoInProb (sampleMeasure (Measure.pi fun _ : Fin 3 ↦
          TauCeti.Probability.rademacherMeasure)) W 0 ∧
        (∀ n ≥ 1, ∀ ω : Fin n → Fin 3 → ℝ,
          1 - posteriorProb (sampleMatrix chainSEMFinThree n ω)
                (uniformDAGPrior 3) (n : ℝ) chainSEMFinThree.acyclicDag ≤
            (n : ℝ) ^ (-(1 : ℝ) / 2) * Real.exp (U n ω) +
              Real.exp (-((n * (3 : ℕ) : ℝ) / 2) *
                  (chainSEMFinThree.minExcessLogRisk + W n ω)) *
                (1 + (n : ℝ)) ^ ((chainSEMFinThree.dag.arcCount : ℝ) / 2)) :=
  posterior_inconsistency_bound (by decide) chainSEMFinThree chainSEMFinThree_dag_ne_bot
    (uniformDAGPrior 3) (fun _ ↦ zero_lt_one) zero_lt_one (fun _ _ ↦ by simp)

/-- Posterior DAG selection consistency (`π(γ* | D_n) → 1` in probability) instantiated on the
3-node non-Gaussian Rademacher chain witness `chainSEMFinThree` with `uniformDAGPrior 3`. -/
theorem chainSEMFinThree_tendstoInProb_posteriorProb_one :
    TendstoInProb (sampleMeasure (Measure.pi fun _ : Fin 3 ↦
      TauCeti.Probability.rademacherMeasure))
      (fun n ω ↦ posteriorProb (sampleMatrix chainSEMFinThree n ω)
        (uniformDAGPrior 3) (n : ℝ) chainSEMFinThree.acyclicDag) 1 :=
  tendstoInProb_posteriorProb_one (by decide) chainSEMFinThree (uniformDAGPrior 3)
    (fun _ ↦ zero_lt_one)

/-- Complete-DAG Theorem 2 refinement instantiated on the 3-node non-Gaussian Rademacher
complete-DAG witness `completeSEMFinThree` with `uniformDAGPrior 3`. -/
theorem completeSEMFinThree_posterior_inconsistency_bound :
    0 < completeSEMFinThree.minExcessLogRisk ∧
      ∃ W : ∀ n, (Fin n → Fin 3 → ℝ) → ℝ,
        TendstoInProb (sampleMeasure (Measure.pi fun _ : Fin 3 ↦
          TauCeti.Probability.rademacherMeasure)) W 0 ∧
        (∀ n ≥ 1, ∀ ω : Fin n → Fin 3 → ℝ,
          1 - posteriorProb (sampleMatrix completeSEMFinThree n ω)
                (uniformDAGPrior 3) (n : ℝ) completeSEMFinThree.acyclicDag ≤
            Real.exp (-((n * (3 : ℕ) : ℝ) / 2) *
                (completeSEMFinThree.minExcessLogRisk + W n ω)) *
              (1 + (n : ℝ)) ^ ((completeSEMFinThree.dag.arcCount : ℝ) / 2)) :=
  posterior_inconsistency_bound_of_isCompleteDAG (by decide) completeSEMFinThree
    isCompleteDAG_completeSEMFinThree_dag (uniformDAGPrior 3) (fun _ ↦ zero_lt_one)
    zero_lt_one (fun _ _ ↦ by simp)

end WitnessConsistency

end Papers.arxiv_2509_15197
