module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Urmisha Chatterjee, Karissa Huang,
   Ritabrata Karmakar, B. R. Vinay Kumar, Gábor Lugosi, Nandan Malhotra, Anirban Mandal, Maruf
   Alam Tarafdar, "Detecting weighted hidden cliques", arXiv:2506.21543v2 (draft 2026-05-28),
   https://arxiv.org/abs/2506.21543. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.KullbackLeibler.DivergenceBounds
public import PaperLib.InformationTheory.Renyi.Hellinger
public import PaperLib.Probability.StatisticalMechanics.LocalSpecification
public import Papers.arxiv_2506_21543.Model

import Mathlib.MeasureTheory.Integral.Pi
import TauCeti.MeasureTheory.Measure.PiWithDensity
import TauCeti.Probability.Distributions.Uniform.Basic

/-!
# Likelihood Ratio, Information Divergences, and Detection Risk Limits

This module develops the Radon--Nikodym likelihood-ratio representation for the weighted hidden
clique model, general divergence inequalities, risk-optimality and total-variation/Hellinger
identities for the likelihood-ratio test `optimalTest`, and the statistical detection-limit
theorems characterizing when `testRisk` vanishes as `n → ∞`.

## Main declarations

- **Product densities, absolute continuity, and likelihood ratio**:
  `nullMeasure_eq_withDensity`, `plantedMeasureGiven_eq_withDensity`, `altMeasure_eq_withDensity`,
  `plantedMeasureGiven_absolutelyContinuous_nullMeasure`,
  `altMeasure_absolutelyContinuous_nullMeasure`, `rnDeriv_plantedMeasureGiven_nullMeasure`,
  `likelihoodRatio_ae_eq`, `integral_toReal_likelihoodRatio`,
  `optimalTest_eq_true_ae_iff_one_lt_likelihoodRatio`.
- **Divergence inequalities and density formulas**:
  `probTvDist_symm`, `ehellingerSq_symm`, `klDiv_le_ofReal_log_one_add_chiSqDiv`,
  `toReal_klDiv_le_log_one_add_chiSqDiv`, `ehellingerSq_le_probTvDist_and_probTvDist_le_sqrt`,
  `toReal_ehellingerSq_eq_one_sub_hellingerAffinity`, `probTvDist_eq_measureReal_sub_of_density`,
  `probTvDist_eq_half_integral_abs_sub_of_density`.
- **Optimal risk, total variation, and Bhattacharyya/Hellinger bounds**:
  `testRisk_optimalTest_le`, `testRisk_optimalTest_eq_one_sub_probTvDist`,
  `testRisk_optimalTest_eq_one_sub_half_integral_rnDeriv`,
  `testRisk_optimalTest_eq_one_sub_half_integral_likelihoodRatio`,
  `one_sub_sqrt_one_sub_sq_le_testRisk_optimalTest`, `testRisk_optimalTest_le_hellingerAffinity`,
  `hellingerAffinity_nullMeasure_altMeasure_eq`,
  `testRisk_optimalTest_between_sqrt_likelihoodRatio`.
- **Detection limits under non-absolute continuity and absolute continuity**:
  `testRisk_optimalTest_le_pow_one_sub`,
  `tendsto_testRisk_optimalTest_of_not_absolutelyContinuous`,
  `hellingerAffinity_pow_le_hellingerAffinity_altMeasure`,
  `tendsto_cliqueSize_of_tendsto_testRisk_optimalTest`,
  `exists_mutually_ac_tendsto_testRisk_zero`.

## Source correspondence

From `arxiv_draft_May28_2026.tex` (`arXiv:2506.21543v2`,
draft 2026-05-28):

- Appendix A.1 (`arxiv_draft_May28_2026.tex:611-624`):
  `nullMeasure_eq_withDensity`, `plantedMeasureGiven_eq_withDensity`, `altMeasure_eq_withDensity`,
  `plantedMeasureGiven_absolutelyContinuous_nullMeasure`,
  `altMeasure_absolutelyContinuous_nullMeasure`, `rnDeriv_plantedMeasureGiven_nullMeasure`,
  `likelihoodRatio_ae_eq`, `integral_toReal_likelihoodRatio`,
  `optimalTest_eq_true_ae_iff_one_lt_likelihoodRatio`.
- Appendix A.2 (Definition A.1 and Proposition A.1, `arxiv_draft_May28_2026.tex:630-655`):
  - (a) `probTvDist_symm`, `ehellingerSq_symm`;
  - (b) `klDiv_le_ofReal_log_one_add_chiSqDiv`, `toReal_klDiv_le_log_one_add_chiSqDiv`;
  - (c) `ehellingerSq_le_probTvDist_and_probTvDist_le_sqrt`;
  - (d) `toReal_ehellingerSq_eq_one_sub_hellingerAffinity`;
  - (e) `probTvDist_eq_measureReal_sub_of_density`;
  - (f) `probTvDist_eq_half_integral_abs_sub_of_density`.
- Appendix A.3 (Propositions A.2--A.3, `arxiv_draft_May28_2026.tex:659-697`):
  `testRisk_optimalTest_le`, `testRisk_optimalTest_eq_one_sub_probTvDist`,
  `testRisk_optimalTest_eq_one_sub_half_integral_rnDeriv`,
  `testRisk_optimalTest_eq_one_sub_half_integral_likelihoodRatio`,
  `one_sub_sqrt_one_sub_sq_le_testRisk_optimalTest`, `testRisk_optimalTest_le_hellingerAffinity`,
  `hellingerAffinity_nullMeasure_altMeasure_eq`,
  `testRisk_optimalTest_between_sqrt_likelihoodRatio`.
- Section 3.1 (Theorem 3.1, `arxiv_draft_May28_2026.tex:210-218`):
  `testRisk_optimalTest_le_pow_one_sub`,
  `tendsto_testRisk_optimalTest_of_not_absolutelyContinuous`.
- Section 3.1 (Proposition 3.2, `arxiv_draft_May28_2026.tex:219-222`):
  `hellingerAffinity_pow_le_hellingerAffinity_altMeasure`,
  `tendsto_cliqueSize_of_tendsto_testRisk_optimalTest`.
- Section 3.1 (Proposition 3.3, `arxiv_draft_May28_2026.tex:224-227`):
  `exists_mutually_ac_tendsto_testRisk_zero`.

## Formalization Notes

1. In Appendix A.2 (Definition A.1, `arxiv_draft_May28_2026.tex:635`), the displayed integrand for
   `χ²(Q ‖ P)` omits the reference density weight `p(x)`. As witnessed by
   `erratum_chisq_defn_discrepancy` in `ErrataWitnesses.lean`, the unweighted integral depends on
   the dominating measure `μ` and violates Proposition A.1(b); this module uses the canonical
   density-weighted Pearson `χ²`-divergence `InformationTheory.chiSqDiv Q P` (with explicit
   finiteness guard `chiSqDiv Q P ≠ ∞` for `.toReal`).
2. `tendsto_cliqueSize_of_tendsto_testRisk_optimalTest` (Proposition 3.2) and
   `hellingerAffinity_pow_le_hellingerAffinity_altMeasure` make explicit the model condition
   `k n ≤ n` (or `k ≤ n`) so `cliqueSubsets n k` is nonempty and `altMeasure` is a probability
   measure. See `README.md#formalization-notes`.
-/

public section

open MeasureTheory ProbabilityTheory InformationTheory Filter Set
open scoped ENNReal Topology BigOperators

namespace Papers.arxiv_2506_21543

private lemma lintegral_finset_sum_apply {α ι : Type*} [MeasurableSpace α] (μ : Measure α)
    (s : Finset ι) (f : ι → α → ℝ≥0∞) (hf : ∀ i ∈ s, Measurable (f i)) :
    (∫⁻ x, ∑ i ∈ s, f i x ∂μ) = ∑ i ∈ s, ∫⁻ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    rw [lintegral_add_left (hf i (Finset.mem_insert_self i s)),
      ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)]

private lemma integrable_finset_sum_apply {α ι : Type*} [MeasurableSpace α] (μ : Measure α)
    (s : Finset ι) (f : ι → α → ℝ) (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x ↦ ∑ i ∈ s, f i x) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma integral_finset_sum_apply {α ι : Type*} [MeasurableSpace α] (μ : Measure α)
    (s : Finset ι) (f : ι → α → ℝ) (hf : ∀ i ∈ s, Integrable (f i) μ) :
    (∫ x, ∑ i ∈ s, f i x ∂μ) = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    have hfs : ∀ j ∈ s, Integrable (f j) μ := fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)
    simp_rw [Finset.sum_insert hi]
    rw [integral_add (hf i (Finset.mem_insert_self i s)) (integrable_finset_sum_apply μ s f hfs),
      ih hfs]

/-! ### Appendix A.1: Product Densities and Likelihood Ratio -/

section LikelihoodRatio

/-- Product density representation of `nullMeasure n P` when `P = ν.withDensity p` with respect
to a `σ`-finite dominating measure `ν`. -/
theorem nullMeasure_eq_withDensity (n : ℕ) {ν P : Measure ℝ} [SigmaFinite ν]
    [IsProbabilityMeasure P] {p : ℝ → ℝ≥0∞} (hp : Measurable p) (hP : P = ν.withDensity p) :
    nullMeasure n P = (nullMeasure n ν).withDensity fun x ↦ ∏ e : Edge n, p (x e) := by
  have : SigmaFinite (ν.withDensity p) := hP ▸ inferInstance
  rw [nullMeasure_def, nullMeasure_def, hP]
  exact TauCeti.pi_withDensity (fun _ : Edge n ↦ ν) (fun _ ↦ hp)

/-- Product density representation of `plantedMeasureGiven P Q S` when `P = ν.withDensity p` and
`Q = ν.withDensity q` with respect to a `σ`-finite dominating measure `ν`. -/
theorem plantedMeasureGiven_eq_withDensity (n : ℕ) {ν P Q : Measure ℝ} [SigmaFinite ν]
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] {p q : ℝ → ℝ≥0∞} (hp : Measurable p)
    (hq : Measurable q) (hP : P = ν.withDensity p) (hQ : Q = ν.withDensity q)
    (S : Finset (Fin n)) :
    plantedMeasureGiven P Q S =
      (nullMeasure n ν).withDensity fun x ↦
        (∏ e ∈ cliqueEdges S, q (x e)) * ∏ e ∈ (cliqueEdges S)ᶜ, p (x e) := by
  classical
  let f : Edge n → ℝ → ℝ≥0∞ := fun e r ↦ if e ∈ cliqueEdges S then q r else p r
  have hf_meas : ∀ e : Edge n, Measurable (f e) := fun e ↦ by
    dsimp [f]; split_ifs <;> [exact hq; exact hp]
  have hfactor : ∀ e : Edge n, (if e ∈ cliqueEdges S then Q else P) = ν.withDensity (f e) :=
    fun e ↦ by dsimp [f]; split_ifs <;> [exact hQ; exact hP]
  have hsig : ∀ e : Edge n, SigmaFinite (ν.withDensity (f e)) := fun e ↦ by
    rw [← hfactor e]; split_ifs <;> infer_instance
  rw [plantedMeasureGiven_def, nullMeasure_def,
    show (Measure.pi fun e : Edge n ↦ if e ∈ cliqueEdges S then Q else P) =
      Measure.pi fun e : Edge n ↦ ν.withDensity (f e) from congrArg Measure.pi (funext hfactor),
    @TauCeti.pi_withDensity _ _ _ _ _ _ _ hf_meas hsig]
  congr 1; funext x
  rw [← Finset.prod_mul_prod_compl (cliqueEdges S) (fun e ↦ f e (x e))]
  congr 1
  · exact Finset.prod_congr rfl fun e he ↦ by simp only [f, he, ↓reduceIte]
  · exact Finset.prod_congr rfl fun e he ↦ by simp only [f, Finset.mem_compl.mp he, ↓reduceIte]

/-- Mixture density representation of `altMeasure n k P Q` when `P = ν.withDensity p` and
`Q = ν.withDensity q` with respect to a `σ`-finite dominating measure `ν`. -/
theorem altMeasure_eq_withDensity (n k : ℕ) {ν P Q : Measure ℝ} [SigmaFinite ν]
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] {p q : ℝ → ℝ≥0∞} (hp : Measurable p)
    (hq : Measurable q) (hP : P = ν.withDensity p) (hQ : Q = ν.withDensity q) :
    altMeasure n k P Q =
      (nullMeasure n ν).withDensity fun x ↦
        (n.choose k : ℝ≥0∞)⁻¹ *
          ∑ S ∈ cliqueSubsets n k,
            (∏ e ∈ cliqueEdges S, q (x e)) * ∏ e ∈ (cliqueEdges S)ᶜ, p (x e) := by
  let g : Finset (Fin n) → (Edge n → ℝ) → ℝ≥0∞ := fun S x ↦
    (∏ e ∈ cliqueEdges S, q (x e)) * ∏ e ∈ (cliqueEdges S)ᶜ, p (x e)
  have hg_meas : ∀ S : Finset (Fin n), Measurable (g S) := fun S ↦
    (Finset.measurable_prod _ fun e _ ↦ hq.comp (measurable_pi_apply e)).mul
      (Finset.measurable_prod _ fun e _ ↦ hp.comp (measurable_pi_apply e))
  refine Measure.ext fun A hA ↦ ?_
  rw [altMeasure_apply, withDensity_apply _ hA,
    Finset.sum_congr rfl (fun S _ ↦ by
      rw [plantedMeasureGiven_eq_withDensity n hp hq hP hQ S, withDensity_apply _ hA]),
    ← lintegral_finset_sum_apply _ _ _ fun S _ ↦ hg_meas S,
    ← lintegral_const_mul _ (Finset.measurable_sum _ fun S _ ↦ hg_meas S)]

/-- Absolute continuity `Q ≪ P` transfers from edge marginals to `plantedMeasureGiven P Q S`. -/
theorem plantedMeasureGiven_absolutelyContinuous_nullMeasure {n : ℕ} {P Q : Measure ℝ}
    [SigmaFinite P] [SigmaFinite Q] (S : Finset (Fin n)) (hQP : Q ≪ P) :
    plantedMeasureGiven P Q S ≪ nullMeasure n P := by
  classical
  have : ∀ e : Edge n, SigmaFinite (if e ∈ cliqueEdges S then Q else P) := fun e ↦ by
    split_ifs <;> infer_instance
  rw [plantedMeasureGiven_def, nullMeasure_def]
  exact Measure.AbsolutelyContinuous.pi fun e ↦ by
    split_ifs <;> [exact hQP; exact Measure.AbsolutelyContinuous.rfl]

/-- Absolute continuity `Q ≪ P` transfers from edge marginals to `altMeasure n k P Q`. -/
theorem altMeasure_absolutelyContinuous_nullMeasure (n k : ℕ) {P Q : Measure ℝ}
    [SigmaFinite P] [SigmaFinite Q] (hQP : Q ≪ P) :
    altMeasure n k P Q ≪ nullMeasure n P := by
  refine Measure.AbsolutelyContinuous.mk fun A _ hA ↦ ?_
  rw [altMeasure_apply, Finset.sum_eq_zero (fun S _ ↦
    plantedMeasureGiven_absolutelyContinuous_nullMeasure S hQP hA), mul_zero]

/-- Under `Q ≪ P`, the Radon--Nikodym derivative of `plantedMeasureGiven P Q S` with respect to
`nullMeasure n P` is almost everywhere the product of `Q.rnDeriv P` over `cliqueEdges S`. -/
theorem rnDeriv_plantedMeasureGiven_nullMeasure {n : ℕ} {P Q : Measure ℝ}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (S : Finset (Fin n)) (hQP : Q ≪ P) :
    (plantedMeasureGiven P Q S).rnDeriv (nullMeasure n P) =ᵐ[nullMeasure n P]
      fun x ↦ ∏ e ∈ cliqueEdges S, Q.rnDeriv P (x e) := by
  have hwd := plantedMeasureGiven_eq_withDensity n measurable_const (Measure.measurable_rnDeriv Q P)
    (by simp : P = P.withDensity (fun _ ↦ 1)) (Measure.withDensity_rnDeriv_eq Q P hQP).symm S
  rw [show (fun x : Edge n → ℝ ↦ (∏ e ∈ cliqueEdges S, Q.rnDeriv P (x e)) *
      ∏ _e ∈ (cliqueEdges S)ᶜ, (1 : ℝ≥0∞)) =
      fun x ↦ ∏ e ∈ cliqueEdges S, Q.rnDeriv P (x e) from funext fun _ ↦ by simp] at hwd
  rw [hwd]
  exact Measure.rnDeriv_withDensity (nullMeasure n P)
    (Finset.measurable_prod _ fun e _ ↦
      (Measure.measurable_rnDeriv Q P).comp (measurable_pi_apply e))

/-- Under `Q ≪ P`, the likelihood ratio `likelihoodRatio n k P Q` equals almost everywhere under
`nullMeasure n P` the uniform average of clique-edge Radon--Nikodym products. -/
theorem likelihoodRatio_ae_eq (n k : ℕ) {P Q : Measure ℝ}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (hQP : Q ≪ P) :
    likelihoodRatio n k P Q =ᵐ[nullMeasure n P]
      fun x ↦ (n.choose k : ℝ≥0∞)⁻¹ *
        ∑ S ∈ cliqueSubsets n k, ∏ e ∈ cliqueEdges S, Q.rnDeriv P (x e) := by
  have hwd := altMeasure_eq_withDensity n k measurable_const (Measure.measurable_rnDeriv Q P)
    (by simp : P = P.withDensity (fun _ ↦ 1)) (Measure.withDensity_rnDeriv_eq Q P hQP).symm
  rw [show (fun x : Edge n → ℝ ↦ (n.choose k : ℝ≥0∞)⁻¹ * ∑ S ∈ cliqueSubsets n k,
      (∏ e ∈ cliqueEdges S, Q.rnDeriv P (x e)) * ∏ _e ∈ (cliqueEdges S)ᶜ, (1 : ℝ≥0∞)) =
      fun x ↦ (n.choose k : ℝ≥0∞)⁻¹ *
        ∑ S ∈ cliqueSubsets n k, ∏ e ∈ cliqueEdges S, Q.rnDeriv P (x e) from
    funext fun _ ↦ by simp] at hwd
  have hrn : (altMeasure n k P Q).rnDeriv (nullMeasure n P) =ᵐ[nullMeasure n P]
      fun x ↦ (n.choose k : ℝ≥0∞)⁻¹ *
        ∑ S ∈ cliqueSubsets n k, ∏ e ∈ cliqueEdges S, Q.rnDeriv P (x e) := by
    rw [hwd]
    exact Measure.rnDeriv_withDensity (nullMeasure n P)
      (measurable_const.mul (Finset.measurable_sum _ fun S _ ↦ Finset.measurable_prod _ fun e _ ↦
        (Measure.measurable_rnDeriv Q P).comp (measurable_pi_apply e)))
  exact hrn.mono fun x hx ↦ by rwa [likelihoodRatio_def]

/-- Under `Q ≪ P` and `k ≤ n`, the null expectation of the likelihood ratio equals `1`. -/
theorem integral_toReal_likelihoodRatio (n k : ℕ) {P Q : Measure ℝ}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (hQP : Q ≪ P) (hk : k ≤ n) :
    ∫ x, (likelihoodRatio n k P Q x).toReal ∂(nullMeasure n P) = 1 := by
  have : IsProbabilityMeasure (altMeasure n k P Q) := isProbabilityMeasure_altMeasure hk P Q
  simp_rw [likelihoodRatio_def]
  rw [Measure.integral_toReal_rnDeriv (altMeasure_absolutelyContinuous_nullMeasure n k hQP),
    probReal_univ]

private lemma optimalTest_eq_true_ae_iff_one_lt_rnDeriv {n : ℕ} (ℙ₀ ℙ₁ : Measure (Edge n → ℝ))
    [IsProbabilityMeasure ℙ₀] [IsFiniteMeasure ℙ₁] (h10 : ℙ₁ ≪ ℙ₀) :
    ∀ᵐ x ∂ℙ₀, optimalTest ℙ₀ ℙ₁ x = true ↔ 1 < ℙ₁.rnDeriv ℙ₀ x := by
  have : ℙ₁.HaveLebesgueDecomposition ℙ₀ := Measure.haveLebesgueDecomposition_of_sigmaFinite _ _
  have hchain0 : ℙ₀.rnDeriv (ℙ₀ + ℙ₁) * (ℙ₀ + ℙ₁).rnDeriv ℙ₀ =ᵐ[ℙ₀] 1 :=
    (Measure.rnDeriv_mul_rnDeriv (κ := ℙ₀)
      (Measure.AbsolutelyContinuous.rfl.add_right ℙ₁)).trans (Measure.rnDeriv_self ℙ₀)
  have hchain1 : ℙ₁.rnDeriv (ℙ₀ + ℙ₁) * (ℙ₀ + ℙ₁).rnDeriv ℙ₀ =ᵐ[ℙ₀] ℙ₁.rnDeriv ℙ₀ :=
    Measure.rnDeriv_mul_rnDeriv (κ := ℙ₀) (Measure.AbsolutelyContinuous.rfl.add_right' ℙ₀)
  have hsum_wd : ℙ₀ + ℙ₁ = ℙ₀.withDensity (1 + ℙ₁.rnDeriv ℙ₀) := by
    rw [withDensity_add_left measurable_one, withDensity_one,
      Measure.withDensity_rnDeriv_eq ℙ₁ ℙ₀ h10]
  have hadd : (ℙ₀ + ℙ₁).rnDeriv ℙ₀ =ᵐ[ℙ₀] 1 + ℙ₁.rnDeriv ℙ₀ := by
    rw [hsum_wd]
    exact Measure.rnDeriv_withDensity ℙ₀ (measurable_one.add (Measure.measurable_rnDeriv ℙ₁ ℙ₀))
  filter_upwards [hchain0, hchain1, hadd, ℙ₁.rnDeriv_lt_top ℙ₀] with x hx0 hx1 hxadd hxtop
  have hpos : 0 < (ℙ₀ + ℙ₁).rnDeriv ℙ₀ x := by
    rw [hxadd, Pi.add_apply, Pi.one_apply]; exact lt_of_lt_of_le zero_lt_one le_self_add
  have hne_top : (ℙ₀ + ℙ₁).rnDeriv ℙ₀ x ≠ ⊤ := by
    rw [hxadd, Pi.add_apply, Pi.one_apply]
    exact ENNReal.add_ne_top.mpr ⟨ENNReal.one_ne_top, hxtop.ne⟩
  rw [optimalTest_eq_true_iff, ← ENNReal.mul_lt_mul_iff_left hpos.ne' hne_top]
  change ℙ₀.rnDeriv (ℙ₀ + ℙ₁) x * (ℙ₀ + ℙ₁).rnDeriv ℙ₀ x <
    ℙ₁.rnDeriv (ℙ₀ + ℙ₁) x * (ℙ₀ + ℙ₁).rnDeriv ℙ₀ x ↔ _
  rw [show ℙ₀.rnDeriv (ℙ₀ + ℙ₁) x * (ℙ₀ + ℙ₁).rnDeriv ℙ₀ x = 1 from hx0,
    show ℙ₁.rnDeriv (ℙ₀ + ℙ₁) x * (ℙ₀ + ℙ₁).rnDeriv ℙ₀ x = ℙ₁.rnDeriv ℙ₀ x from hx1]

/-- Under `Q ≪ P`, `optimalTest` rejects the null hypothesis almost surely when the likelihood
ratio exceeds `1`. -/
theorem optimalTest_eq_true_ae_iff_one_lt_likelihoodRatio (n k : ℕ) {P Q : Measure ℝ}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (hQP : Q ≪ P) :
    ∀ᵐ x ∂(nullMeasure n P),
      optimalTest (nullMeasure n P) (altMeasure n k P Q) x = true ↔
        1 < likelihoodRatio n k P Q x := by
  simpa [likelihoodRatio_def] using
    optimalTest_eq_true_ae_iff_one_lt_rnDeriv (nullMeasure n P) (altMeasure n k P Q)
      (altMeasure_absolutelyContinuous_nullMeasure n k hQP)

end LikelihoodRatio

/-! ### Appendix A.2: Divergence Inequalities and Density Formulas -/

section DivergenceRelations

/-- Symmetry of normalized total variation distance. -/
theorem probTvDist_symm {α : Type*} [MeasurableSpace α] (P Q : Measure α) :
    probTvDist P Q = probTvDist Q P := probTvDist_comm P Q

/-- Symmetry of normalized squared Hellinger distance. -/
theorem ehellingerSq_symm {α : Type*} [MeasurableSpace α] (P Q : Measure α) :
    ehellingerSq P Q = ehellingerSq Q P := ehellingerSq_comm P Q

/-- Chain of upper bounds `klDiv Q P ≤ ENNReal.ofReal (log (1 + (chiSqDiv Q P).toReal)) ≤
chiSqDiv Q P` for probability measures with finite chi-squared divergence. -/
theorem klDiv_le_ofReal_log_one_add_chiSqDiv {α : Type*} [MeasurableSpace α]
    (P Q : Measure α) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (hχ : chiSqDiv Q P ≠ ∞) :
    klDiv Q P ≤ ENNReal.ofReal (Real.log (1 + (chiSqDiv Q P).toReal)) ∧
      ENNReal.ofReal (Real.log (1 + (chiSqDiv Q P).toReal)) ≤ chiSqDiv Q P := by
  refine ⟨klDiv_le_ofReal_log_one_add_toReal_chiSqDiv hχ, ?_⟩
  have hnonneg : 0 ≤ (chiSqDiv Q P).toReal := ENNReal.toReal_nonneg
  have hlog : Real.log (1 + (chiSqDiv Q P).toReal) ≤ (chiSqDiv Q P).toReal := by
    linarith [Real.log_le_sub_one_of_pos (by linarith : 0 < 1 + (chiSqDiv Q P).toReal)]
  exact (ENNReal.ofReal_le_ofReal hlog).trans_eq (ENNReal.ofReal_toReal hχ)

/-- Real-valued chain of upper bounds `(klDiv Q P).toReal ≤ log (1 + (chiSqDiv Q P).toReal) ≤
(chiSqDiv Q P).toReal` for probability measures with finite chi-squared divergence. -/
theorem toReal_klDiv_le_log_one_add_chiSqDiv {α : Type*} [MeasurableSpace α]
    (P Q : Measure α) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (hχ : chiSqDiv Q P ≠ ∞) :
    (klDiv Q P).toReal ≤ Real.log (1 + (chiSqDiv Q P).toReal) ∧
      Real.log (1 + (chiSqDiv Q P).toReal) ≤ (chiSqDiv Q P).toReal := by
  have hnonneg : 0 ≤ (chiSqDiv Q P).toReal := ENNReal.toReal_nonneg
  have hlog_nonneg : 0 ≤ Real.log (1 + (chiSqDiv Q P).toReal) := Real.log_nonneg (by linarith)
  refine ⟨?_, ?_⟩
  · have hm := ENNReal.toReal_mono ENNReal.ofReal_ne_top
      (klDiv_le_ofReal_log_one_add_toReal_chiSqDiv (μ := Q) (ν := P) hχ)
    rwa [ENNReal.toReal_ofReal hlog_nonneg] at hm
  · linarith [Real.log_le_sub_one_of_pos (by linarith : 0 < 1 + (chiSqDiv Q P).toReal)]

/-- Two-sided comparison between normalized total variation distance and squared Hellinger
distance for probability measures: `H²(P, Q) ≤ d_TV(P, Q) ≤ √(2 H²(P, Q))`. -/
theorem ehellingerSq_le_probTvDist_and_probTvDist_le_sqrt {α : Type*} [MeasurableSpace α]
    (P Q : Measure α) [IsProbabilityMeasure P] [IsProbabilityMeasure Q] :
    (ehellingerSq P Q).toReal ≤ probTvDist P Q ∧
      probTvDist P Q ≤ √(2 * (ehellingerSq P Q).toReal) := by
  have hsq_ne_top : ehellingerSq P Q ≠ ∞ :=
    ((le_self_add.trans_eq ehellingerSq_add_ehellingerAffinity).trans_lt ENNReal.one_lt_top).ne
  refine ⟨?_, ?_⟩
  · have hm := ENNReal.toReal_mono (etvDist_ne_top P Q)
      (two_mul_ehellingerSq_le_etvDist (μ := P) (ν := Q))
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofNat] at hm
    change 2 * (ehellingerSq P Q).toReal ≤ tvDist P Q at hm
    rw [probTvDist_def]; linarith
  · have hm := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofNat_ne_top hsq_ne_top)
      (etvDist_sq_le_eight_mul_ehellingerSq (μ := P) (ν := Q))
    rw [ENNReal.toReal_pow, ENNReal.toReal_mul, ENNReal.toReal_ofNat] at hm
    change tvDist P Q ^ 2 ≤ 8 * (ehellingerSq P Q).toReal at hm
    have hsq : probTvDist P Q ^ 2 ≤ 2 * (ehellingerSq P Q).toReal := by
      rw [probTvDist_def]; linarith
    exact (Real.sqrt_sq (probTvDist_nonneg P Q)).symm.trans_le (Real.sqrt_le_sqrt hsq)

/-- Identity `H²(P, Q) = 1 - BC(P, Q)` relating normalized squared Hellinger distance and
Hellinger affinity for probability measures. -/
theorem toReal_ehellingerSq_eq_one_sub_hellingerAffinity {α : Type*} [MeasurableSpace α]
    (P Q : Measure α) [IsProbabilityMeasure P] [IsProbabilityMeasure Q] :
    (ehellingerSq P Q).toReal = 1 - hellingerAffinity P Q := by
  have hsum : ehellingerSq P Q + ehellingerAffinity P Q = 1 := ehellingerSq_add_ehellingerAffinity
  have hreal := congrArg ENNReal.toReal hsum
  rw [ENNReal.toReal_add ((le_self_add.trans_eq hsum).trans_lt ENNReal.one_lt_top).ne
    ((le_add_self.trans_eq hsum).trans_lt ENNReal.one_lt_top).ne, ENNReal.toReal_one,
    ehellingerAffinity_eq_ofReal_hellingerAffinity,
    ENNReal.toReal_ofReal (hellingerAffinity_nonneg P Q)] at hreal
  linarith

private lemma integrable_of_withDensity_ofReal {α : Type*} [MeasurableSpace α]
    {μ P : Measure α} [IsFiniteMeasure P] {p : α → ℝ} (hp : Measurable p)
    (hp0 : ∀ x, 0 ≤ p x) (hP : P = μ.withDensity fun x ↦ ENNReal.ofReal (p x)) :
    Integrable p μ := by
  refine (lintegral_ofReal_ne_top_iff_integrable hp.aestronglyMeasurable
    (ae_of_all _ hp0)).mp ?_
  have h1 : ∫⁻ x, ENNReal.ofReal (p x) ∂μ = P Set.univ := by
    rw [hP, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
  rw [h1]; exact measure_ne_top P Set.univ

private lemma measureReal_eq_setIntegral_of_withDensity {α : Type*} [MeasurableSpace α]
    {μ P : Measure α} [IsFiniteMeasure P] {p : α → ℝ} (hp : Measurable p)
    (hp0 : ∀ x, 0 ≤ p x) (hP : P = μ.withDensity fun x ↦ ENNReal.ofReal (p x))
    {B : Set α} (hB : MeasurableSet B) :
    P.real B = ∫ x in B, p x ∂μ := by
  have hint := integrable_of_withDensity_ofReal hp hp0 hP
  have hlint : P B = ENNReal.ofReal (∫ x in B, p x ∂μ) := by
    rw [hP, withDensity_apply _ hB,
      ← ofReal_integral_eq_lintegral_ofReal hint.integrableOn (ae_of_all _ hp0)]
  rw [measureReal_def, hlint,
    ENNReal.toReal_ofReal (setIntegral_nonneg hB fun x _ ↦ hp0 x)]

private lemma integral_sub_density_eq_zero {α : Type*} [MeasurableSpace α]
    {μ P Q : Measure α} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {p q : α → ℝ} (hp : Measurable p) (hq : Measurable q) (hp0 : ∀ x, 0 ≤ p x)
    (hq0 : ∀ x, 0 ≤ q x) (hP : P = μ.withDensity fun x ↦ ENNReal.ofReal (p x))
    (hQ : Q = μ.withDensity fun x ↦ ENNReal.ofReal (q x)) :
    ∫ x, (p x - q x) ∂μ = 0 := by
  have hintP := integrable_of_withDensity_ofReal hp hp0 hP
  have hintQ := integrable_of_withDensity_ofReal hq hq0 hQ
  have hP1 : ∫ x, p x ∂μ = 1 := by
    simpa [setIntegral_univ, probReal_univ] using
      (measureReal_eq_setIntegral_of_withDensity hp hp0 hP MeasurableSet.univ).symm
  have hQ1 : ∫ x, q x ∂μ = 1 := by
    simpa [setIntegral_univ, probReal_univ] using
      (measureReal_eq_setIntegral_of_withDensity hq hq0 hQ MeasurableSet.univ).symm
  rw [integral_sub hintP hintQ, hP1, hQ1, sub_self]

/-- Scheffé-type event formula for total variation distance between probability measures with
nonnegative densities `p` and `q`: `d_TV(P, Q) = P{q < p} - Q{q < p}`. -/
theorem probTvDist_eq_measureReal_sub_of_density {α : Type*} [MeasurableSpace α]
    {μ P Q : Measure α} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {p q : α → ℝ} (hp : Measurable p) (hq : Measurable q) (hp0 : ∀ x, 0 ≤ p x)
    (hq0 : ∀ x, 0 ≤ q x) (hP : P = μ.withDensity fun x ↦ ENNReal.ofReal (p x))
    (hQ : Q = μ.withDensity fun x ↦ ENNReal.ofReal (q x)) :
    probTvDist P Q = P.real {x | q x < p x} - Q.real {x | q x < p x} := by
  let A : Set α := {x | q x < p x}
  have hA : MeasurableSet A := measurableSet_lt hq hp
  have hintP := integrable_of_withDensity_ofReal hp hp0 hP
  have hintQ := integrable_of_withDensity_ofReal hq hq0 hQ
  have hint_sub : Integrable (fun x ↦ p x - q x) μ := hintP.sub hintQ
  have hdiff : ∀ {B : Set α}, MeasurableSet B →
      P.real B - Q.real B = ∫ x in B, (p x - q x) ∂μ := fun {B} hB ↦ by
    rw [measureReal_eq_setIntegral_of_withDensity hp hp0 hP hB,
      measureReal_eq_setIntegral_of_withDensity hq hq0 hQ hB,
      ← integral_sub hintP.integrableOn hintQ.integrableOn]
  have hcompl : ∫ x in Aᶜ, (p x - q x) ∂μ = -(P.real A - Q.real A) := by
    have hadd := integral_add_compl hA hint_sub
    rw [integral_sub_density_eq_zero hp hq hp0 hq0 hP hQ, ← hdiff hA] at hadd
    linarith
  have hA_nonneg : 0 ≤ P.real A - Q.real A := by
    rw [hdiff hA]; exact setIntegral_nonneg hA fun x hx ↦ sub_nonneg.mpr (le_of_lt hx)
  have hbound : ∀ B : Set α, MeasurableSet B → |P.real B - Q.real B| ≤ P.real A - Q.real A := by
    intro B hB
    rw [hdiff hB]
    have hsplit : ∫ x in B, (p x - q x) ∂μ =
        (∫ x in B ∩ A, (p x - q x) ∂μ) + ∫ x in B ∩ Aᶜ, (p x - q x) ∂μ := by
      conv_lhs => rw [show B = B ∩ A ∪ B ∩ Aᶜ by
        ext x; simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_compl_iff]; tauto]
      exact setIntegral_union (Set.disjoint_iff.mpr fun x ⟨⟨_, h1⟩, ⟨_, h2⟩⟩ ↦ h2 h1)
        (hB.inter hA.compl) hint_sub.integrableOn hint_sub.integrableOn
    have h1_nonneg : 0 ≤ ∫ x in B ∩ A, (p x - q x) ∂μ :=
      setIntegral_nonneg (hB.inter hA) fun x hx ↦ sub_nonneg.mpr (le_of_lt hx.2)
    have h1_le : ∫ x in B ∩ A, (p x - q x) ∂μ ≤ P.real A - Q.real A := by
      rw [hdiff hA]
      exact setIntegral_mono_set hint_sub.integrableOn
        (ae_restrict_of_forall_mem hA fun x hx ↦ sub_nonneg.mpr (le_of_lt hx))
        (Eventually.of_forall fun _ hx ↦ hx.2)
    have h2_nonpos : ∫ x in B ∩ Aᶜ, (p x - q x) ∂μ ≤ 0 :=
      integral_nonpos_of_ae (ae_restrict_of_forall_mem (hB.inter hA.compl)
        fun x hx ↦ sub_nonpos.mpr (not_lt.mp hx.2))
    have h2_ge : -(P.real A - Q.real A) ≤ ∫ x in B ∩ Aᶜ, (p x - q x) ∂μ := by
      rw [← hcompl]
      have hneg : ∫ x in B ∩ Aᶜ, -(p x - q x) ∂μ ≤ ∫ x in Aᶜ, -(p x - q x) ∂μ :=
        setIntegral_mono_set hint_sub.neg.integrableOn
          (ae_restrict_of_forall_mem hA.compl fun x hx ↦
            neg_nonneg.mpr (sub_nonpos.mpr (not_lt.mp hx)))
          (Eventually.of_forall fun _ hx ↦ hx.2)
      rw [integral_neg, integral_neg] at hneg
      linarith
    rw [hsplit]
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  rw [probTvDist_eq_iSup_abs_measureReal_sub]
  refine le_antisymm ?_ ?_
  · refine ciSup_le fun B ↦ ?_
    by_cases hB : MeasurableSet B
    · simpa [ciSup_pos hB] using hbound B hB
    · simpa [hB] using hA_nonneg
  · have hBDD :
        BddAbove (range fun B : Set α ↦ ⨆ (_ : MeasurableSet B), |P.real B - Q.real B|) := by
      refine ⟨P.real A - Q.real A, ?_⟩
      rintro _ ⟨B, rfl⟩
      by_cases hB : MeasurableSet B
      · simpa [ciSup_pos hB] using hbound B hB
      · simpa [hB] using hA_nonneg
    rw [show P.real A - Q.real A = |P.real A - Q.real A| from (abs_of_nonneg hA_nonneg).symm]
    exact (ciSup_pos hA).symm.le.trans (le_ciSup hBDD A)

/-- `L¹` density formula for normalized total variation distance between probability measures:
`d_TV(P, Q) = (1 / 2) ∫ |p - q| dμ`. -/
theorem probTvDist_eq_half_integral_abs_sub_of_density {α : Type*} [MeasurableSpace α]
    {μ P Q : Measure α} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {p q : α → ℝ} (hp : Measurable p) (hq : Measurable q) (hp0 : ∀ x, 0 ≤ p x)
    (hq0 : ∀ x, 0 ≤ q x) (hP : P = μ.withDensity fun x ↦ ENNReal.ofReal (p x))
    (hQ : Q = μ.withDensity fun x ↦ ENNReal.ofReal (q x)) :
    probTvDist P Q = (1 / 2 : ℝ) * ∫ x, |p x - q x| ∂μ := by
  let A : Set α := {x | q x < p x}
  have hA : MeasurableSet A := measurableSet_lt hq hp
  have hintP := integrable_of_withDensity_ofReal hp hp0 hP
  have hintQ := integrable_of_withDensity_ofReal hq hq0 hQ
  have hint_sub : Integrable (fun x ↦ p x - q x) μ := hintP.sub hintQ
  have hA_diff : P.real A - Q.real A = ∫ x in A, (p x - q x) ∂μ := by
    rw [measureReal_eq_setIntegral_of_withDensity hp hp0 hP hA,
      measureReal_eq_setIntegral_of_withDensity hq hq0 hQ hA,
      ← integral_sub hintP.integrableOn hintQ.integrableOn]
  have hA_eq : ∫ x in A, |p x - q x| ∂μ = P.real A - Q.real A := by
    rw [hA_diff]
    exact setIntegral_congr_fun hA fun _ hx ↦ abs_of_nonneg (sub_nonneg.mpr (le_of_lt hx))
  have hAc_eq : ∫ x in Aᶜ, |p x - q x| ∂μ = P.real A - Q.real A := by
    have hadd := integral_add_compl hA hint_sub
    rw [integral_sub_density_eq_zero hp hq hp0 hq0 hP hQ, ← hA_diff] at hadd
    have hcongr : ∫ x in Aᶜ, |p x - q x| ∂μ = ∫ x in Aᶜ, -(p x - q x) ∂μ :=
      setIntegral_congr_fun hA.compl fun _ hx ↦ abs_of_nonpos (sub_nonpos.mpr (not_lt.mp hx))
    rw [hcongr, integral_neg]; linarith
  have hsplit := integral_add_compl hA hint_sub.abs
  rw [hA_eq, hAc_eq] at hsplit
  rw [probTvDist_eq_measureReal_sub_of_density hp hq hp0 hq0 hP hQ]; linarith

end DivergenceRelations

/-! ### Appendix A.3: Optimality of the Likelihood-Ratio Test and Risk Identities -/

section OptimalRisk

private lemma indicator_rnDeriv_eq_ite {n : ℕ} (ℙ₀ ℙ₁ : Measure (Edge n → ℝ))
    (T : (Edge n → ℝ) → Bool) :
    (fun x ↦ if T x = true then (ℙ₀.rnDeriv (ℙ₀ + ℙ₁) x).toReal
        else (ℙ₁.rnDeriv (ℙ₀ + ℙ₁) x).toReal) =
      fun x ↦ ({x | T x = true} : Set _).indicator (fun y ↦ (ℙ₀.rnDeriv (ℙ₀ + ℙ₁) y).toReal) x +
        ({x | T x = true}ᶜ : Set _).indicator (fun y ↦ (ℙ₁.rnDeriv (ℙ₀ + ℙ₁) y).toReal) x := by
  funext x; by_cases hx : T x = true <;> simp [hx]

private lemma testRisk_eq_integral_ite_rnDeriv {n : ℕ} (ℙ₀ ℙ₁ : Measure (Edge n → ℝ))
    [IsProbabilityMeasure ℙ₀] [IsProbabilityMeasure ℙ₁] {T : (Edge n → ℝ) → Bool}
    (hT : Measurable T) :
    testRisk ℙ₀ ℙ₁ T =
      ∫ x, (if T x then (ℙ₀.rnDeriv (ℙ₀ + ℙ₁) x).toReal
        else (ℙ₁.rnDeriv (ℙ₀ + ℙ₁) x).toReal) ∂(ℙ₀ + ℙ₁) := by
  let μ := ℙ₀ + ℙ₁
  have hB : MeasurableSet {x | T x = true} := hT (measurableSet_singleton true)
  have hBc : {x | T x = false} = ({x | T x = true} : Set _)ᶜ := by
    ext x; cases h : T x <;> simp [h]
  rw [indicator_rnDeriv_eq_ite,
    integral_add (Measure.integrable_toReal_rnDeriv.indicator hB)
      (Measure.integrable_toReal_rnDeriv.indicator hB.compl),
    integral_indicator hB, integral_indicator hB.compl,
    Measure.setIntegral_toReal_rnDeriv (Measure.AbsolutelyContinuous.rfl.add_right ℙ₁) _,
    Measure.setIntegral_toReal_rnDeriv (Measure.AbsolutelyContinuous.rfl.add_right' ℙ₀) _,
    testRisk_def, hBc]

private lemma integrable_ite_rnDeriv {n : ℕ} (ℙ₀ ℙ₁ : Measure (Edge n → ℝ))
    [IsProbabilityMeasure ℙ₀] [IsProbabilityMeasure ℙ₁] {T : (Edge n → ℝ) → Bool}
    (hT : Measurable T) :
    Integrable (fun x ↦ if T x = true then (ℙ₀.rnDeriv (ℙ₀ + ℙ₁) x).toReal
      else (ℙ₁.rnDeriv (ℙ₀ + ℙ₁) x).toReal) (ℙ₀ + ℙ₁) := by
  have hB : MeasurableSet {x | T x = true} := hT (measurableSet_singleton true)
  rw [indicator_rnDeriv_eq_ite]
  exact (Measure.integrable_toReal_rnDeriv.indicator hB).add
    (Measure.integrable_toReal_rnDeriv.indicator hB.compl)

/-- Bayes risk optimality of `optimalTest`: for probability measures `ℙ₀, ℙ₁` on `Edge n → ℝ`,
`optimalTest ℙ₀ ℙ₁` minimizes `testRisk ℙ₀ ℙ₁ T` among all measurable tests `T`. -/
theorem testRisk_optimalTest_le {n : ℕ} (ℙ₀ ℙ₁ : Measure (Edge n → ℝ))
    [IsProbabilityMeasure ℙ₀] [IsProbabilityMeasure ℙ₁]
    {T : (Edge n → ℝ) → Bool} (hT : Measurable T) :
    testRisk ℙ₀ ℙ₁ (optimalTest ℙ₀ ℙ₁) ≤ testRisk ℙ₀ ℙ₁ T := by
  rw [testRisk_eq_integral_ite_rnDeriv ℙ₀ ℙ₁ (measurable_optimalTest ℙ₀ ℙ₁),
    testRisk_eq_integral_ite_rnDeriv ℙ₀ ℙ₁ hT]
  refine integral_mono_ae (integrable_ite_rnDeriv ℙ₀ ℙ₁ (measurable_optimalTest ℙ₀ ℙ₁))
    (integrable_ite_rnDeriv ℙ₀ ℙ₁ hT) ?_
  filter_upwards [ℙ₀.rnDeriv_ne_top (ℙ₀ + ℙ₁), ℙ₁.rnDeriv_ne_top (ℙ₀ + ℙ₁)] with x h0top h1top
  rcases hopt : optimalTest ℙ₀ ℙ₁ x with _ | _
  · have hle : (ℙ₁.rnDeriv (ℙ₀ + ℙ₁) x).toReal ≤ (ℙ₀.rnDeriv (ℙ₀ + ℙ₁) x).toReal :=
      ENNReal.toReal_mono h0top ((optimalTest_eq_false_iff ℙ₀ ℙ₁ x).mp hopt)
    cases T x <;> simp [hle]
  · have hle : (ℙ₀.rnDeriv (ℙ₀ + ℙ₁) x).toReal ≤ (ℙ₁.rnDeriv (ℙ₀ + ℙ₁) x).toReal :=
      ENNReal.toReal_mono h1top ((optimalTest_eq_true_iff ℙ₀ ℙ₁ x).mp hopt).le
    cases T x <;> simp [hle]

/-- Exact total-variation identity for optimal test risk:
`testRisk ℙ₀ ℙ₁ (optimalTest ℙ₀ ℙ₁) = 1 - probTvDist ℙ₀ ℙ₁`. -/
theorem testRisk_optimalTest_eq_one_sub_probTvDist {n : ℕ} (ℙ₀ ℙ₁ : Measure (Edge n → ℝ))
    [IsProbabilityMeasure ℙ₀] [IsProbabilityMeasure ℙ₁] :
    testRisk ℙ₀ ℙ₁ (optimalTest ℙ₀ ℙ₁) = 1 - probTvDist ℙ₀ ℙ₁ := by
  let μ := ℙ₀ + ℙ₁
  have : ℙ₀.HaveLebesgueDecomposition μ := Measure.haveLebesgueDecomposition_of_sigmaFinite _ _
  have : ℙ₁.HaveLebesgueDecomposition μ := Measure.haveLebesgueDecomposition_of_sigmaFinite _ _
  have h0μ : ℙ₀ ≪ μ := Measure.AbsolutelyContinuous.rfl.add_right ℙ₁
  have h1μ : ℙ₁ ≪ μ := Measure.AbsolutelyContinuous.rfl.add_right' ℙ₀
  let p₀ : (Edge n → ℝ) → ℝ := fun x ↦ (ℙ₀.rnDeriv μ x).toReal
  let p₁ : (Edge n → ℝ) → ℝ := fun x ↦ (ℙ₁.rnDeriv μ x).toReal
  have hℙ₀_wd : ℙ₀ = μ.withDensity fun x ↦ ENNReal.ofReal (p₀ x) :=
    (Measure.withDensity_rnDeriv_eq ℙ₀ μ h0μ).symm.trans (withDensity_congr_ae
      ((ℙ₀.rnDeriv_ne_top μ).mono fun _ hx ↦ (ENNReal.ofReal_toReal hx).symm))
  have hℙ₁_wd : ℙ₁ = μ.withDensity fun x ↦ ENNReal.ofReal (p₁ x) :=
    (Measure.withDensity_rnDeriv_eq ℙ₁ μ h1μ).symm.trans (withDensity_congr_ae
      ((ℙ₁.rnDeriv_ne_top μ).mono fun _ hx ↦ (ENNReal.ofReal_toReal hx).symm))
  have htv := probTvDist_eq_half_integral_abs_sub_of_density
    (Measure.measurable_rnDeriv ℙ₀ μ).ennreal_toReal
    (Measure.measurable_rnDeriv ℙ₁ μ).ennreal_toReal
    (fun _ ↦ ENNReal.toReal_nonneg) (fun _ ↦ ENNReal.toReal_nonneg) hℙ₀_wd hℙ₁_wd
  have hint0 : Integrable p₀ μ := Measure.integrable_toReal_rnDeriv
  have hint1 : Integrable p₁ μ := Measure.integrable_toReal_rnDeriv
  have hae_min : (fun x ↦ if optimalTest ℙ₀ ℙ₁ x then p₀ x else p₁ x) =ᵐ[μ]
      fun x ↦ (p₀ x + p₁ x - |p₀ x - p₁ x|) / 2 := by
    filter_upwards [ℙ₀.rnDeriv_ne_top μ, ℙ₁.rnDeriv_ne_top μ] with x h0top h1top
    rcases hopt : optimalTest ℙ₀ ℙ₁ x with _ | _
    · have hle : p₁ x ≤ p₀ x :=
        ENNReal.toReal_mono h0top ((optimalTest_eq_false_iff ℙ₀ ℙ₁ x).mp hopt)
      simp only [Bool.false_eq_true, ↓reduceIte, abs_of_nonneg (sub_nonneg.mpr hle)]; ring
    · have hle : p₀ x ≤ p₁ x :=
        ENNReal.toReal_mono h1top ((optimalTest_eq_true_iff ℙ₀ ℙ₁ x).mp hopt).le
      simp only [↓reduceIte, abs_of_nonpos (sub_nonpos.mpr hle)]; ring
  have hint01 : Integrable (fun x ↦ p₀ x + p₁ x) μ := hint0.add hint1
  have hint_abs : Integrable (fun x ↦ |p₀ x - p₁ x|) μ := (hint0.sub hint1).abs
  have h0int : ∫ x, p₀ x ∂μ = 1 := by rw [Measure.integral_toReal_rnDeriv h0μ, probReal_univ]
  have h1int : ∫ x, p₁ x ∂μ = 1 := by rw [Measure.integral_toReal_rnDeriv h1μ, probReal_univ]
  have hint_sub : ∫ x, (p₀ x + p₁ x - |p₀ x - p₁ x|) ∂μ =
      (∫ x, p₀ x ∂μ) + (∫ x, p₁ x ∂μ) - ∫ x, |p₀ x - p₁ x| ∂μ := by
    rw [integral_sub hint01 hint_abs, integral_add hint0 hint1]
  rw [testRisk_eq_integral_ite_rnDeriv ℙ₀ ℙ₁ (measurable_optimalTest ℙ₀ ℙ₁),
    integral_congr_ae hae_min, integral_div, hint_sub, h0int, h1int]
  change probTvDist ℙ₀ ℙ₁ = (1 / 2 : ℝ) * ∫ x, |p₀ x - p₁ x| ∂μ at htv; linarith

/-- Under `ℙ₁ ≪ ℙ₀`, the optimal risk equals `1 - (1 / 2) ∫ |dℙ₁/dℙ₀ - 1| dℙ₀`. -/
theorem testRisk_optimalTest_eq_one_sub_half_integral_rnDeriv {n : ℕ}
    (ℙ₀ ℙ₁ : Measure (Edge n → ℝ)) [IsProbabilityMeasure ℙ₀] [IsProbabilityMeasure ℙ₁]
    (h10 : ℙ₁ ≪ ℙ₀) :
    testRisk ℙ₀ ℙ₁ (optimalTest ℙ₀ ℙ₁) =
      1 - (1 / 2 : ℝ) * ∫ x, |(ℙ₁.rnDeriv ℙ₀ x).toReal - 1| ∂ℙ₀ := by
  have : ℙ₁.HaveLebesgueDecomposition ℙ₀ := Measure.haveLebesgueDecomposition_of_sigmaFinite _ _
  have hℙ₀_wd : ℙ₀ = ℙ₀.withDensity fun _ ↦ ENNReal.ofReal (1 : ℝ) := by simp
  have hℙ₁_wd : ℙ₁ = ℙ₀.withDensity fun x ↦ ENNReal.ofReal ((ℙ₁.rnDeriv ℙ₀ x).toReal) :=
    (Measure.withDensity_rnDeriv_eq ℙ₁ ℙ₀ h10).symm.trans (withDensity_congr_ae
      ((ℙ₁.rnDeriv_ne_top ℙ₀).mono fun _ hx ↦ (ENNReal.ofReal_toReal hx).symm))
  have htv := probTvDist_eq_half_integral_abs_sub_of_density
    (Measure.measurable_rnDeriv ℙ₁ ℙ₀).ennreal_toReal measurable_const
    (fun _ ↦ ENNReal.toReal_nonneg) (fun _ ↦ zero_le_one) hℙ₁_wd hℙ₀_wd
  rw [testRisk_optimalTest_eq_one_sub_probTvDist, probTvDist_comm, htv]

/-- Specialization of `testRisk_optimalTest_eq_one_sub_half_integral_rnDeriv` to the weighted
hidden clique model `(nullMeasure n P, altMeasure n k P Q)`. -/
theorem testRisk_optimalTest_eq_one_sub_half_integral_likelihoodRatio (n k : ℕ)
    {P Q : Measure ℝ} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (hQP : Q ≪ P) (hk : k ≤ n) :
    testRisk (nullMeasure n P) (altMeasure n k P Q)
        (optimalTest (nullMeasure n P) (altMeasure n k P Q)) =
      1 - (1 / 2 : ℝ) * ∫ x, |(likelihoodRatio n k P Q x).toReal - 1| ∂(nullMeasure n P) := by
  have : IsProbabilityMeasure (altMeasure n k P Q) := isProbabilityMeasure_altMeasure hk P Q
  simpa [likelihoodRatio_def] using
    testRisk_optimalTest_eq_one_sub_half_integral_rnDeriv (nullMeasure n P) (altMeasure n k P Q)
      (altMeasure_absolutelyContinuous_nullMeasure n k hQP)

/-- Lower bound on optimal risk via Hellinger affinity:
`1 - √(1 - hellingerAffinity ℙ₀ ℙ₁ ^ 2) ≤ testRisk ℙ₀ ℙ₁ (optimalTest ℙ₀ ℙ₁)`. -/
theorem one_sub_sqrt_one_sub_sq_le_testRisk_optimalTest {n : ℕ}
    (ℙ₀ ℙ₁ : Measure (Edge n → ℝ)) [IsProbabilityMeasure ℙ₀] [IsProbabilityMeasure ℙ₁] :
    1 - √(1 - hellingerAffinity ℙ₀ ℙ₁ ^ 2) ≤ testRisk ℙ₀ ℙ₁ (optimalTest ℙ₀ ℙ₁) := by
  have hsq : probTvDist ℙ₀ ℙ₁ ^ 2 ≤ 1 - hellingerAffinity ℙ₀ ℙ₁ ^ 2 := by
    have := tvDist_sq_le_four_mul_one_sub_sq_hellingerAffinity ℙ₀ ℙ₁
    rw [probTvDist_def]; linarith
  rw [testRisk_optimalTest_eq_one_sub_probTvDist]
  linarith [(Real.sqrt_sq (probTvDist_nonneg ℙ₀ ℙ₁)).symm.trans_le (Real.sqrt_le_sqrt hsq)]

/-- Upper bound on optimal risk via Hellinger affinity:
`testRisk ℙ₀ ℙ₁ (optimalTest ℙ₀ ℙ₁) ≤ hellingerAffinity ℙ₀ ℙ₁`. -/
theorem testRisk_optimalTest_le_hellingerAffinity {n : ℕ}
    (ℙ₀ ℙ₁ : Measure (Edge n → ℝ)) [IsProbabilityMeasure ℙ₀] [IsProbabilityMeasure ℙ₁] :
    testRisk ℙ₀ ℙ₁ (optimalTest ℙ₀ ℙ₁) ≤ hellingerAffinity ℙ₀ ℙ₁ := by
  rw [testRisk_optimalTest_eq_one_sub_probTvDist]
  linarith [(ehellingerSq_le_probTvDist_and_probTvDist_le_sqrt ℙ₀ ℙ₁).1,
    toReal_ehellingerSq_eq_one_sub_hellingerAffinity ℙ₀ ℙ₁]

/-- Null expectation of `√((likelihoodRatio n k P Q x).toReal)` equals the Hellinger affinity
between `nullMeasure n P` and `altMeasure n k P Q`. -/
theorem hellingerAffinity_nullMeasure_altMeasure_eq (n k : ℕ) {P Q : Measure ℝ}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (hQP : Q ≪ P) (hk : k ≤ n) :
    hellingerAffinity (nullMeasure n P) (altMeasure n k P Q) =
      ∫ x, √((likelihoodRatio n k P Q x).toReal) ∂(nullMeasure n P) := by
  have : IsProbabilityMeasure (altMeasure n k P Q) := isProbabilityMeasure_altMeasure hk P Q
  rw [hellingerAffinity_eq_integral_of_ac Measure.AbsolutelyContinuous.rfl
    (altMeasure_absolutelyContinuous_nullMeasure n k hQP)]
  exact integral_congr_ae ((nullMeasure n P).rnDeriv_self.mono fun x hx ↦ by
    simp [likelihoodRatio_def, hx])

/-- Two-sided Bhattacharyya/Hellinger bounds on the optimal risk in terms of `E₀[√L(X)]`. -/
theorem testRisk_optimalTest_between_sqrt_likelihoodRatio (n k : ℕ) {P Q : Measure ℝ}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (hQP : Q ≪ P) (hk : k ≤ n) :
    1 - √(1 - (∫ x, √((likelihoodRatio n k P Q x).toReal) ∂(nullMeasure n P)) ^ 2) ≤
        testRisk (nullMeasure n P) (altMeasure n k P Q)
          (optimalTest (nullMeasure n P) (altMeasure n k P Q)) ∧
      testRisk (nullMeasure n P) (altMeasure n k P Q)
          (optimalTest (nullMeasure n P) (altMeasure n k P Q)) ≤
        ∫ x, √((likelihoodRatio n k P Q x).toReal) ∂(nullMeasure n P) := by
  have : IsProbabilityMeasure (altMeasure n k P Q) := isProbabilityMeasure_altMeasure hk P Q
  have haff := hellingerAffinity_nullMeasure_altMeasure_eq n k hQP hk
  exact ⟨by simpa only [haff] using
      one_sub_sqrt_one_sub_sq_le_testRisk_optimalTest (nullMeasure n P) (altMeasure n k P Q),
    by simpa only [haff] using
      testRisk_optimalTest_le_hellingerAffinity (nullMeasure n P) (altMeasure n k P Q)⟩

end OptimalRisk

/-! ### Section 3.1: Non-Absolute-Continuity Detection Bound -/

section NotAbsolutelyContinuous

private noncomputable def edgeTest (n : ℕ) (A : Set ℝ) : (Edge n → ℝ) → Bool := by
  classical exact fun x ↦ if ∃ e : Edge n, x e ∈ A then true else false

private lemma measurable_edgeTest (n : ℕ) {A : Set ℝ} (hA : MeasurableSet A) :
    Measurable (edgeTest n A) := by
  classical
  have hfun : edgeTest n A =
      fun x ↦ if x ∈ ⋃ e : Edge n, (fun f ↦ f e) ⁻¹' A then true else false := by
    funext x
    by_cases hx : ∃ e : Edge n, x e ∈ A
    · have hx' : x ∈ ⋃ e : Edge n, (fun f ↦ f e) ⁻¹' A := Set.mem_iUnion.mpr hx
      simp [edgeTest, hx, hx']
    · have hx' : x ∉ ⋃ e : Edge n, (fun f ↦ f e) ⁻¹' A := by simpa using hx
      simp [edgeTest, hx, hx']
  rw [hfun]
  exact Measurable.ite (MeasurableSet.iUnion fun e ↦ (measurable_pi_apply e) hA)
    measurable_const measurable_const

private lemma edgeTest_eq_true_set (n : ℕ) (A : Set ℝ) :
    {x : Edge n → ℝ | edgeTest n A x = true} = ⋃ e : Edge n, {x | x e ∈ A} := by
  classical ext x; simp [edgeTest]

private lemma edgeTest_eq_false_set (n : ℕ) (A : Set ℝ) :
    {x : Edge n → ℝ | edgeTest n A x = false} = Set.univ.pi (fun _ : Edge n ↦ Aᶜ) := by
  classical ext x; simp [edgeTest]

private lemma altMeasure_real_pi_compl_eq {P Q : Measure ℝ} [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] {n k : ℕ} (hk : k ≤ n) (A : Set ℝ) :
    (altMeasure n k P Q).real (Set.univ.pi fun _ : Edge n ↦ Aᶜ) =
      Q.real Aᶜ ^ (k.choose 2) * P.real Aᶜ ^ (n.choose 2 - k.choose 2) := by
  rw [altMeasure_real_apply]
  have hS : ∀ S ∈ cliqueSubsets n k,
      (plantedMeasureGiven P Q S).real (Set.univ.pi (fun _ : Edge n ↦ Aᶜ)) =
        Q.real Aᶜ ^ (k.choose 2) * P.real Aᶜ ^ (n.choose 2 - k.choose 2) := fun S hS ↦ by
    rw [plantedMeasureGiven_real_pi_univ, ← Finset.prod_mul_prod_compl (cliqueEdges S)
      (fun e ↦ if e ∈ cliqueEdges S then Q.real Aᶜ else P.real Aᶜ)]
    have h1 : (∏ e ∈ cliqueEdges S, if e ∈ cliqueEdges S then Q.real Aᶜ else P.real Aᶜ) =
        Q.real Aᶜ ^ (k.choose 2) := by
      have hcongr : (∏ e ∈ cliqueEdges S, if e ∈ cliqueEdges S then Q.real Aᶜ else P.real Aᶜ) =
          ∏ _e ∈ cliqueEdges S, Q.real Aᶜ :=
        Finset.prod_congr rfl fun e he ↦ by simp only [he, ↓reduceIte]
      rw [hcongr, Finset.prod_const, card_cliqueEdges, mem_cliqueSubsets.mp hS]
    have h2 : (∏ e ∈ (cliqueEdges S)ᶜ, if e ∈ cliqueEdges S then Q.real Aᶜ else P.real Aᶜ) =
        P.real Aᶜ ^ (n.choose 2 - k.choose 2) := by
      have hcongr : (∏ e ∈ (cliqueEdges S)ᶜ, if e ∈ cliqueEdges S then Q.real Aᶜ else P.real Aᶜ) =
          ∏ _e ∈ (cliqueEdges S)ᶜ, P.real Aᶜ :=
        Finset.prod_congr rfl fun e he ↦ by simp only [Finset.mem_compl.mp he, ↓reduceIte]
      rw [hcongr, Finset.prod_const, Finset.card_compl, card_edge, card_cliqueEdges,
        mem_cliqueSubsets.mp hS]
    rw [h1, h2]
  rw [Finset.sum_congr rfl hS, Finset.sum_const, card_cliqueSubsets, nsmul_eq_mul,
    ← mul_assoc, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.choose_pos hk).ne'), one_mul]

private lemma testRisk_optimalTest_eq_zero_of_lt {n k : ℕ} {P Q : Measure ℝ}
    [IsProbabilityMeasure P] (hk : ¬ k ≤ n) :
    testRisk (nullMeasure n P) (altMeasure n k P Q)
      (optimalTest (nullMeasure n P) (altMeasure n k P Q)) = 0 := by
  have halt0 : altMeasure n k P Q = 0 := by
    have hcard : (cliqueSubsets n k).card = 0 := by
      rw [card_cliqueSubsets, Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge hk)]
    rw [altMeasure_def, Finset.card_eq_zero.mp hcard]; simp
  have hae_false : ∀ᵐ x ∂(nullMeasure n P),
      optimalTest (nullMeasure n P) (altMeasure n k P Q) x = false := by
    filter_upwards [(nullMeasure n P).rnDeriv_self,
      Measure.rnDeriv_zero (nullMeasure n P)] with x hx1 hx0
    rw [optimalTest_eq_false_iff, halt0, add_zero, hx0, hx1]; exact zero_le_one
  have hzero : (nullMeasure n P)
      {x | optimalTest (nullMeasure n P) (altMeasure n k P Q) x = true} = 0 := by
    refine measure_mono_null (fun x hx ↦ ?_) (ae_iff.mp hae_false)
    intro hf
    change optimalTest (nullMeasure n P) (altMeasure n k P Q) x = true at hx
    rw [hx] at hf; exact absurd hf (by decide)
  rw [testRisk_def, measureReal_def, hzero, ENNReal.toReal_zero]
  simp [halt0, measureReal_def]

/-- Non-asymptotic exponential risk bound when a measurable set `A` has `P A = 0`:
`R(T^*) ≤ (1 - Q(A))^{\binom{k}{2}}`. -/
theorem testRisk_optimalTest_le_pow_one_sub {P Q : Measure ℝ}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (n k : ℕ)
    {A : Set ℝ} (hA : MeasurableSet A) (hP : P A = 0) :
    testRisk (nullMeasure n P) (altMeasure n k P Q)
        (optimalTest (nullMeasure n P) (altMeasure n k P Q)) ≤
      (1 - Q.real A) ^ (k.choose 2) := by
  by_cases hk : k ≤ n
  · have : IsProbabilityMeasure (altMeasure n k P Q) := isProbabilityMeasure_altMeasure hk P Q
    have hopt_le := testRisk_optimalTest_le (nullMeasure n P) (altMeasure n k P Q)
      (measurable_edgeTest n hA)
    have hzero : (nullMeasure n P) (⋃ e : Edge n, {x | x e ∈ A}) = 0 :=
      measure_iUnion_null fun e ↦ by
        rw [show {x : Edge n → ℝ | x e ∈ A} = (fun x ↦ x e) ⁻¹' A from rfl,
          ← Measure.map_apply (measurable_pi_apply e) hA, (hasLaw_eval_nullMeasure n P e).map_eq]
        exact hP
    have htype1 : (nullMeasure n P).real {x | edgeTest n A x = true} = 0 := by
      rw [edgeTest_eq_true_set, measureReal_def, hzero, ENNReal.toReal_zero]
    have htype2 : (altMeasure n k P Q).real {x | edgeTest n A x = false} =
        (1 - Q.real A) ^ (k.choose 2) := by
      have hPAc : P.real Aᶜ = 1 := by
        rw [probReal_compl_eq_one_sub hA, measureReal_def, hP]; simp
      rw [edgeTest_eq_false_set, altMeasure_real_pi_compl_eq hk A,
        probReal_compl_eq_one_sub hA, hPAc, one_pow, mul_one]
    exact hopt_le.trans_eq (by rw [testRisk_def, htype1, htype2, zero_add])
  · rw [testRisk_optimalTest_eq_zero_of_lt hk]
    exact pow_nonneg
      (sub_nonneg.mpr ((measureReal_mono (Set.subset_univ A)).trans_eq probReal_univ)) _

/-- Whenever `Q` is not absolutely continuous with respect to `P` and `k n → ∞`, the optimal
risk converges to `0`. -/
theorem tendsto_testRisk_optimalTest_of_not_absolutelyContinuous {P Q : Measure ℝ}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (hnac : ¬ Q ≪ P)
    {k : ℕ → ℕ} (hk : Tendsto k atTop atTop) :
    Tendsto (fun n ↦ testRisk (nullMeasure n P) (altMeasure n (k n) P Q)
        (optimalTest (nullMeasure n P) (altMeasure n (k n) P Q))) atTop (nhds 0) := by
  have hA_ex : ∃ A : Set ℝ, MeasurableSet A ∧ P A = 0 ∧ Q A ≠ 0 := by
    by_contra hall; push Not at hall
    exact hnac (Measure.AbsolutelyContinuous.mk fun A hA hPA ↦ hall A hA hPA)
  rcases hA_ex with ⟨A, hA, hPA, hQA⟩
  have hQ_pos : 0 < Q.real A := by
    rw [measureReal_def]; exact ENNReal.toReal_pos hQA (measure_ne_top Q A)
  have hQ_le : Q.real A ≤ 1 := (measureReal_mono (Set.subset_univ A)).trans_eq probReal_univ
  have hchoose_tend : Tendsto (fun n ↦ (k n).choose 2) atTop atTop := by
    refine tendsto_atTop_atTop.mpr fun B ↦ ?_
    obtain ⟨N, hN⟩ := tendsto_atTop_atTop.mp hk (max B 3)
    refine ⟨N, fun n hn ↦ ?_⟩
    have hkn : max B 3 ≤ k n := hN n hn
    have hk3 : 3 ≤ k n := (le_max_right B 3).trans hkn
    have hchoose_ge : k n ≤ (k n).choose 2 := by
      rw [Nat.choose_two_right]
      exact (show k n ≤ k n * 2 / 2 by omega).trans
        (Nat.div_le_div_right (Nat.mul_le_mul_left _ (by omega : 2 ≤ k n - 1)))
    exact ((le_max_left B 3).trans hkn).trans hchoose_ge
  have hpow_tend : Tendsto (fun n ↦ (1 - Q.real A) ^ ((k n).choose 2)) atTop (nhds 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by linarith) (by linarith)).comp hchoose_tend
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hpow_tend
    (Eventually.of_forall fun n ↦ testRisk_nonneg _ _ _)
    (Eventually.of_forall fun n ↦ testRisk_optimalTest_le_pow_one_sub n (k n) hA hPA)

end NotAbsolutelyContinuous

/-! ### Section 3.1: Necessity of Growing Clique Size Under Absolute Continuity -/

section CliqueSizeGrowth

/-- Lower bound on the Hellinger affinity between `nullMeasure n P` and `altMeasure n k P Q`
when `Q ≪ P` and `k ≤ n`: `BC(P, Q)^{\binom{k}{2}} ≤ BC(\mathbb{P}_0, \mathbb{P}_1)`. -/
theorem hellingerAffinity_pow_le_hellingerAffinity_altMeasure (n k : ℕ) {P Q : Measure ℝ}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (hQP : Q ≪ P) (hk : k ≤ n) :
    hellingerAffinity P Q ^ (k.choose 2) ≤
      hellingerAffinity (nullMeasure n P) (altMeasure n k P Q) := by
  let ℙ₀ := nullMeasure n P
  let ℙ₁ := altMeasure n k P Q
  have : IsProbabilityMeasure ℙ₁ := isProbabilityMeasure_altMeasure hk P Q
  let r : ℝ → ℝ := fun y ↦ (Q.rnDeriv P y).toReal
  have hr_meas : Measurable r := (Measure.measurable_rnDeriv Q P).ennreal_toReal
  have hr_nn : ∀ y, 0 ≤ r y := fun _ ↦ ENNReal.toReal_nonneg
  let g : ℝ → ℝ := fun y ↦ √(r y)
  have hg_meas : Measurable g := hr_meas.sqrt
  have hg_nn : ∀ y, 0 ≤ g y := fun _ ↦ Real.sqrt_nonneg _
  have hg_int_P : Integrable g P := by
    refine ((integrable_const (1 : ℝ)).add
      (Measure.integrable_toReal_rnDeriv (μ := Q) (ν := P))).mono'
      hg_meas.aestronglyMeasurable ?_
    filter_upwards with y
    rw [Real.norm_of_nonneg (hg_nn y)]
    change √(r y) ≤ 1 + r y
    nlinarith [sq_nonneg (√(r y) - 1), Real.sq_sqrt (hr_nn y)]
  have hg_mean : ∫ y, g y ∂P = hellingerAffinity P Q := by
    rw [hellingerAffinity_comm, hellingerAffinity_eq_integral_of_ac hQP
      Measure.AbsolutelyContinuous.rfl]
    exact integral_congr_ae (P.rnDeriv_self.mono fun y hy ↦ by simp [g, r, hy])
  let F : (Edge n → ℝ) → ℝ := fun x ↦
    ((cliqueSubsets n k).card : ℝ)⁻¹ * ∑ S ∈ cliqueSubsets n k, ∏ e ∈ cliqueEdges S, g (x e)
  have hsplit_prod : ∀ S : Finset (Fin n),
      (fun x : Edge n → ℝ ↦ ∏ e ∈ cliqueEdges S, g (x e)) =
        fun x ↦ ∏ e : Edge n, (if e ∈ cliqueEdges S then g (x e) else 1) := fun S ↦ by
    funext x
    change (∏ e ∈ cliqueEdges S, g (x e)) =
      ∏ e : Edge n, (fun e y ↦ if e ∈ cliqueEdges S then g y else 1) e (x e)
    have h1 : (∏ e ∈ cliqueEdges S, if e ∈ cliqueEdges S then g (x e) else 1) =
        ∏ e ∈ cliqueEdges S, g (x e) :=
      Finset.prod_congr rfl fun e he ↦ by simp only [he, ↓reduceIte]
    have h2 : (∏ e ∈ (cliqueEdges S)ᶜ, if e ∈ cliqueEdges S then g (x e) else 1) = 1 :=
      Finset.prod_eq_one fun e he ↦ by simp only [Finset.mem_compl.mp he, ↓reduceIte]
    rw [← Finset.prod_mul_prod_compl (cliqueEdges S), h1, h2, mul_one]
  have hprod_int : ∀ S : Finset (Fin n),
      Integrable (fun x : Edge n → ℝ ↦ ∏ e ∈ cliqueEdges S, g (x e)) ℙ₀ := fun S ↦ by
    let fS : Edge n → ℝ → ℝ := fun e y ↦ if e ∈ cliqueEdges S then g y else 1
    have hfS_int : ∀ e : Edge n, Integrable (fS e) P := fun e ↦ by
      dsimp [fS]; split_ifs <;> [exact hg_int_P; exact integrable_const 1]
    have hpi : Integrable (fun x : Edge n → ℝ ↦ ∏ e : Edge n, fS e (x e)) ℙ₀ := by
      dsimp only [ℙ₀]; rw [nullMeasure_def]; exact Integrable.fintype_prod hfS_int
    exact hpi.congr (Eventually.of_forall fun x ↦ (congrFun (hsplit_prod S) x).symm)
  have hprod_int_eq : ∀ S ∈ cliqueSubsets n k,
      ∫ x, (∏ e ∈ cliqueEdges S, g (x e)) ∂ℙ₀ = hellingerAffinity P Q ^ (k.choose 2) := by
    intro S hS
    let fS : Edge n → ℝ → ℝ := fun e y ↦ if e ∈ cliqueEdges S then g y else 1
    rw [hsplit_prod S]; dsimp only [ℙ₀]; rw [nullMeasure_def]
    change ∫ x, ∏ e : Edge n, fS e (x e) ∂(Measure.pi fun _ : Edge n ↦ P) = _
    rw [integral_fintype_prod_eq_prod, ← Finset.prod_mul_prod_compl (cliqueEdges S)]
    have h1 : (∏ e ∈ cliqueEdges S, ∫ y, fS e y ∂P) = hellingerAffinity P Q ^ (k.choose 2) := by
      have hcongr : (∏ e ∈ cliqueEdges S, ∫ y, fS e y ∂P) =
          ∏ _e ∈ cliqueEdges S, hellingerAffinity P Q :=
        Finset.prod_congr rfl fun e he ↦ by simp only [fS, he, ↓reduceIte, hg_mean]
      rw [hcongr, Finset.prod_const, card_cliqueEdges, mem_cliqueSubsets.mp hS]
    have h2 : (∏ e ∈ (cliqueEdges S)ᶜ, ∫ y, fS e y ∂P) = 1 :=
      Finset.prod_eq_one fun e he ↦ by simp only [fS, Finset.mem_compl.mp he, ↓reduceIte,
        integral_const, probReal_univ, smul_eq_mul, mul_one]
    rw [h1, h2, mul_one]
  have hF_int : Integrable F ℙ₀ :=
    (integrable_finset_sum_apply _ _ _ fun S _ ↦ hprod_int S).const_mul _
  have hF_mean : ∫ x, F x ∂ℙ₀ = hellingerAffinity P Q ^ (k.choose 2) := by
    dsimp [F]
    rw [integral_const_mul, integral_finset_sum_apply _ _ _ fun S _ ↦ hprod_int S,
      Finset.sum_congr rfl hprod_int_eq, Finset.sum_const, nsmul_eq_mul, ← mul_assoc,
      inv_mul_cancel₀ (by rw [card_cliqueSubsets]
                          exact Nat.cast_ne_zero.mpr (Nat.choose_pos hk).ne'),
      one_mul]
  have hL_int : Integrable (fun x ↦ √((likelihoodRatio n k P Q x).toReal)) ℙ₀ := by
    have hrn_int : Integrable (fun x ↦ (likelihoodRatio n k P Q x).toReal) ℙ₀ := by
      simpa [likelihoodRatio_def] using Measure.integrable_toReal_rnDeriv (μ := ℙ₁) (ν := ℙ₀)
    refine ((integrable_const (1 : ℝ)).add hrn_int).mono'
      ((measurable_likelihoodRatio n k P Q).ennreal_toReal.sqrt.aestronglyMeasurable) ?_
    filter_upwards with x
    rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    change √((likelihoodRatio n k P Q x).toReal) ≤ 1 + (likelihoodRatio n k P Q x).toReal
    nlinarith [sq_nonneg (√((likelihoodRatio n k P Q x).toReal) - 1),
      Real.sq_sqrt (ENNReal.toReal_nonneg (a := likelihoodRatio n k P Q x))]
  have hae_edge_top : ∀ᵐ x ∂ℙ₀, ∀ e : Edge n, Q.rnDeriv P (x e) ≠ ⊤ := by
    rw [ae_all_iff]
    intro e; rw [ae_iff]
    have hnull : P {y | Q.rnDeriv P y = ⊤} = 0 := by
      simpa [ae_iff] using (Q.rnDeriv_lt_top P).mono fun _ h ↦ h.ne
    have heq : {x : Edge n → ℝ | ¬ Q.rnDeriv P (x e) ≠ ⊤} =
        (fun x : Edge n → ℝ ↦ x e) ⁻¹' {y | Q.rnDeriv P y = ⊤} := by ext x; simp
    rw [heq, ← Measure.map_apply (measurable_pi_apply e)
      (measurableSet_eq_fun (Measure.measurable_rnDeriv Q P) measurable_const),
      (hasLaw_eval_nullMeasure n P e).map_eq]
    exact hnull
  have hchoose_pos : (0 : ℝ) < ((cliqueSubsets n k).card : ℝ) := by
    rw [card_cliqueSubsets]; exact Nat.cast_pos.mpr (Nat.choose_pos hk)
  have hae_le : ∀ᵐ x ∂ℙ₀, F x ≤ √((likelihoodRatio n k P Q x).toReal) := by
    filter_upwards [likelihoodRatio_ae_eq n k hQP, hae_edge_top] with x hxL hxtop
    have hprod_ne_top : ∀ S : Finset (Fin n),
        (∏ e ∈ cliqueEdges S, Q.rnDeriv P (x e)) ≠ ⊤ := fun S ↦
      ENNReal.prod_ne_top fun e _ ↦ hxtop e
    have hL_real : (likelihoodRatio n k P Q x).toReal =
        ((cliqueSubsets n k).card : ℝ)⁻¹ *
          ∑ S ∈ cliqueSubsets n k, ∏ e ∈ cliqueEdges S, r (x e) := by
      rw [hxL, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast,
        ← card_cliqueSubsets n k, ENNReal.toReal_sum (fun S _ ↦ hprod_ne_top S)]
      congr 1
      exact Finset.sum_congr rfl fun S _ ↦ by rw [ENNReal.toReal_prod]
    have hsqrt_prod : ∀ S : Finset (Fin n),
        ∏ e ∈ cliqueEdges S, g (x e) = √(∏ e ∈ cliqueEdges S, r (x e)) := fun S ↦
      (Real.sqrt_prod (cliqueEdges S) (fun e _ ↦ hr_nn (x e))).symm
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (cliqueSubsets n k)
      (fun _ ↦ (1 : ℝ)) (fun S ↦ √(∏ e ∈ cliqueEdges S, r (x e)))
    simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at hcs
    have hsq_sum : (∑ S ∈ cliqueSubsets n k, √(∏ e ∈ cliqueEdges S, r (x e)) ^ 2) =
        ∑ S ∈ cliqueSubsets n k, ∏ e ∈ cliqueEdges S, r (x e) :=
      Finset.sum_congr rfl fun S _ ↦ Real.sq_sqrt (Finset.prod_nonneg fun e _ ↦ hr_nn (x e))
    rw [hsq_sum] at hcs
    have hF_sq : F x ^ 2 ≤ (likelihoodRatio n k P Q x).toReal := by
      dsimp [F]; simp_rw [hsqrt_prod]; rw [mul_pow, hL_real]
      have hM : ((cliqueSubsets n k).card : ℝ) ≠ 0 := hchoose_pos.ne'
      calc ((cliqueSubsets n k).card : ℝ)⁻¹ ^ 2 *
            (∑ S ∈ cliqueSubsets n k, √(∏ e ∈ cliqueEdges S, r (x e))) ^ 2
          ≤ ((cliqueSubsets n k).card : ℝ)⁻¹ ^ 2 *
              (((cliqueSubsets n k).card : ℝ) *
                ∑ S ∈ cliqueSubsets n k, ∏ e ∈ cliqueEdges S, r (x e)) :=
            mul_le_mul_of_nonneg_left hcs (sq_nonneg _)
        _ = ((cliqueSubsets n k).card : ℝ)⁻¹ *
              ∑ S ∈ cliqueSubsets n k, ∏ e ∈ cliqueEdges S, r (x e) := by field_simp [hM]
    have hF_nn : 0 ≤ F x := mul_nonneg (inv_nonneg.mpr hchoose_pos.le)
      (Finset.sum_nonneg fun S _ ↦ Finset.prod_nonneg fun e _ ↦ hg_nn (x e))
    calc F x = √(F x ^ 2) := (Real.sqrt_sq hF_nn).symm
      _ ≤ √((likelihoodRatio n k P Q x).toReal) := Real.sqrt_le_sqrt hF_sq
  rw [hellingerAffinity_nullMeasure_altMeasure_eq n k hQP hk, ← hF_mean]
  exact integral_mono_ae hF_int hL_int hae_le

/-- Under `Q ≪ P` and `∀ᶠ n in atTop, k n ≤ n`, if the optimal detection risk converges to `0`,
then necessarily `k n → ∞`. -/
theorem tendsto_cliqueSize_of_tendsto_testRisk_optimalTest {P Q : Measure ℝ}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (hQP : Q ≪ P)
    {k : ℕ → ℕ} (hkn : ∀ᶠ n in atTop, k n ≤ n)
    (htend : Tendsto (fun n ↦ testRisk (nullMeasure n P) (altMeasure n (k n) P Q)
        (optimalTest (nullMeasure n P) (altMeasure n (k n) P Q))) atTop (nhds 0)) :
    Tendsto k atTop atTop := by
  by_cases hPQ : P = Q
  · exfalso
    obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hkn
    have hr1 : ∀ n ≥ N₀, testRisk (nullMeasure n P) (altMeasure n (k n) P Q)
        (optimalTest (nullMeasure n P) (altMeasure n (k n) P Q)) = 1 := fun n hn ↦ by
      have : IsProbabilityMeasure (altMeasure n (k n) P Q) :=
        isProbabilityMeasure_altMeasure (hN₀ n hn) P Q
      have hself : hellingerAffinity P Q = 1 := by rw [← hPQ, hellingerAffinity_self, probReal_univ]
      have hpow := hellingerAffinity_pow_le_hellingerAffinity_altMeasure n (k n) hQP (hN₀ n hn)
      have haff_eq : hellingerAffinity (nullMeasure n P) (altMeasure n (k n) P Q) = 1 :=
        le_antisymm (hellingerAffinity_le_one _ _) (by simpa [hself] using hpow)
      have hlo := one_sub_sqrt_one_sub_sq_le_testRisk_optimalTest
        (nullMeasure n P) (altMeasure n (k n) P Q)
      have hhi := testRisk_optimalTest_le_hellingerAffinity
        (nullMeasure n P) (altMeasure n (k n) P Q)
      rw [haff_eq] at hlo hhi; norm_num at hlo; linarith
    obtain ⟨N₁, hN₁⟩ := (Metric.tendsto_atTop.mp htend) (1 / 2) (by norm_num)
    have hdist := hN₁ (max N₀ N₁) (le_max_right N₀ N₁)
    rw [hr1 (max N₀ N₁) (le_max_left N₀ N₁), Real.dist_eq, sub_zero, abs_one] at hdist
    norm_num at hdist
  · have haff_pos : 0 < hellingerAffinity P Q := by
      refine lt_of_le_of_ne (hellingerAffinity_nonneg P Q) fun heq ↦ ?_
      have heaff0 : ehellingerAffinity P Q = 0 := by
        rw [ehellingerAffinity_eq_ofReal_hellingerAffinity, ← heq, ENNReal.ofReal_zero]
      obtain ⟨S, _, hPS, hQSc⟩ := (hellingerIntegral_eq_zero_iff (by norm_num) (by norm_num)).mp
        ((ehellingerAffinity_def P Q).symm.trans heaff0)
      have hQ1 : Q Set.univ = 0 := by
        rw [← Set.union_compl_self S]; exact measure_union_null (hQP hPS) hQSc
      rw [measure_univ] at hQ1; exact one_ne_zero hQ1
    have haff_lt_one : hellingerAffinity P Q < 1 := by
      refine lt_of_le_of_ne (hellingerAffinity_le_one P Q) fun heq ↦ ?_
      exact hPQ (hellingerSq_eq_zero_iff.mp
        (by rw [hellingerSq_eq_two_mul_one_sub_hellingerAffinity, heq, sub_self, mul_zero]))
    by_contra hnot
    rw [tendsto_atTop_atTop] at hnot; push Not at hnot
    obtain ⟨B, hB⟩ := hnot
    let a := hellingerAffinity P Q ^ (B.choose 2)
    have ha_pos : 0 < a := pow_pos haff_pos _
    let c : ℝ := 1 - √(1 - a ^ 2)
    have hc_pos : 0 < c := by
      have hsqrt_lt : √(1 - a ^ 2) < 1 :=
        (Real.sqrt_lt' zero_lt_one).mpr (by linarith [sq_pos_of_pos ha_pos])
      dsimp [c]; linarith
    obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hkn
    obtain ⟨N₁, hN₁⟩ := (Metric.tendsto_atTop.mp htend) c hc_pos
    obtain ⟨n, hn_ge, hn_lt⟩ := hB (max N₀ N₁)
    have : IsProbabilityMeasure (altMeasure n (k n) P Q) :=
      isProbabilityMeasure_altMeasure (hN₀ n ((le_max_left N₀ N₁).trans hn_ge)) P Q
    have ha_le_pow : a ≤ hellingerAffinity P Q ^ ((k n).choose 2) :=
      pow_le_pow_of_le_one haff_pos.le haff_lt_one.le (Nat.choose_le_choose 2 hn_lt.le)
    have haff_le_alt := ha_le_pow.trans
      (hellingerAffinity_pow_le_hellingerAffinity_altMeasure n (k n) hQP
        (hN₀ n ((le_max_left N₀ N₁).trans hn_ge)))
    have hsq_le : 1 - hellingerAffinity (nullMeasure n P) (altMeasure n (k n) P Q) ^ 2 ≤
        1 - a ^ 2 := by
      linarith [pow_le_pow_left₀ ha_pos.le haff_le_alt 2]
    have hc_le_risk : c ≤ testRisk (nullMeasure n P) (altMeasure n (k n) P Q)
        (optimalTest (nullMeasure n P) (altMeasure n (k n) P Q)) := by
      have hlo := one_sub_sqrt_one_sub_sq_le_testRisk_optimalTest
        (nullMeasure n P) (altMeasure n (k n) P Q)
      have hsqrt_le := Real.sqrt_le_sqrt hsq_le
      dsimp [c]; linarith
    have hdist := hN₁ n ((le_max_right N₀ N₁).trans hn_ge)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (testRisk_nonneg _ _ _)] at hdist; linarith

end CliqueSizeGrowth

/-! ### Section 3.1: Explicit Construction for Arbitrarily Slow Growth of `k_n` -/

section SlowGrowthConstruction

private lemma tendsto_nat_sq_mul_half_pow :
    Tendsto (fun n : ℕ ↦ (n : ℝ) ^ 2 * (2⁻¹ : ℝ) ^ n) atTop (nhds 0) := by
  have hle : ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ 2 * (2⁻¹ : ℝ) ^ n ≤ 24 / (n : ℝ) := by
    filter_upwards [eventually_ge_atTop 6] with n hn
    have h2pow : (n.choose 3 : ℝ) ≤ (2 : ℝ) ^ n := by
      have hsum : (1 + 1 : ℕ) ^ n = ∑ i ∈ Finset.range (n + 1), n.choose i := by rw [add_pow]; simp
      exact_mod_cast (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
        (Finset.mem_range.mpr (by omega) : 3 ∈ Finset.range (n + 1))).trans_eq hsum.symm
    have hchoose3 : (n : ℝ) ^ 3 ≤ 24 * (n.choose 3 : ℝ) := by
      have h1 := (Nat.descFactorial_eq_factorial_mul_choose n 3).symm
      simp only [Nat.factorial_succ, Nat.factorial_zero, mul_one,
        Nat.descFactorial_succ, Nat.descFactorial_zero, Nat.sub_zero] at h1
      have hfact : n.choose 3 * 6 = n * (n - 1) * (n - 2) := by
        calc n.choose 3 * 6 = (2 + 1) * ((1 + 1) * (0 + 1)) * n.choose 3 := by ring
          _ = (n - 2) * ((n - 1) * n) := h1
          _ = n * (n - 1) * (n - 2) := by ring
      have h1' : n ≤ 2 * (n - 1) := by omega
      have h2' : n ≤ 2 * (n - 2) := by omega
      have hbound : n * n * n ≤ 4 * (n * (n - 1) * (n - 2)) := by
        calc n * n * n ≤ n * (2 * (n - 1)) * (2 * (n - 2)) := by gcongr
          _ = 4 * (n * (n - 1) * (n - 2)) := by ring
      exact_mod_cast (by nlinarith [show n ^ 3 = n * n * n by ring] : n ^ 3 ≤ 24 * n.choose 3)
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    rw [inv_pow]
    calc (n : ℝ) ^ 2 * ((2 : ℝ) ^ n)⁻¹
        ≤ (n : ℝ) ^ 2 * ((n : ℝ) ^ 3 / 24)⁻¹ := by gcongr; linarith
      _ = 24 / (n : ℝ) := by field_simp [hn_pos.ne']
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
    (Eventually.of_forall fun _ ↦ by positivity) hle

private noncomputable def dyadicInterval (m : ℕ) : Set ℝ :=
  match m with
  | 0 => Set.Icc (2⁻¹ : ℝ) 1
  | m + 1 => Set.Ico ((2⁻¹ : ℝ) ^ (m + 2)) ((2⁻¹ : ℝ) ^ (m + 1))

private lemma measurableSet_dyadicInterval (m : ℕ) : MeasurableSet (dyadicInterval m) := by
  cases m <;> [exact measurableSet_Icc; exact measurableSet_Ico]

private lemma volume_dyadicInterval (m : ℕ) :
    volume (dyadicInterval m) = ENNReal.ofReal ((2⁻¹ : ℝ) ^ (m + 1)) := by
  cases m with
  | zero => rw [dyadicInterval, Real.volume_Icc]; norm_num
  | succ m => rw [dyadicInterval, Real.volume_Ico]; congr 1; rw [pow_succ']; ring

private lemma dyadicInterval_disjoint_of_lt {i j : ℕ} (hlt : i < j) :
    Disjoint (dyadicInterval i) (dyadicInterval j) := by
  rw [Set.disjoint_iff]
  intro x ⟨hxi, hxj⟩
  cases i with
  | zero =>
    cases j with
    | zero => exact absurd rfl hlt.ne
    | succ m =>
      dsimp only [dyadicInterval] at hxi hxj
      have hpow : (2⁻¹ : ℝ) ^ (m + 1) ≤ 2⁻¹ := by
        simpa using pow_le_pow_of_le_one (a := (2⁻¹ : ℝ)) (by norm_num) (by norm_num)
          (Nat.le_add_left 1 m)
      linarith [hxi.1, hxj.2]
  | succ i' =>
    cases j with
    | zero => exact absurd hlt (Nat.not_lt_zero _)
    | succ j' =>
      dsimp only [dyadicInterval] at hxi hxj
      have hpow : (2⁻¹ : ℝ) ^ (j' + 1) ≤ (2⁻¹ : ℝ) ^ (i' + 2) :=
        pow_le_pow_of_le_one (a := (2⁻¹ : ℝ)) (by norm_num) (by norm_num) (by omega)
      linarith [hxi.1, hxj.2]

private lemma pairwise_disjoint_dyadicInterval :
    Pairwise fun i j ↦ Disjoint (dyadicInterval i) (dyadicInterval j) := fun i j hij ↦ by
  rcases lt_trichotomy i j with hlt | rfl | hgt
  · exact dyadicInterval_disjoint_of_lt hlt
  · exact absurd rfl hij
  · exact (dyadicInterval_disjoint_of_lt hgt).symm

private lemma iUnion_dyadicInterval_eq_Ioc :
    (⋃ m : ℕ, dyadicInterval m) = Set.Ioc (0 : ℝ) 1 := by
  ext x; simp only [Set.mem_iUnion, Set.mem_Ioc]; constructor
  · rintro ⟨m, hm⟩
    cases m with
    | zero => dsimp only [dyadicInterval] at hm; exact ⟨by linarith [hm.1], hm.2⟩
    | succ m =>
      dsimp only [dyadicInterval] at hm
      exact ⟨lt_of_lt_of_le (by positivity) hm.1,
        le_of_lt (lt_of_lt_of_le hm.2 (pow_le_one₀ (by norm_num) (by norm_num)))⟩
  · rintro ⟨hx0, hx1⟩
    by_cases hx_half : (2⁻¹ : ℝ) ≤ x
    · exact ⟨0, hx_half, hx1⟩
    · have htend : Tendsto (fun m : ℕ ↦ (2⁻¹ : ℝ) ^ (m + 2)) atTop (nhds 0) :=
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp
          (tendsto_add_atTop_nat 2)
      have hex : ∃ m : ℕ, (2⁻¹ : ℝ) ^ (m + 2) ≤ x := by
        obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp htend) x hx0
        have hlt := hN N le_rfl
        rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)] at hlt
        exact ⟨N, hlt.le⟩
      classical
      have hm_lt : x < (2⁻¹ : ℝ) ^ (Nat.find hex + 1) := by
        cases hfind : Nat.find hex with
        | zero => simpa using not_le.mp hx_half
        | succ m' => exact not_le.mp (Nat.find_min hex (by omega : m' < Nat.find hex))
      exact ⟨Nat.find hex + 1, Nat.find_spec hex, hm_lt⟩

private lemma iUnion_dyadicInterval_tail_eq_Ioo {n : ℕ} (hn : 1 ≤ n) :
    (⋃ m : {m : ℕ // n ≤ m}, dyadicInterval m.1) = Set.Ioo (0 : ℝ) ((2⁻¹ : ℝ) ^ n) := by
  ext x; simp only [Set.mem_iUnion, Subtype.exists, Set.mem_Ioo]; constructor
  · rintro ⟨m, hnm, hm⟩
    cases m with
    | zero => exact absurd (hn.trans hnm) (by omega)
    | succ m' =>
      dsimp only [dyadicInterval] at hm
      exact ⟨lt_of_lt_of_le (by positivity) hm.1,
        lt_of_lt_of_le hm.2 (pow_le_pow_of_le_one (by norm_num) (by norm_num) hnm)⟩
  · rintro ⟨hx0, hxn⟩
    have hx_mem : x ∈ ⋃ m : ℕ, dyadicInterval m := by
      rw [iUnion_dyadicInterval_eq_Ioc]
      exact ⟨hx0, (lt_of_lt_of_le hxn (pow_le_one₀ (by norm_num) (by norm_num))).le⟩
    rcases Set.mem_iUnion.mp hx_mem with ⟨m, hm⟩
    have hnm : n ≤ m := by
      by_contra hlt
      have hpow : (2⁻¹ : ℝ) ^ n ≤ (2⁻¹ : ℝ) ^ (m + 1) :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
      cases m with
      | zero =>
        dsimp only [dyadicInterval] at hm
        have hpow1 : (2⁻¹ : ℝ) ^ n ≤ 2⁻¹ := by simpa using hpow
        linarith [hm.1]
      | succ m' => dsimp only [dyadicInterval] at hm; linarith [hm.1]
    exact ⟨m, hnm, hm⟩

/-- Existence of mutually absolutely continuous distributions `P` and `Q` on `ℝ` for which
the optimal risk converges to `0` under arbitrarily slow clique-size growth `k n → ∞`. -/
theorem exists_mutually_ac_tendsto_testRisk_zero {k : ℕ → ℕ} (hk : Tendsto k atTop atTop) :
    ∃ P Q : Measure ℝ, IsProbabilityMeasure P ∧ IsProbabilityMeasure Q ∧ P ≪ Q ∧ Q ≪ P ∧
      Tendsto (fun n ↦ testRisk (nullMeasure n P) (altMeasure n (k n) P Q)
        (optimalTest (nullMeasure n P) (altMeasure n (k n) P Q))) atTop (nhds 0) := by
  classical
  let k'' : ℕ → ℕ := fun n ↦ max 2 (sInf {m | ∃ r, n ≤ r ∧ k r = m})
  have hk''_ge2 : ∀ n, 2 ≤ k'' n := fun n ↦ le_max_left _ _
  have hS_ne : ∀ n, {m | ∃ r, n ≤ r ∧ k r = m}.Nonempty := fun n ↦ ⟨k n, n, le_rfl, rfl⟩
  have hk''_mono : Monotone k'' := fun a b hab ↦ max_le_max_left 2
    (Nat.sInf_le (let ⟨r, hr, hkr⟩ := Nat.sInf_mem (hS_ne b); ⟨r, hab.trans hr, hkr⟩))
  have hk''_le : ∀ n, 2 ≤ k n → k'' n ≤ k n := fun n hn ↦
    max_le hn (Nat.sInf_le ⟨n, le_rfl, rfl⟩)
  have hk''_tend : Tendsto k'' atTop atTop := by
    refine tendsto_atTop_atTop.mpr fun B ↦ ?_
    obtain ⟨N, hN⟩ := tendsto_atTop_atTop.mp hk B
    refine ⟨N, fun n hn ↦ ?_⟩
    obtain ⟨r, hr, hkr⟩ := Nat.sInf_mem (hS_ne n)
    exact (hkr ▸ hN r (hn.trans hr) : B ≤ sInf {m | ∃ r, n ≤ r ∧ k r = m}).trans (le_max_right _ _)
  let c : ℕ → ℝ := fun m ↦ match m with
    | 0 => (1 - 1 / (k'' 1 : ℝ)) + 1 / 2
    | m + 1 => (2 : ℝ) ^ (m + 1) * (1 / (k'' (m + 1) : ℝ) - 1 / (k'' (m + 2) : ℝ)) + 1 / 2
  have hc_pos : ∀ m, 1 / 2 ≤ c m := fun m ↦ by
    cases m with
    | zero =>
      have hk1 : (2 : ℝ) ≤ (k'' 1 : ℝ) := by exact_mod_cast hk''_ge2 1
      have h1 : 1 / (k'' 1 : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hk1
      dsimp [c]; linarith
    | succ m =>
      have h1 : (0 : ℝ) < (k'' (m + 1) : ℝ) := Nat.cast_pos.mpr (by have := hk''_ge2 (m + 1); omega)
      have hle' : (k'' (m + 1) : ℝ) ≤ (k'' (m + 2) : ℝ) := by
        exact_mod_cast hk''_mono (Nat.le_succ _)
      have hsub := sub_nonneg.mpr (one_div_le_one_div_of_le h1 hle')
      dsimp [c]; linarith [mul_nonneg (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (m + 1)) hsub]
  let qENN : ℝ → ℝ≥0∞ := fun x ↦
    ∑' m : ℕ, (dyadicInterval m).indicator (fun _ ↦ ENNReal.ofReal (c m)) x
  have hqENN_meas : Measurable qENN :=
    Measurable.tsum fun m ↦ measurable_const.indicator (measurableSet_dyadicInterval m)
  have hqENN_eq_on : ∀ m (x : ℝ), x ∈ dyadicInterval m → qENN x = ENNReal.ofReal (c m) :=
    fun m x hx ↦ by
      dsimp [qENN]; rw [tsum_eq_single m]
      · simp [hx]
      · intro j hj
        have hnot : x ∉ dyadicInterval j := fun hjx ↦
          (Set.disjoint_iff.mp (pairwise_disjoint_dyadicInterval hj)) ⟨hjx, hx⟩
        simp [hnot]
  let P : Measure ℝ := TauCeti.Probability.uniformMeasure 0 1
  have hP_prob : IsProbabilityMeasure P :=
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure_zero_one
  have hP_eq : P = volume.restrict (Set.Ioc (0 : ℝ) 1) := by
    dsimp [P]; rw [TauCeti.Probability.uniformMeasure_eq_smul]; norm_num
  let Q : Measure ℝ := P.withDensity qENN
  have hQP : Q ≪ P := withDensity_absolutelyContinuous _ _
  have hPQ : P ≪ Q := by
    refine Measure.AbsolutelyContinuous.mk fun A hA hQA ↦ ?_
    have hzero : ∫⁻ x in A, qENN x ∂P = 0 := by rwa [← withDensity_apply _ hA]
    rw [setLIntegral_eq_zero_iff hA hqENN_meas] at hzero
    have hae_pos : ∀ᵐ x ∂P, 0 < qENN x := by
      filter_upwards [TauCeti.Probability.ae_mem_Ioc_uniformMeasure (a := 0) (b := 1)] with x hx
      rcases Set.mem_iUnion.mp (iUnion_dyadicInterval_eq_Ioc.symm ▸ hx) with ⟨m, hm⟩
      rw [hqENN_eq_on m x hm]; exact ENNReal.ofReal_pos.mpr (by linarith [hc_pos m])
    have hae_not_mem : ∀ᵐ x ∂P, x ∉ A := by
      filter_upwards [hzero, hae_pos] with x hx0 hxpos hxA; exact hxpos.ne' (hx0 hxA)
    simpa [ae_iff] using hae_not_mem
  let term : ℕ → ℝ := fun m ↦ c m * (2⁻¹ : ℝ) ^ (m + 1)
  have hterm_nn : ∀ m, 0 ≤ term m := fun m ↦ mul_nonneg (by linarith [hc_pos m]) (by positivity)
  have hterm_eq : ∀ m, term m = match m with
      | 0 => (1 / 2 : ℝ) * (1 - 1 / (k'' 1 : ℝ)) + 1 / 4
      | m + 1 => (1 / 2 : ℝ) * (1 / (k'' (m + 1) : ℝ) - 1 / (k'' (m + 2) : ℝ)) +
          (2⁻¹ : ℝ) ^ (m + 3) := fun m ↦ by
    cases m with
    | zero => dsimp [term, c]; ring
    | succ m =>
      have h2m : (2 : ℝ) ^ (m + 1) * (2⁻¹ : ℝ) ^ (m + 2) = 1 / 2 := by
        rw [inv_pow, pow_succ' (2 : ℝ) (m + 1)]
        field_simp [(by positivity : (2 : ℝ) ^ (m + 1) ≠ 0)]
      have h2p : (1 / 2 : ℝ) * (2⁻¹ : ℝ) ^ (m + 2) = (2⁻¹ : ℝ) ^ (m + 3) := by
        rw [pow_succ' (2⁻¹ : ℝ) (m + 2)]; norm_num
      dsimp [term, c]
      rw [show m + 1 + 1 = m + 2 by ring]
      calc ((2 : ℝ) ^ (m + 1) * (1 / (k'' (m + 1) : ℝ) - 1 / (k'' (m + 2) : ℝ)) + 1 / 2) *
            (2⁻¹ : ℝ) ^ (m + 2)
          = (2 : ℝ) ^ (m + 1) * (2⁻¹ : ℝ) ^ (m + 2) *
              (1 / (k'' (m + 1) : ℝ) - 1 / (k'' (m + 2) : ℝ)) +
            (1 / 2 : ℝ) * (2⁻¹ : ℝ) ^ (m + 2) := by ring
        _ = (1 / 2 : ℝ) * (1 / (k'' (m + 1) : ℝ) - 1 / (k'' (m + 2) : ℝ)) +
              (2⁻¹ : ℝ) ^ (m + 3) := by rw [h2m, h2p]
  have hpartial_sum : ∀ N : ℕ, ∑ m ∈ Finset.range (N + 1), term m =
      1 - (1 / 2 : ℝ) * (1 / (k'' (N + 1) : ℝ)) - (2⁻¹ : ℝ) ^ (N + 2) := fun N ↦ by
    induction N with
    | zero => rw [Finset.sum_range_one, hterm_eq 0]; ring
    | succ N ih =>
      rw [Finset.sum_range_succ, ih, hterm_eq (N + 1)]
      have hpow : (2⁻¹ : ℝ) ^ (N + 2) - (2⁻¹ : ℝ) ^ (N + 3) = (2⁻¹ : ℝ) ^ (N + 3) := by
        rw [pow_succ' (2⁻¹ : ℝ) (N + 2)]; ring
      linarith
  have hsum_tend : Tendsto (fun N : ℕ ↦ ∑ m ∈ Finset.range (N + 1), term m) atTop (nhds 1) := by
    have h1 : Tendsto (fun N : ℕ ↦ (k'' (N + 1) : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp (hk''_tend.comp (tendsto_add_atTop_nat 1))
    have hdiv : Tendsto (fun N : ℕ ↦ (1 : ℝ) / (k'' (N + 1) : ℝ)) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop h1
    have hinv_k : Tendsto (fun N : ℕ ↦ (1 / 2 : ℝ) * (1 / (k'' (N + 1) : ℝ))) atTop (nhds 0) := by
      simpa only [one_div, mul_zero] using (tendsto_const_nhds (x := (1 / 2 : ℝ))).mul hdiv
    have hpow_tend : Tendsto (fun N : ℕ ↦ (2⁻¹ : ℝ) ^ (N + 2)) atTop (nhds 0) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp
        (tendsto_add_atTop_nat 2)
    rw [show (fun N : ℕ ↦ ∑ m ∈ Finset.range (N + 1), term m) =
        fun N : ℕ ↦ 1 - (1 / 2 : ℝ) * (1 / (k'' (N + 1) : ℝ)) - (2⁻¹ : ℝ) ^ (N + 2) from
      funext hpartial_sum]
    simpa using (tendsto_const_nhds.sub hinv_k).sub hpow_tend
  have hhasSum : HasSum term 1 :=
    (hasSum_iff_tendsto_nat_of_nonneg hterm_nn 1).mpr ((tendsto_add_atTop_iff_nat 1).mp hsum_tend)
  have hQ_piece : ∀ m : ℕ, ∫⁻ x in dyadicInterval m, qENN x ∂P = ENNReal.ofReal (term m) :=
    fun m ↦ by
      have hsub : dyadicInterval m ⊆ Set.Ioc (0 : ℝ) 1 := by
        rw [← iUnion_dyadicInterval_eq_Ioc]; exact Set.subset_iUnion dyadicInterval m
      have hcongr : ∫⁻ x in dyadicInterval m, qENN x ∂P = ∫⁻ _x in dyadicInterval m,
          ENNReal.ofReal (c m) ∂(volume.restrict (Set.Ioc (0 : ℝ) 1)) := by
        rw [hP_eq]; exact setLIntegral_congr_fun (measurableSet_dyadicInterval m) (hqENN_eq_on m)
      rw [hcongr, Measure.restrict_restrict (measurableSet_dyadicInterval m),
        Set.inter_eq_left.mpr hsub, setLIntegral_const, volume_dyadicInterval m,
        ← ENNReal.ofReal_mul (by linarith [hc_pos m])]
  have hQ_prob : IsProbabilityMeasure Q := by
    refine ⟨?_⟩
    have hcompl : P (Set.Ioc (0 : ℝ) 1)ᶜ = 0 := by
      rw [hP_eq, Measure.restrict_apply' measurableSet_Ioc]; simp
    have hsplit : Q Set.univ = ∫⁻ x in (⋃ m : ℕ, dyadicInterval m), qENN x ∂P := by
      rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ, iUnion_dyadicInterval_eq_Ioc,
        ← lintegral_add_compl qENN measurableSet_Ioc,
        setLIntegral_measure_zero (Set.Ioc (0 : ℝ) 1)ᶜ _ hcompl, add_zero]
    rw [hsplit, lintegral_iUnion measurableSet_dyadicInterval pairwise_disjoint_dyadicInterval]
    simp_rw [hQ_piece]
    rw [← ENNReal.ofReal_tsum_of_nonneg hterm_nn hhasSum.summable, hhasSum.tsum_eq,
      ENNReal.ofReal_one]
  have hQ_tail : ∀ n : ℕ, 1 ≤ n → (2 * (k'' n : ℝ))⁻¹ ≤ Q.real (Set.Iio ((2⁻¹ : ℝ) ^ n)) := by
    intro n hn
    have hle_Q : Q (Set.Ioo (0 : ℝ) ((2⁻¹ : ℝ) ^ n)) ≤ Q (Set.Iio ((2⁻¹ : ℝ) ^ n)) :=
      measure_mono fun _ hx ↦ hx.2
    have hQ_oo : Q (Set.Ioo (0 : ℝ) ((2⁻¹ : ℝ) ^ n)) =
        ∑' m : {m : ℕ // n ≤ m}, ENNReal.ofReal (term m.1) := by
      rw [withDensity_apply _ measurableSet_Ioo, ← iUnion_dyadicInterval_tail_eq_Ioo hn,
        lintegral_iUnion (fun m ↦ measurableSet_dyadicInterval m.1)
          (fun i j hij ↦ pairwise_disjoint_dyadicInterval (Subtype.coe_ne_coe.mpr hij))]
      exact tsum_congr fun m ↦ hQ_piece m.1
    let tailTerm : ℕ → ℝ := fun j ↦ term (n + j)
    have htail_nn : ∀ j, 0 ≤ tailTerm j := fun j ↦ hterm_nn (n + j)
    have htail_partial : ∀ M : ℕ, ∑ j ∈ Finset.range M, tailTerm j =
        (1 / 2 : ℝ) * (1 / (k'' n : ℝ) - 1 / (k'' (n + M) : ℝ)) +
          ((2⁻¹ : ℝ) ^ (n + 1) - (2⁻¹ : ℝ) ^ (n + M + 1)) := fun M ↦ by
      induction M with
      | zero => simp
      | succ M ih =>
        rw [Finset.sum_range_succ, ih]; dsimp [tailTerm]
        obtain ⟨m, hm⟩ : ∃ m, n + M = m + 1 := ⟨n + M - 1, by omega⟩
        have hterm_succ := hterm_eq (m + 1); dsimp only at hterm_succ; rw [hm, hterm_succ]
        have hpow : (2⁻¹ : ℝ) ^ (m + 3) = (2⁻¹ : ℝ) ^ (n + M + 1) - (2⁻¹ : ℝ) ^ (n + M + 2) := by
          rw [show m + 3 = n + M + 2 by omega, pow_succ' (2⁻¹ : ℝ) (n + M + 1)]; ring
        rw [hpow, show m + 1 = n + M by omega, show m + 2 = n + (M + 1) by omega]; ring
    have htail_tend : Tendsto (fun M : ℕ ↦ ∑ j ∈ Finset.range M, tailTerm j) atTop
        (nhds ((1 / 2 : ℝ) * (1 / (k'' n : ℝ)) + (2⁻¹ : ℝ) ^ (n + 1))) := by
      have hadd_n : Tendsto (fun M : ℕ ↦ n + M) atTop atTop :=
        (tendsto_add_atTop_nat n).congr (fun M ↦ Nat.add_comm M n)
      have h1 : Tendsto (fun M : ℕ ↦ (k'' (n + M) : ℝ)) atTop atTop :=
        tendsto_natCast_atTop_atTop.comp (hk''_tend.comp hadd_n)
      have hdiv : Tendsto (fun M : ℕ ↦ (1 : ℝ) / (k'' (n + M) : ℝ)) atTop (nhds 0) :=
        tendsto_const_nhds.div_atTop h1
      have hinv_k : Tendsto (fun M : ℕ ↦ (1 / 2 : ℝ) * (1 / (k'' n : ℝ) - 1 / (k'' (n + M) : ℝ)))
          atTop (nhds ((1 / 2 : ℝ) * (1 / (k'' n : ℝ)))) := by
        simpa only [one_div, sub_zero] using (tendsto_const_nhds (x := (1 / 2 : ℝ))).mul
          ((tendsto_const_nhds (x := (1 : ℝ) / (k'' n : ℝ))).sub hdiv)
      have hpow_tend : Tendsto (fun M : ℕ ↦ (2⁻¹ : ℝ) ^ (n + 1) - (2⁻¹ : ℝ) ^ (n + M + 1))
          atTop (nhds ((2⁻¹ : ℝ) ^ (n + 1))) := by
        have h2 : Tendsto (fun M : ℕ ↦ (2⁻¹ : ℝ) ^ (n + M + 1)) atTop (nhds 0) :=
          (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp
            ((tendsto_add_atTop_nat 1).comp hadd_n)
        simpa using tendsto_const_nhds.sub h2
      rw [show (fun M : ℕ ↦ ∑ j ∈ Finset.range M, tailTerm j) =
          fun M : ℕ ↦ (1 / 2 : ℝ) * (1 / (k'' n : ℝ) - 1 / (k'' (n + M) : ℝ)) +
            ((2⁻¹ : ℝ) ^ (n + 1) - (2⁻¹ : ℝ) ^ (n + M + 1)) from funext htail_partial]
      exact hinv_k.add hpow_tend
    have htail_hasSum := (hasSum_iff_tendsto_nat_of_nonneg htail_nn _).mpr htail_tend
    let eSub : ℕ ≃ {m : ℕ // n ≤ m} :=
      ⟨fun j ↦ ⟨n + j, Nat.le_add_right n j⟩, fun m ↦ m.1 - n,
        fun j ↦ Nat.add_sub_cancel_left n j, fun m ↦ Subtype.ext (Nat.add_sub_of_le m.2)⟩
    have hQ_oo_val : Q (Set.Ioo (0 : ℝ) ((2⁻¹ : ℝ) ^ n)) =
        ENNReal.ofReal ((1 / 2 : ℝ) * (1 / (k'' n : ℝ)) + (2⁻¹ : ℝ) ^ (n + 1)) := by
      rw [hQ_oo, ← eSub.tsum_eq]; simp only [eSub, Equiv.coe_fn_mk]
      rw [← ENNReal.ofReal_tsum_of_nonneg htail_nn htail_hasSum.summable, htail_hasSum.tsum_eq]
    have hreal_le := ENNReal.toReal_mono (measure_ne_top Q _) hle_Q
    rw [hQ_oo_val, ENNReal.toReal_ofReal (by positivity), ← measureReal_def] at hreal_le
    linarith [show (2 * (k'' n : ℝ))⁻¹ = (1 / 2 : ℝ) * (1 / (k'' n : ℝ)) by ring,
      (by positivity : (0 : ℝ) ≤ (2⁻¹ : ℝ) ^ (n + 1))]
  refine ⟨P, Q, hP_prob, hQ_prob, hPQ, hQP, ?_⟩
  let bound : ℕ → ℝ := fun n ↦
    (n.choose 2 : ℝ) * (2⁻¹ : ℝ) ^ n + Real.exp (-(((k'' n : ℝ) - 1) / 4))
  have hbound_tend : Tendsto bound atTop (nhds 0) := by
    have h1 : Tendsto (fun n : ℕ ↦ (n.choose 2 : ℝ) * (2⁻¹ : ℝ) ^ n) atTop (nhds 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
        tendsto_nat_sq_mul_half_pow (Eventually.of_forall fun _ ↦ by positivity) ?_
      filter_upwards with n
      have hchoose : (n.choose 2 : ℝ) ≤ (n : ℝ) ^ 2 := by
        exact_mod_cast (show n.choose 2 ≤ n ^ 2 by
          rw [Nat.choose_two_right]
          exact (Nat.div_le_self _ _).trans
            (by nlinarith [Nat.sub_le n 1, show n ^ 2 = n * n by ring]))
      gcongr
    have h2 : Tendsto (fun n : ℕ ↦ Real.exp (-(((k'' n : ℝ) - 1) / 4))) atTop (nhds 0) :=
      Real.tendsto_exp_atBot.comp (tendsto_neg_atBot_iff.mpr
        (((tendsto_natCast_atTop_atTop.comp hk''_tend).atTop_add tendsto_const_nhds).atTop_div_const
          (by norm_num)))
    simpa [bound] using h1.add h2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hbound_tend
    (Eventually.of_forall fun _ ↦ testRisk_nonneg _ _ _) ?_
  filter_upwards [eventually_ge_atTop 1, eventually_atTop.mpr (tendsto_atTop_atTop.mp hk 2)]
    with n hn1 hk2
  by_cases hkn : k n ≤ n
  · have : IsProbabilityMeasure (altMeasure n (k n) P Q) :=
      isProbabilityMeasure_altMeasure hkn P Q
    let A : Set ℝ := Set.Iio ((2⁻¹ : ℝ) ^ n)
    have hA : MeasurableSet A := measurableSet_Iio
    have hopt_le := testRisk_optimalTest_le (nullMeasure n P) (altMeasure n (k n) P Q)
      (measurable_edgeTest n hA)
    have htype1 : (nullMeasure n P).real {x | edgeTest n A x = true} ≤
        (n.choose 2 : ℝ) * (2⁻¹ : ℝ) ^ n := by
      rw [edgeTest_eq_true_set]
      have hr' : (nullMeasure n P) (⋃ e : Edge n, {x | x e ∈ A}) ≤
          ∑ e : Edge n, (nullMeasure n P) {x | x e ∈ A} := by
        simpa [tsum_fintype] using
          measure_iUnion_le (μ := nullMeasure n P) (fun e : Edge n ↦ {x | x e ∈ A})
      have hsum_le : (nullMeasure n P).real (⋃ e : Edge n, {x | x e ∈ A}) ≤
          ∑ e : Edge n, (nullMeasure n P).real {x | x e ∈ A} := by
        rw [measureReal_def]
        have hr'' := ENNReal.toReal_mono (ENNReal.sum_ne_top.mpr fun _ _ ↦
          measure_ne_top (nullMeasure n P) _) hr'
        rwa [ENNReal.toReal_sum (fun _ _ ↦ measure_ne_top (nullMeasure n P) _)] at hr''
      have he_val : ∀ e : Edge n, (nullMeasure n P).real {x | x e ∈ A} = (2⁻¹ : ℝ) ^ n := fun e ↦ by
        rw [measureReal_def, show {x : Edge n → ℝ | x e ∈ A} = (fun x ↦ x e) ⁻¹' A from rfl,
          ← Measure.map_apply (measurable_pi_apply e) hA, (hasLaw_eval_nullMeasure n P e).map_eq]
        dsimp [P, A]
        rw [TauCeti.Probability.uniformMeasure_Iio zero_lt_one
          (pow_le_one₀ (by norm_num) (by norm_num)),
          sub_zero, sub_zero, div_one, ENNReal.toReal_ofReal (by positivity)]
      exact hsum_le.trans_eq (by simp_rw [he_val, Finset.sum_const, Finset.card_univ, card_edge,
        nsmul_eq_mul])
    have htype2 : (altMeasure n (k n) P Q).real {x | edgeTest n A x = false} ≤
        Real.exp (-(((k'' n : ℝ) - 1) / 4)) := by
      have hQ_Ac_le : Q.real Aᶜ ≤ 1 - (2 * (k'' n : ℝ))⁻¹ := by
        rw [probReal_compl_eq_one_sub hA]; dsimp [A]; linarith [hQ_tail n hn1]
      have hP_Ac_le : P.real Aᶜ ^ (n.choose 2 - (k n).choose 2) ≤ 1 := pow_le_one₀
        measureReal_nonneg ((measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ)
      have havg : (altMeasure n (k n) P Q).real {x | edgeTest n A x = false} ≤
          (1 - (2 * (k'' n : ℝ))⁻¹) ^ ((k n).choose 2) := by
        rw [edgeTest_eq_false_set, altMeasure_real_pi_compl_eq hkn A]
        exact (mul_le_mul_of_nonneg_left hP_Ac_le (pow_nonneg measureReal_nonneg _)).trans
          (by rw [mul_one]; exact pow_le_pow_left₀ measureReal_nonneg hQ_Ac_le _)
      have hk''_n_ge2 : (2 : ℝ) ≤ (k'' n : ℝ) := by exact_mod_cast hk''_ge2 n
      have hinv_le : (2 * (k'' n : ℝ))⁻¹ ≤ 1 := (inv_le_one₀ (by linarith)).mpr (by linarith)
      have h1_sub_nn : 0 ≤ 1 - (2 * (k'' n : ℝ))⁻¹ := by linarith
      have hle_exp : 1 - (2 * (k'' n : ℝ))⁻¹ ≤ Real.exp (-((2 * (k'' n : ℝ))⁻¹)) := by
        linarith [Real.add_one_le_exp (-((2 * (k'' n : ℝ))⁻¹))]
      have hpow_exp : (1 - (2 * (k'' n : ℝ))⁻¹) ^ ((k n).choose 2) ≤
          Real.exp (-((k n).choose 2 : ℝ) * (2 * (k'' n : ℝ))⁻¹) :=
        (pow_le_pow_left₀ h1_sub_nn hle_exp _).trans_eq
          (by rw [← Real.exp_nat_mul]; congr 1; ring)
      have hchoose_formula : ((k'' n).choose 2 : ℝ) = (k'' n : ℝ) * ((k'' n : ℝ) - 1) / 2 := by
        have hmul : 2 * (k'' n).choose 2 = k'' n * (k'' n - 1) := by
          rw [Nat.choose_two_right, Nat.mul_div_cancel' (Nat.even_mul_pred_self (k'' n)).two_dvd]
        have h1 : 1 ≤ k'' n := by have := hk''_ge2 n; omega
        have hmul_z : (2 : ℤ) * ((k'' n).choose 2 : ℤ) = (k'' n : ℤ) * ((k'' n : ℤ) - 1) := by
          zify [h1] at hmul; exact hmul
        linarith [show (2 : ℝ) * ((k'' n).choose 2 : ℝ) =
          (k'' n : ℝ) * ((k'' n : ℝ) - 1) by exact_mod_cast hmul_z]
      have hk_pos : (0 : ℝ) < (k'' n : ℝ) := by linarith
      have hexp_arg : -((k n).choose 2 : ℝ) * (2 * (k'' n : ℝ))⁻¹ ≤ -(((k'' n : ℝ) - 1) / 4) := by
        have h1 : ((k'' n : ℝ) - 1) / 4 =
            ((k'' n : ℝ) * ((k'' n : ℝ) - 1) / 2) * (2 * (k'' n : ℝ))⁻¹ := by
          field_simp [hk_pos.ne']; ring
        have hchoose_ge : ((k'' n).choose 2 : ℝ) ≤ ((k n).choose 2 : ℝ) := by
          exact_mod_cast Nat.choose_le_choose 2 (hk''_le n hk2)
        have h2 := mul_le_mul_of_nonneg_right hchoose_ge (by positivity : 0 ≤ (2 * (k'' n : ℝ))⁻¹)
        rw [h1, ← hchoose_formula]; linarith
      exact havg.trans (hpow_exp.trans (Real.exp_le_exp.mpr hexp_arg))
    have hrisk_T : testRisk (nullMeasure n P) (altMeasure n (k n) P Q) (edgeTest n A) ≤
        bound n := by rw [testRisk_def]; dsimp [bound]; linarith
    exact hopt_le.trans hrisk_T
  · rw [testRisk_optimalTest_eq_zero_of_lt hkn]; dsimp [bound]; positivity

end SlowGrowthConstruction

end Papers.arxiv_2506_21543
