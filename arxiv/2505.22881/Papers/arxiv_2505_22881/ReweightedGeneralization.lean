module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hyungki Im, Wyame Benslimane, Paul Grigas,
   "Smart Surrogate Losses for Contextual Stochastic Linear Optimization with Robust
   Constraints", arXiv:2505.22881 (v1), https://arxiv.org/abs/2505.22881v1. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_22881.GeneralizationBounds

import Mathlib.MeasureTheory.Integral.Prod

/-!
# Importance-Reweighted Empirical Concentration and Generalization Bounds

This module formalizes Lemma B.3 and Proposition B.4 from Appendix B.1 (`arXiv-supp.tex:97-115`) of
Hyungki Im, Wyame Benslimane, and Paul Grigas, *Smart Surrogate Losses for Contextual Stochastic
Linear Optimization with Robust Constraints* (`arXiv:2505.22881v1`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2505_22881.empirical_reweighted_diff_le_pointwise`,
  `Papers.arxiv_2505_22881.empirical_reweighted_diff_le_uniform`,
  `Papers.arxiv_2505_22881.counterexample_lem_kmm_uniform_unrestricted`.
- `Papers.arxiv_2505_22881.reweighted_cost_generalization_bound_pointwise`,
  `Papers.arxiv_2505_22881.reweighted_cost_generalization_bound_uniform`.

## Source correspondence

- Appendix B.1 (`arXiv-supp.tex:97-115`): Lemma B.3 $\leftrightarrow$
  `empirical_reweighted_diff_le_pointwise`, `empirical_reweighted_diff_le_uniform`,
  `counterexample_lem_kmm_uniform_unrestricted`; Proposition B.4 $\leftrightarrow$
  `reweighted_cost_generalization_bound_pointwise`,
  `reweighted_cost_generalization_bound_uniform`.

## Formalization Notes

- Appendix B.1, Lemma B.3 (`\label{lem:kmm}`, `arXiv-supp.tex:99-105`, `arXiv:2505.22881v1`) and
  Proposition B.4 (`arXiv-supp.tex:108-114`, `arXiv:2505.22881v1`): Huang et al. (2006) Lemma 4
  bounds a fixed $f$ (`empirical_reweighted_diff_le_pointwise`,
  `reweighted_cost_generalization_bound_pointwise`), while uniformity over $\mathcal{F}$ requires
  complexity control (`counterexample_lem_kmm_uniform_unrestricted`; repaired in
  `empirical_reweighted_diff_le_uniform` and `reweighted_cost_generalization_bound_uniform`).
-/

@[expose] public section

namespace Papers.arxiv_2505_22881

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal RealInnerProductSpace Topology

private abbrev Vec (k : ℕ) := EuclideanSpace ℝ (Fin k)
private abbrev CtxCost (p d : ℕ) := EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin d)
private abbrev SamplePair (n p d : ℕ) := (Fin n → CtxCost p d) × (Fin n → CtxCost p d)

/-! ### 1. Sub-Gaussian Concentration and Symmetrization Helpers -/

private lemma measureReal_compl_ge_one_sub {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {A B : Set Ω} (huniv : univ ⊆ A ∪ B) {δ : ℝ} (hB : μ.real B ≤ δ) :
    1 - δ ≤ μ.real A := by
  linarith [(probReal_univ (μ := μ)).symm.le.trans
    ((measureReal_mono huniv).trans (measureReal_union_le A B))]

private lemma measureReal_ge_one_sub_of_omega {Ω_sp : Type*} [MeasurableSpace Ω_sp]
    {μ : Measure Ω_sp} [IsProbabilityMeasure μ] {Ω δ : ℝ} (hδ : 0 < δ) (hΩ : 0 ≤ Ω)
    {A : Set Ω_sp} {W : Ω_sp → ℝ} {t : ℝ} (h0 : Ω = 0 → ∀ ω, ω ∈ A) (hpos : ∀ ω, W ω < t → ω ∈ A)
    (htail : 0 < Ω → μ.real {ω | t ≤ W ω} ≤ δ) : 1 - δ ≤ μ.real A := by
  rcases eq_or_lt_of_le hΩ with hΩ0 | hΩ_pos
  · rw [eq_univ_of_forall (h0 hΩ0.symm), probReal_univ]; linarith
  · refine measureReal_compl_ge_one_sub
      (fun ω _ ↦ if hbad : t ≤ W ω then Or.inr hbad else Or.inl (hpos ω (not_le.mp hbad)))
      (htail hΩ_pos)

private lemma exists_countable_neg_cost_excess {p d m n : ℕ}
    {S C : Set (Vec d)} {wStar : Vec d → Set (Vec m) → Vec d} {U : Vec p → Set (Vec m)}
    (D : Measure (CtxCost p d)) [IsProbabilityMeasure D] {F : Set (Vec p → Vec d)}
    (hn : 0 < n) (hΩ : 0 ≤ omegaBound S C)
    (hsep : HasCountablePointwiseDense (inducedCostClass wStar U F))
    (hmeas : ∀ f ∈ F, Measurable (inducedCostFn wStar U f))
    (hbdd : ∀ f ∈ F, ∀ z, inducedCostFn wStar U f z ∈ Icc 0 (omegaBound S C)) :
    ∃ 𝒢₀ : Set (CtxCost p d → ℝ), (∀ s₁ : Fin n → CtxCost p d, ∀ f ∈ F,
        populationCostRisk wStar U D f - empiricalCostRisk wStar U s₁ f ≤
          empiricalSupExcess D 𝒢₀ s₁) ∧
      (∫ y, empiricalSupExcess D 𝒢₀ y ∂Measure.pi (fun _ : Fin n ↦ D) ≤
        2 * costRademacherComplexity wStar U n D F) ∧
      0 ≤ costRademacherComplexity wStar U n D F ∧
      (∀ s₁ : Fin n → CtxCost p d, |empiricalSupExcess D 𝒢₀ s₁| ≤ omegaBound S C) ∧
      HasSubgaussianMGF (fun s₁ : Fin n → CtxCost p d ↦ empiricalSupExcess D 𝒢₀ s₁ -
          ∫ y, empiricalSupExcess D 𝒢₀ y ∂Measure.pi (fun _ : Fin n ↦ D))
        ((omegaBound S C).toNNReal ^ 2 / (4 * (n : ℝ≥0))) (Measure.pi fun _ : Fin n ↦ D) := by
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  let Ω := omegaBound S C
  let ℱ : Set (CtxCost p d → ℝ) := inducedCostClass wStar U F
  let 𝒢 : Set (CtxCost p d → ℝ) := (-·) '' ℱ
  have hg_meas : ∀ g ∈ 𝒢, Measurable g := by rintro _ ⟨_, ⟨f, hf, rfl⟩, rfl⟩; exact (hmeas f hf).neg
  have hg_Icc : ∀ g ∈ 𝒢, ∀ z, g z ∈ Icc (-Ω) 0 := by
    rintro _ ⟨_, ⟨f, hf, rfl⟩, rfl⟩ z
    exact ⟨neg_le_neg (hbdd f hf z).2, neg_nonpos.mpr (hbdd f hf z).1⟩
  have hg_abs : ∀ g ∈ 𝒢, ∀ z, |g z| ≤ Ω := fun g hg z ↦
    abs_le.mpr ⟨(hg_Icc g hg z).1, (hg_Icc g hg z).2.trans hΩ⟩
  have hg_osc : ∀ g ∈ 𝒢, ∀ z₁ z₂ : CtxCost p d, |g z₁ - g z₂| ≤ Ω := fun g hg z₁ z₂ ↦
    abs_le.mpr ⟨by linarith [(hg_Icc g hg z₁).1, (hg_Icc g hg z₂).2],
      by linarith [(hg_Icc g hg z₁).2, (hg_Icc g hg z₂).1]⟩
  have hg_int : ∀ g ∈ 𝒢, Integrable g D := fun g hg ↦
    Integrable.of_bound (hg_meas g hg).aestronglyMeasurable Ω
      (ae_of_all D fun z ↦ (Real.norm_eq_abs _).trans_le (hg_abs g hg z))
  obtain ⟨𝒢₀, hsub, hcnt, hlim⟩ := hsep.neg
  have hm₀ : ∀ g ∈ 𝒢₀, Measurable g := fun g hg ↦ hg_meas g (hsub hg)
  have hint₀ : ∀ g ∈ 𝒢₀, Integrable g D := fun g hg ↦ hg_int g (hsub hg)
  have habs₀ : ∀ g ∈ 𝒢₀, ∀ z, |g z| ≤ Ω := fun g hg ↦ hg_abs g (hsub hg)
  have hosc₀ : ∀ g ∈ 𝒢₀, ∀ z₁ z₂ : CtxCost p d, |g z₁ - g z₂| ≤ Ω := fun g hg ↦ hg_osc g (hsub hg)
  have heq_exc := empiricalSupExcess_eq_of_pointwiseDense (κ := Fin n) D hsub hg_meas hg_abs hlim
  have heq_rad₀ := populationRademacherComplexity_eq_of_pointwiseDense D (Fin n) hsub hg_abs hlim
  have hrad_eq : populationRademacherComplexity (Fin n) D 𝒢₀ =
      costRademacherComplexity wStar U n D F := by
    rw [← heq_rad₀, costRademacherComplexity_def, populationRademacherComplexity_def,
      populationRademacherComplexity_def]
    congr 1; ext s₁; exact empiricalRademacherComplexity_neg ℱ s₁
  refine ⟨𝒢₀, fun s₁ f hf ↦ ?_,
    hrad_eq ▸ integral_empiricalSupExcess_le_two_mul_of_bdd (κ := Fin n) D hcnt hm₀ hΩ habs₀, ?_,
    fun s₁ ↦ abs_empiricalSupExcess_le_of_osc D hint₀ hΩ hosc₀ s₁, ?_⟩
  · rw [← heq_exc s₁]
    have hmem : -inducedCostFn wStar U f ∈ 𝒢 := ⟨inducedCostFn wStar U f, ⟨f, hf, rfl⟩, rfl⟩
    have hle := le_empiricalSupExcess (bddAbove_empiricalSupExcess_of_osc D hg_int hg_osc s₁) hmem
    have hrew : empiricalExpectation s₁ (-inducedCostFn wStar U f) -
        ∫ z, (-inducedCostFn wStar U f) z ∂D =
        populationCostRisk wStar U D f - empiricalCostRisk wStar U s₁ f := by
      change empiricalExpectation s₁ (fun z ↦ -inducedCostFn wStar U f z) -
        ∫ z, -inducedCostFn wStar U f z ∂D = _
      rw [empiricalExpectation_neg, integral_neg, populationCostRisk_def, empiricalCostRisk_def]
      ring
    rwa [hrew] at hle
  · rw [← hrad_eq, populationRademacherComplexity_def]
    exact integral_nonneg fun s₁ ↦ empiricalRademacherComplexity_nonneg
      ⟨Ω, fun g hg i ↦ habs₀ g hg (s₁ i)⟩
  · simpa only [Fintype.card_fin] using
      hasSubgaussianMGF_empiricalSupExcess_of_osc (κ := Fin n) D hcnt hm₀ hint₀ hΩ hosc₀

private lemma hasSubgaussianMGF_add_prod {Ω₁ Ω₂ : Type*}
    [MeasurableSpace Ω₁] [MeasurableSpace Ω₂] {μ₁ : Measure Ω₁} {μ₂ : Measure Ω₂}
    [SigmaFinite μ₁] [SigmaFinite μ₂] {X : Ω₁ → ℝ} {Y : Ω₂ → ℝ} {cX cY : ℝ≥0}
    (hX : HasSubgaussianMGF X cX μ₁) (hY : HasSubgaussianMGF Y cY μ₂) :
    HasSubgaussianMGF (fun p : Ω₁ × Ω₂ ↦ X p.1 + Y p.2) (cX + cY) (μ₁.prod μ₂) where
  integrable_exp_mul t := by
    simp_rw [mul_add, Real.exp_add]
    exact (hX.integrable_exp_mul t).mul_prod (hY.integrable_exp_mul t)
  mgf_le t := by
    change ∫ p : Ω₁ × Ω₂, Real.exp (t * (X p.1 + Y p.2)) ∂(μ₁.prod μ₂) ≤ _
    simp_rw [mul_add, Real.exp_add]
    rw [integral_prod_mul (fun x : Ω₁ ↦ Real.exp (t * X x)) (fun y : Ω₂ ↦ Real.exp (t * Y y))]
    calc (∫ x, Real.exp (t * X x) ∂μ₁) * (∫ y, Real.exp (t * Y y) ∂μ₂)
        ≤ Real.exp (cX * t ^ 2 / 2) * Real.exp (cY * t ^ 2 / 2) :=
          mul_le_mul (hX.mgf_le t) (hY.mgf_le t)
            (integral_nonneg fun _ ↦ (Real.exp_pos _).le) (Real.exp_pos _).le
      _ = Real.exp (↑(cX + cY) * t ^ 2 / 2) := by
          rw [← Real.exp_add, NNReal.coe_add]; congr 1; ring

private lemma hasSubgaussianMGF_sub_prod {Ω₁ Ω₂ : Type*}
    [MeasurableSpace Ω₁] [MeasurableSpace Ω₂] {μ₁ : Measure Ω₁} {μ₂ : Measure Ω₂}
    [SigmaFinite μ₁] [SigmaFinite μ₂] {X : Ω₁ → ℝ} {Y : Ω₂ → ℝ} {cX cY : ℝ≥0}
    (hX : HasSubgaussianMGF X cX μ₁) (hY : HasSubgaussianMGF Y cY μ₂) :
    HasSubgaussianMGF (fun p : Ω₁ × Ω₂ ↦ X p.1 - Y p.2) (cX + cY) (μ₁.prod μ₂) :=
  hasSubgaussianMGF_add_prod hX hY.neg

private lemma hasSubgaussianMGF_comp_fst {Ω₁ Ω₂ : Type*}
    [MeasurableSpace Ω₁] [MeasurableSpace Ω₂] {μ₁ : Measure Ω₁} (μ₂ : Measure Ω₂)
    [SigmaFinite μ₁] [IsProbabilityMeasure μ₂] {X : Ω₁ → ℝ} {cX : ℝ≥0}
    (hX : HasSubgaussianMGF X cX μ₁) :
    HasSubgaussianMGF (fun p : Ω₁ × Ω₂ ↦ X p.1) cX (μ₁.prod μ₂) := by
  simpa only [add_zero] using hasSubgaussianMGF_add_prod hX (HasSubgaussianMGF.fun_zero (μ := μ₂))

private lemma hasSubgaussianMGF_empiricalExpectation_sub_of_abs_le {α : Type*}
    [MeasurableSpace α] (P : Measure α) [IsProbabilityMeasure P] {n : ℕ} (hn : 0 < n)
    {g : α → ℝ} (hg_meas : Measurable g) {M : ℝ} (hM : 0 ≤ M) (hg_bdd : ∀ z, |g z| ≤ M) :
    HasSubgaussianMGF (fun s : Fin n → α ↦ empiricalExpectation s g - ∫ z, g z ∂P)
      (M.toNNReal ^ 2 / (n : ℝ≥0)) (Measure.pi fun _ : Fin n ↦ P) := by
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  have hg_int : Integrable g P := Integrable.of_bound hg_meas.aestronglyMeasurable M
    (ae_of_all P fun z ↦ (Real.norm_eq_abs _).trans_le (hg_bdd z))
  have hsub := hasSubgaussianMGF_empiricalSupExcess_of_bdd (κ := Fin n) P
    (countable_singleton g) (fun f hf ↦ (mem_singleton_iff.mp hf) ▸ hg_meas) hM
    (fun f hf z ↦ (mem_singleton_iff.mp hf) ▸ hg_bdd z)
  rw [Fintype.card_fin] at hsub
  refine hsub.congr (ae_of_all _ fun s ↦ ?_)
  dsimp only; simp_rw [empiricalSupExcess_singleton]
  have hint_zero : ∫ y : Fin n → α, (empiricalExpectation y g - ∫ z, g z ∂P)
      ∂Measure.pi (fun _ : Fin n ↦ P) = 0 := by
    have hemp_int : Integrable (fun y : Fin n → α ↦ empiricalExpectation y g)
        (Measure.pi fun _ : Fin n ↦ P) :=
      integrable_empiricalExpectation (fun i ↦ measurable_pi_apply i)
        (fun i ↦ (measurePreserving_eval (fun _ : Fin n ↦ P) i).map_eq) hg_int
    rw [integral_sub hemp_int (integrable_const _), integral_empiricalExpectation_pi hg_int,
      integral_const, probReal_univ, smul_eq_mul, one_mul, sub_self]
  rw [hint_zero, sub_zero]

private lemma measureReal_abs_ge_le_two_mul_exp {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {W : Ω → ℝ} {v : ℝ≥0} (hW : HasSubgaussianMGF W v μ) {t : ℝ}
    (ht : 0 ≤ t) : μ.real {ω | t ≤ |W ω|} ≤ 2 * Real.exp (-t ^ 2 / (2 * (v : ℝ))) := by
  have hsub : {ω | t ≤ |W ω|} ⊆ {ω | t ≤ W ω} ∪ {ω | t ≤ (-W) ω} := fun ω hω ↦ by
    rcases le_abs.mp (show t ≤ |W ω| from hω) with h | h
    · exact Or.inl h
    · exact Or.inr h
  calc μ.real {ω | t ≤ |W ω|} ≤ μ.real ({ω | t ≤ W ω} ∪ {ω | t ≤ (-W) ω}) := measureReal_mono hsub
    _ ≤ μ.real {ω | t ≤ W ω} + μ.real {ω | t ≤ (-W) ω} := measureReal_union_le _ _
    _ ≤ Real.exp (-t ^ 2 / (2 * (v : ℝ))) + Real.exp (-t ^ 2 / (2 * (v : ℝ))) :=
        add_le_add (hW.measure_ge_le ht) (hW.neg.measure_ge_le ht)
    _ = 2 * Real.exp (-t ^ 2 / (2 * (v : ℝ))) := by ring

private lemma var_proxy_reweighted_coe {n : ℕ} {Ω B : ℝ} (hΩ : 0 ≤ Ω) (hB : 0 ≤ B) :
    (((Ω.toNNReal ^ 2 / (n : ℝ≥0) + (B * Ω).toNNReal ^ 2 / (n : ℝ≥0)) : ℝ≥0) : ℝ) =
      (B ^ 2 + 1) * Ω ^ 2 / (n : ℝ) := by
  push_cast; rw [Real.coe_toNNReal _ hΩ, Real.coe_toNNReal _ (mul_nonneg hB hΩ)]; ring

private lemma exp_neg_reweighted_tail_eq {n : ℕ} (hn : 0 < n) {δ Ω B : ℝ} (hδ : 0 < δ)
    (hδ1 : δ ≤ 1) (hΩ : 0 < Ω) (hB : 0 ≤ B) :
    Real.exp (-(√(2 * Real.log (2 / δ)) * Ω * √((B ^ 2 + 1) / (n : ℝ))) ^ 2 /
      (2 * (((Ω.toNNReal ^ 2 / (n : ℝ≥0) + (B * Ω).toNNReal ^ 2 / (n : ℝ≥0)) : ℝ≥0) : ℝ))) =
      δ / 2 := by
  rw [var_proxy_reweighted_coe hΩ.le hB]
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
  have hΩ_ne : Ω ≠ 0 := hΩ.ne'
  have hB1_ne : B ^ 2 + 1 ≠ 0 := by positivity
  have hlog2_nn : 0 ≤ Real.log (2 / δ) := Real.log_nonneg ((one_le_div hδ).mpr (by linarith))
  have harg : -(√(2 * Real.log (2 / δ)) * Ω * √((B ^ 2 + 1) / (n : ℝ))) ^ 2 /
      (2 * ((B ^ 2 + 1) * Ω ^ 2 / (n : ℝ))) = -Real.log (2 / δ) := by
    rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity),
      Real.sq_sqrt (div_nonneg (by positivity) hn_pos.le)]
    field_simp
  rw [harg, Real.exp_neg, Real.exp_log (div_pos zero_lt_two hδ), inv_div]

private lemma hasSubgaussianMGF_empirical_sub_reweighted {p d m n : ℕ}
    {S C : Set (Vec d)} {wStar : Vec d → Set (Vec m) → Vec d} {U : Vec p → Set (Vec m)}
    (D Dtilde : Measure (CtxCost p d)) [IsProbabilityMeasure D] [IsProbabilityMeasure Dtilde]
    {β : Vec p → ℝ} {B : ℝ} {f : Vec p → Vec d} (hn : 0 < n) (hΩ : 0 ≤ omegaBound S C) (hB : 0 ≤ B)
    (hβ_meas : Measurable β) (hβ_bdd : ∀ x, β x ∈ Icc 0 B)
    (hf_meas : Measurable (inducedCostFn wStar U f))
    (hf_bdd : ∀ z, |inducedCostFn wStar U f z| ≤ omegaBound S C)
    (hunbiased : ∫ z, β z.1 * inducedCostFn wStar U f z ∂Dtilde = populationCostRisk wStar U D f) :
    HasSubgaussianMGF (fun pair : SamplePair n p d ↦
        empiricalCostRisk wStar U pair.1 f - reweightedEmpiricalCostRisk wStar U β pair.2 f)
      ((omegaBound S C).toNNReal ^ 2 / (n : ℝ≥0) + (B * omegaBound S C).toNNReal ^ 2 / (n : ℝ≥0))
      ((Measure.pi fun _ : Fin n ↦ D).prod (Measure.pi fun _ : Fin n ↦ Dtilde)) := by
  have hsub₁ : HasSubgaussianMGF (fun s₁ : Fin n → CtxCost p d ↦
        empiricalCostRisk wStar U s₁ f - populationCostRisk wStar U D f)
      ((omegaBound S C).toNNReal ^ 2 / (n : ℝ≥0)) (Measure.pi fun _ : Fin n ↦ D) :=
    hasSubgaussianMGF_empiricalExpectation_sub_of_abs_le D hn hf_meas hΩ hf_bdd
  have hsub₂ : HasSubgaussianMGF (fun s₂ : Fin n → CtxCost p d ↦
        reweightedEmpiricalCostRisk wStar U β s₂ f - populationCostRisk wStar U D f)
      ((B * omegaBound S C).toNNReal ^ 2 / (n : ℝ≥0)) (Measure.pi fun _ : Fin n ↦ Dtilde) := by
    rw [← hunbiased]
    refine hasSubgaussianMGF_empiricalExpectation_sub_of_abs_le Dtilde hn
      (g := fun z ↦ β z.1 * inducedCostFn wStar U f z)
      ((hβ_meas.comp measurable_fst).mul hf_meas) (mul_nonneg hB hΩ) fun z ↦ ?_
    rw [abs_mul, abs_of_nonneg (hβ_bdd z.1).1]
    exact mul_le_mul (hβ_bdd z.1).2 (hf_bdd z) (abs_nonneg _) hB
  exact (hasSubgaussianMGF_sub_prod hsub₁ hsub₂).congr (ae_of_all _ fun _ ↦ by dsimp only; ring)

private lemma hasCountablePointwiseDense_mul_left {p d : ℕ} (β : Vec p → ℝ)
    {𝒢 : Set (CtxCost p d → ℝ)} (hsep : HasCountablePointwiseDense 𝒢) :
    HasCountablePointwiseDense ((fun g z ↦ β z.1 * g z) '' 𝒢) := by
  obtain ⟨𝒢₀, hsub, hcnt, hlim⟩ := hsep
  refine ⟨(fun g z ↦ β z.1 * g z) '' 𝒢₀, image_mono hsub, hcnt.image _, ?_⟩
  rintro _ ⟨g, hg, rfl⟩
  obtain ⟨u, hu, htu⟩ := hlim g hg
  exact ⟨fun k z ↦ β z.1 * u k z, fun k ↦ mem_image_of_mem _ (hu k),
    fun z ↦ tendsto_const_nhds.mul (htu z)⟩

private lemma exists_countable_discrepancy {p d n : ℕ}
    (P : Measure (CtxCost p d)) [IsProbabilityMeasure P] {𝒢 : Set (CtxCost p d → ℝ)} {M : ℝ}
    (hn : 0 < n) (hM : 0 ≤ M) (hsep : HasCountablePointwiseDense 𝒢)
    (hm : ∀ g ∈ 𝒢, Measurable g) (hbd : ∀ g ∈ 𝒢, ∀ z, |g z| ≤ M) :
    ∃ 𝒢₀ : Set (CtxCost p d → ℝ), (∀ (s : Fin n → CtxCost p d), ∀ g ∈ 𝒢,
        |empiricalExpectation s g - ∫ z, g z ∂P| ≤ empiricalSupDiscrepancy P 𝒢₀ s) ∧
      (∫ y, empiricalSupDiscrepancy P 𝒢₀ y ∂Measure.pi (fun _ : Fin n ↦ P) ≤
        2 * absPopulationRademacherComplexity (Fin n) P 𝒢) ∧
      0 ≤ absPopulationRademacherComplexity (Fin n) P 𝒢 ∧
      (∀ s : Fin n → CtxCost p d, empiricalSupDiscrepancy P 𝒢₀ s ≤ 2 * M) ∧
      HasSubgaussianMGF (fun s : Fin n → CtxCost p d ↦ empiricalSupDiscrepancy P 𝒢₀ s -
          ∫ y, empiricalSupDiscrepancy P 𝒢₀ y ∂Measure.pi (fun _ : Fin n ↦ P))
        (M.toNNReal ^ 2 / (n : ℝ≥0)) (Measure.pi fun _ : Fin n ↦ P) := by
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  have hosc : ∀ g ∈ 𝒢, ∀ z₁ z₂ : CtxCost p d, |g z₁ - g z₂| ≤ 2 * M := fun g hg z₁ z₂ ↦ by
    linarith [abs_sub (g z₁) (g z₂), hbd g hg z₁, hbd g hg z₂]
  have hint : ∀ g ∈ 𝒢, Integrable g P := fun g hg ↦
    Integrable.of_bound (hm g hg).aestronglyMeasurable M
      (ae_of_all P fun z ↦ (Real.norm_eq_abs _).trans_le (hbd g hg z))
  obtain ⟨𝒢₀, hsub, hcnt, hlim⟩ := hsep
  have hm₀ : ∀ g ∈ 𝒢₀, Measurable g := fun g hg ↦ hm g (hsub hg)
  have hbd₀ : ∀ g ∈ 𝒢₀, ∀ z, |g z| ≤ M := fun g hg ↦ hbd g (hsub hg)
  have hosc₀ : ∀ g ∈ 𝒢₀, ∀ z₁ z₂ : CtxCost p d, |g z₁ - g z₂| ≤ 2 * M := fun g hg ↦ hosc g (hsub hg)
  have hint₀ : ∀ g ∈ 𝒢₀, Integrable g P := fun g hg ↦ hint g (hsub hg)
  have heq_disc := empiricalSupDiscrepancy_eq_of_pointwiseDense (κ := Fin n) P hsub hm hbd hlim
  have heq_rad := absPopulationRademacherComplexity_eq_of_pointwiseDense P (Fin n) hsub hbd hlim
  refine ⟨𝒢₀, fun s g hg ↦ by
      rw [← heq_disc s]
      exact abs_sub_le_empiricalSupDiscrepancy
        (bddAbove_empiricalSupDiscrepancy_of_osc P hint hosc s) hg,
    heq_rad ▸ integral_empiricalSupDiscrepancy_le_two_mul_of_bdd (κ := Fin n) P hcnt hm₀ hM hbd₀,
    integral_nonneg fun _ ↦ absEmpiricalRademacherComplexity_nonneg _ _,
    fun s ↦ empiricalSupDiscrepancy_le_of_osc P hint₀ (by positivity) hosc₀ s,
    by simpa only [Fintype.card_fin] using
        hasSubgaussianMGF_empiricalSupDiscrepancy_of_bdd (κ := Fin n) P hcnt hm₀ hM hbd₀⟩

private lemma exists_countable_reweighted_discrepancy {p d m n : ℕ}
    {S C : Set (Vec d)} {wStar : Vec d → Set (Vec m) → Vec d} {U : Vec p → Set (Vec m)}
    (D Dtilde : Measure (CtxCost p d)) [IsProbabilityMeasure D] [IsProbabilityMeasure Dtilde]
    {β : Vec p → ℝ} {B : ℝ} {F : Set (Vec p → Vec d)}
    (hn : 0 < n) (hΩ : 0 ≤ omegaBound S C) (hB : 0 ≤ B)
    (hβ_meas : Measurable β) (hβ_bdd : ∀ x, β x ∈ Icc 0 B)
    (hsep : HasCountablePointwiseDense (inducedCostClass wStar U F))
    (hmeas : ∀ f ∈ F, Measurable (inducedCostFn wStar U f))
    (hbdd : ∀ f ∈ F, ∀ z, |inducedCostFn wStar U f z| ≤ omegaBound S C) (hunbiased : ∀ f ∈ F,
      ∫ z, β z.1 * inducedCostFn wStar U f z ∂Dtilde = populationCostRisk wStar U D f) :
    ∃ 𝒢₁0 𝒢₂0 : Set (CtxCost p d → ℝ), (∀ (pair : SamplePair n p d) (f : _), f ∈ F →
        |empiricalCostRisk wStar U pair.1 f - reweightedEmpiricalCostRisk wStar U β pair.2 f| ≤
          empiricalSupDiscrepancy D 𝒢₁0 pair.1 + empiricalSupDiscrepancy Dtilde 𝒢₂0 pair.2) ∧
      (∫ y, empiricalSupDiscrepancy D 𝒢₁0 y ∂Measure.pi (fun _ : Fin n ↦ D) ≤
        2 * absPopulationRademacherComplexity (Fin n) D (inducedCostClass wStar U F)) ∧
      (∫ y, empiricalSupDiscrepancy Dtilde 𝒢₂0 y ∂Measure.pi (fun _ : Fin n ↦ Dtilde) ≤
        2 * absPopulationRademacherComplexity (Fin n) Dtilde
          ((fun g z ↦ β z.1 * g z) '' inducedCostClass wStar U F)) ∧
      0 ≤ absPopulationRademacherComplexity (Fin n) D (inducedCostClass wStar U F) ∧
      0 ≤ absPopulationRademacherComplexity (Fin n) Dtilde
          ((fun g z ↦ β z.1 * g z) '' inducedCostClass wStar U F) ∧
      (∀ pair : SamplePair n p d,
        empiricalSupDiscrepancy D 𝒢₁0 pair.1 + empiricalSupDiscrepancy Dtilde 𝒢₂0 pair.2 ≤
          2 * omegaBound S C + 2 * (B * omegaBound S C)) ∧
      HasSubgaussianMGF (fun pair : SamplePair n p d ↦ (empiricalSupDiscrepancy D 𝒢₁0 pair.1 -
            ∫ y, empiricalSupDiscrepancy D 𝒢₁0 y ∂Measure.pi (fun _ : Fin n ↦ D)) +
          (empiricalSupDiscrepancy Dtilde 𝒢₂0 pair.2 -
            ∫ y, empiricalSupDiscrepancy Dtilde 𝒢₂0 y ∂Measure.pi (fun _ : Fin n ↦ Dtilde)))
        ((omegaBound S C).toNNReal ^ 2 / (n : ℝ≥0) + (B * omegaBound S C).toNNReal ^ 2 / (n : ℝ≥0))
        ((Measure.pi fun _ : Fin n ↦ D).prod (Measure.pi fun _ : Fin n ↦ Dtilde)) := by
  let Ω := omegaBound S C
  let 𝒢₁ : Set (CtxCost p d → ℝ) := inducedCostClass wStar U F
  let 𝒢₂ : Set (CtxCost p d → ℝ) := (fun g z ↦ β z.1 * g z) '' 𝒢₁
  have hm₁ : ∀ g ∈ 𝒢₁, Measurable g := by rintro _ ⟨f, hf, rfl⟩; exact hmeas f hf
  have hbd₁ : ∀ g ∈ 𝒢₁, ∀ z, |g z| ≤ Ω := by rintro _ ⟨f, hf, rfl⟩ z; exact hbdd f hf z
  have hm₂ : ∀ h ∈ 𝒢₂, Measurable h := by
    rintro _ ⟨g, hg, rfl⟩; exact (hβ_meas.comp measurable_fst).mul (hm₁ g hg)
  have hbd₂ : ∀ h ∈ 𝒢₂, ∀ z, |h z| ≤ B * Ω := by
    rintro _ ⟨g, hg, rfl⟩ z; dsimp only; rw [abs_mul, abs_of_nonneg (hβ_bdd z.1).1]
    exact mul_le_mul (hβ_bdd z.1).2 (hbd₁ g hg z) (abs_nonneg _) hB
  obtain ⟨𝒢₁0, hpt₁, hsym₁, hrad₁_nn, hbdd₁, hsubG₁⟩ :=
    exists_countable_discrepancy D hn hΩ hsep hm₁ hbd₁
  obtain ⟨𝒢₂0, hpt₂, hsym₂, hrad₂_nn, hbdd₂, hsubG₂⟩ :=
    exists_countable_discrepancy Dtilde hn (mul_nonneg hB hΩ)
      (hasCountablePointwiseDense_mul_left β hsep) hm₂ hbd₂
  refine ⟨𝒢₁0, 𝒢₂0, fun pair f hf ↦ ?_, hsym₁, hsym₂, hrad₁_nn, hrad₂_nn,
    fun pair ↦ add_le_add (hbdd₁ pair.1) (hbdd₂ pair.2), hasSubgaussianMGF_add_prod hsubG₁ hsubG₂⟩
  have h1 := hpt₁ pair.1 (inducedCostFn wStar U f) ⟨f, hf, rfl⟩
  have h2 := hpt₂ pair.2 (fun z ↦ β z.1 * inducedCostFn wStar U f z)
    ⟨inducedCostFn wStar U f, ⟨f, hf, rfl⟩, rfl⟩
  rw [← populationCostRisk_def, ← empiricalCostRisk_def] at h1
  rw [hunbiased f hf, ← reweightedEmpiricalCostRisk_def] at h2
  have hsplit : empiricalCostRisk wStar U pair.1 f -
      reweightedEmpiricalCostRisk wStar U β pair.2 f =
      (empiricalCostRisk wStar U pair.1 f - populationCostRisk wStar U D f) -
        (reweightedEmpiricalCostRisk wStar U β pair.2 f - populationCostRisk wStar U D f) := by ring
  linarith [hsplit ▸ abs_sub (empiricalCostRisk wStar U pair.1 f - populationCostRisk wStar U D f)
    (reweightedEmpiricalCostRisk wStar U β pair.2 f - populationCostRisk wStar U D f)]

/-! ### 2. Empirical vs. Importance-Reweighted Risk Concentration Bounds and Counterexample -/

/-- Pointwise importance-reweighted empirical risk concentration bound (matching the right-hand
side of Huang et al. (2006) Lemma 4): for a fixed cost predictor $f$ whose induced cost function is
bounded by $\Omega_S(\mathcal{C})$ and satisfies the covariate-shift unbiasedness identity
$\mathbb{E}_{\tilde{\mathcal{D}}}[\beta(\mathbf{x})\,\mathrm{cost}(f(\mathbf{x}), \mathbf{c};
\mathcal{U}(\mathbf{x}))] = \mathcal{R}_{\mathcal{D}}(f)$ with $\beta(\mathbf{x}) \in [0, B]$, with
probability at least $1 - \delta$ over independent $n$-samples from $\mathcal{D}$ and
$\tilde{\mathcal{D}}$,
$|\hat{\mathcal{R}}_{\mathcal{D}}^n(f) - \hat{\mathcal{R}}_{\beta\tilde{\mathcal{D}}}^n(f)| \le
(1 + \sqrt{2 \log(2/\delta)})\,\Omega_S(\mathcal{C})\sqrt{\frac{B^2 + 1}{n}}$. -/
theorem empirical_reweighted_diff_le_pointwise {p d m n : ℕ}
    {S C : Set (EuclideanSpace ℝ (Fin d))}
    {wStar : EuclideanSpace ℝ (Fin d) → Set (EuclideanSpace ℝ (Fin m)) → EuclideanSpace ℝ (Fin d)}
    {U : EuclideanSpace ℝ (Fin p) → Set (EuclideanSpace ℝ (Fin m))}
    {D Dtilde : Measure (EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin d))}
    [IsProbabilityMeasure D] [IsProbabilityMeasure Dtilde]
    {β : EuclideanSpace ℝ (Fin p) → ℝ} {B : ℝ}
    {f : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin d)}
    (hn : 0 < n) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hΩ : 0 ≤ omegaBound S C) (hB : 0 ≤ B)
    (hβ_meas : Measurable β) (hβ_bdd : ∀ x, β x ∈ Icc 0 B)
    (hf_meas : Measurable (inducedCostFn wStar U f))
    (hf_bdd : ∀ z, |inducedCostFn wStar U f z| ≤ omegaBound S C)
    (hunbiased : ∫ z, β z.1 * inducedCostFn wStar U f z ∂Dtilde = populationCostRisk wStar U D f) :
    1 - δ ≤ ((Measure.pi fun _ : Fin n ↦ D).prod (Measure.pi fun _ : Fin n ↦ Dtilde)).real
      {pair : (Fin n → EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin d)) ×
          (Fin n → EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin d)) |
        |empiricalCostRisk wStar U pair.1 f - reweightedEmpiricalCostRisk wStar U β pair.2 f| ≤
          (1 + √(2 * Real.log (2 / δ))) * omegaBound S C * √((B ^ 2 + 1) / (n : ℝ))} := by
  let Ω := omegaBound S C
  let t₀ : ℝ := √(2 * Real.log (2 / δ)) * Ω * √((B ^ 2 + 1) / (n : ℝ))
  have hlog2_nn : 0 ≤ Real.log (2 / δ) := Real.log_nonneg ((one_le_div hδ).mpr (by linarith))
  refine measureReal_ge_one_sub_of_omega hδ hΩ (t := t₀)
    (W := fun pair ↦ |empiricalCostRisk wStar U pair.1 f -
      reweightedEmpiricalCostRisk wStar U β pair.2 f|)
    (fun hΩ0 pair ↦ ?_) (fun _ hbad ↦ ?_) (fun hΩ_pos ↦ ?_)
  · change |empiricalCostRisk wStar U pair.1 f - reweightedEmpiricalCostRisk wStar U β pair.2 f| ≤ _
    have hf0 : ∀ z, inducedCostFn wStar U f z = 0 := fun z ↦
      abs_nonpos_iff.mp ((hf_bdd z).trans hΩ0.le)
    have he0 : empiricalCostRisk wStar U pair.1 f = 0 := by
      rw [empiricalCostRisk_def, empiricalExpectation_def]; simp_rw [hf0]; simp
    have hr0 : reweightedEmpiricalCostRisk wStar U β pair.2 f = 0 := by
      rw [reweightedEmpiricalCostRisk_def, empiricalExpectation_def]; simp_rw [hf0]; simp
    rw [he0, hr0, sub_self, abs_zero]; positivity
  · have h1 : 0 ≤ 1 * Ω * √((B ^ 2 + 1) / (n : ℝ)) := by positivity
    exact hbad.le.trans (by dsimp [t₀]; linarith)
  · have hsub_diff := hasSubgaussianMGF_empirical_sub_reweighted D Dtilde hn hΩ hB hβ_meas hβ_bdd
      hf_meas hf_bdd hunbiased
    exact (measureReal_abs_ge_le_two_mul_exp hsub_diff (by positivity)).trans_eq
      (by rw [exp_neg_reweighted_tail_eq hn hδ hδ1 hΩ_pos hB]; ring)

/-- Uniform-over-$\mathcal{F}$ importance-reweighted empirical risk concentration bound: if
$\mathcal{F}$ is pointwise separable, its induced cost functions are bounded by
$\Omega_S(\mathcal{C})$, and the covariate-shift unbiasedness identity holds for all
$f \in \mathcal{F}$ with $\beta(\mathbf{x}) \in [0, B]$, then with probability at least
$1 - \delta$ over independent $n$-samples from $\mathcal{D}$ and $\tilde{\mathcal{D}}$, every
$f \in \mathcal{F}$ satisfies
$|\hat{\mathcal{R}}_{\mathcal{D}}^n(f) - \hat{\mathcal{R}}_{\beta\tilde{\mathcal{D}}}^n(f)| \le
2 \bar{\mathfrak{R}}_n(\mathcal{G}_1; \mathcal{D}) +
2 \bar{\mathfrak{R}}_n(\mathcal{G}_2; \tilde{\mathcal{D}}) +
\sqrt{2 \log(2/\delta)}\,\Omega_S(\mathcal{C})\sqrt{\frac{B^2 + 1}{n}}$. -/
theorem empirical_reweighted_diff_le_uniform {p d m n : ℕ}
    {S C : Set (EuclideanSpace ℝ (Fin d))}
    {wStar : EuclideanSpace ℝ (Fin d) → Set (EuclideanSpace ℝ (Fin m)) → EuclideanSpace ℝ (Fin d)}
    {U : EuclideanSpace ℝ (Fin p) → Set (EuclideanSpace ℝ (Fin m))}
    {D Dtilde : Measure (EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin d))}
    [IsProbabilityMeasure D] [IsProbabilityMeasure Dtilde]
    {β : EuclideanSpace ℝ (Fin p) → ℝ} {B : ℝ}
    {F : Set (EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin d))}
    (hn : 0 < n) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hΩ : 0 ≤ omegaBound S C) (hB : 0 ≤ B)
    (hβ_meas : Measurable β) (hβ_bdd : ∀ x, β x ∈ Icc 0 B)
    (hsep : HasCountablePointwiseDense (inducedCostClass wStar U F))
    (hmeas : ∀ f ∈ F, Measurable (inducedCostFn wStar U f))
    (hbdd : ∀ f ∈ F, ∀ z, |inducedCostFn wStar U f z| ≤ omegaBound S C) (hunbiased : ∀ f ∈ F,
      ∫ z, β z.1 * inducedCostFn wStar U f z ∂Dtilde = populationCostRisk wStar U D f) :
    1 - δ ≤ ((Measure.pi fun _ : Fin n ↦ D).prod (Measure.pi fun _ : Fin n ↦ Dtilde)).real
      {pair : (Fin n → EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin d)) ×
          (Fin n → EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin d)) |
        ∀ f ∈ F,
          |empiricalCostRisk wStar U pair.1 f - reweightedEmpiricalCostRisk wStar U β pair.2 f| ≤
            2 * absPopulationRademacherComplexity (Fin n) D (inducedCostClass wStar U F) +
            2 * absPopulationRademacherComplexity (Fin n) Dtilde
              ((fun g z ↦ β z.1 * g z) '' inducedCostClass wStar U F) +
            √(2 * Real.log (2 / δ)) * omegaBound S C * √((B ^ 2 + 1) / (n : ℝ))} := by
  let Ω := omegaBound S C
  obtain ⟨𝒢₁0, 𝒢₂0, hpt_le, hsym₁, hsym₂, hrad₁_nn, hrad₂_nn, hdisc_bdd, hsub_sum⟩ :=
    exists_countable_reweighted_discrepancy D Dtilde hn hΩ hB hβ_meas hβ_bdd hsep hmeas hbdd
      hunbiased
  let t₀ : ℝ := √(2 * Real.log (2 / δ)) * Ω * √((B ^ 2 + 1) / (n : ℝ))
  have hlog2_nn : 0 ≤ Real.log (2 / δ) := Real.log_nonneg ((one_le_div hδ).mpr (by linarith))
  refine measureReal_ge_one_sub_of_omega hδ hΩ (t := t₀)
    (W := fun pair ↦ (empiricalSupDiscrepancy D 𝒢₁0 pair.1 -
        ∫ y, empiricalSupDiscrepancy D 𝒢₁0 y ∂Measure.pi (fun _ : Fin n ↦ D)) +
      (empiricalSupDiscrepancy Dtilde 𝒢₂0 pair.2 -
        ∫ y, empiricalSupDiscrepancy Dtilde 𝒢₂0 y ∂Measure.pi (fun _ : Fin n ↦ Dtilde)))
    (fun hΩ0 pair f hf ↦ ?_) (fun pair hbad f hf ↦ ?_) (fun hΩ_pos ↦ ?_)
  · have h1 := (hpt_le pair f hf).trans
      ((hdisc_bdd pair).trans (by nlinarith : 2 * Ω + 2 * (B * Ω) ≤ 0))
    have h3 : 0 ≤ √(2 * Real.log (2 / δ)) * Ω * √((B ^ 2 + 1) / (n : ℝ)) := by positivity
    linarith
  · have hpt := hpt_le pair f hf; linarith
  · exact (hsub_sum.measure_ge_le (by positivity)).trans
      ((exp_neg_reweighted_tail_eq hn hδ hδ1 hΩ_pos hB).trans_le (by linarith : δ / 2 ≤ δ))

private noncomputable abbrev e0Fin1 : Vec 1 := EuclideanSpace.single 0 (1 : ℝ)
private lemma norm_e0Fin1 : ‖e0Fin1‖ = 1 := by simp [e0Fin1]
private lemma inner_e0Fin1_self : ⟪e0Fin1, e0Fin1⟫ = 1 := by
  rw [real_inner_self_eq_norm_sq, norm_e0Fin1, one_pow]
private lemma fin1_eq_inner_smul (w : Vec 1) : w = ⟪e0Fin1, w⟫ • e0Fin1 := by
  ext i; rw [Fin.eq_zero i]; simp [e0Fin1, EuclideanSpace.inner_single_left]
private lemma inner_e0Fin1_smul (r : ℝ) : ⟪e0Fin1, r • e0Fin1⟫ = r := by
  rw [real_inner_smul_right, inner_e0Fin1_self, mul_one]
private lemma norm_smul_e0Fin1 (r : ℝ) : ‖r • e0Fin1‖ = |r| := by
  rw [norm_smul, Real.norm_eq_abs, norm_e0Fin1, mul_one]

private lemma mem_closedBall_fin1_iff {r : ℝ} {w : Vec 1} :
    w ∈ Metric.closedBall (0 : Vec 1) r ↔ |⟪e0Fin1, w⟫| ≤ r := by
  rw [mem_closedBall_zero_iff]; conv_lhs => rw [fin1_eq_inner_smul w, norm_smul_e0Fin1]

private lemma omegaBound_closedBall_fin1_eq {r : ℝ} (hr : 0 ≤ r) :
    omegaBound (Metric.closedBall (0 : Vec 1) r) {e0Fin1} = r := by
  rw [omegaBound_def, image_singleton, csSup_singleton]
  refine IsGreatest.csSup_eq ⟨⟨r • e0Fin1, ?_, inner_e0Fin1_smul r⟩, ?_⟩
  · rw [mem_closedBall_fin1_iff, inner_e0Fin1_smul, abs_of_nonneg hr]
  · rintro _ ⟨w, hw, rfl⟩; exact (le_abs_self _).trans (mem_closedBall_fin1_iff.mp hw)

private lemma optimalOracle_closedBall_mem {r : ℝ} (hr : 0 ≤ r) (c : Vec 1) :
    optimalOracle (Metric.closedBall (0 : Vec 1) r) (0 : Vec 1 → Vec 1 → (Fin 1 → ℝ)) c ∅ ∈
      Metric.closedBall (0 : Vec 1) r ∧
    ∀ w ∈ Metric.closedBall (0 : Vec 1) r, ⟪c, optimalOracle (Metric.closedBall (0 : Vec 1) r)
        (0 : Vec 1 → Vec 1 → (Fin 1 → ℝ)) c ∅⟫ ≤ ⟪c, w⟫ := by
  have hmem := optimalOracle_mem_optimalSolutionSet (S := Metric.closedBall (0 : Vec 1) r)
    (h := (0 : Vec 1 → Vec 1 → (Fin 1 → ℝ))) (U := ∅) c
    (by rw [robustFeasibleSet_empty]; exact Metric.nonempty_closedBall.mpr hr)
    (by rw [robustFeasibleSet_empty]; exact isCompact_closedBall 0 r)
  rwa [mem_optimalSolutionSet_iff, robustFeasibleSet_empty] at hmem

private lemma optimalOracle_closedBall_e0Fin1 {r : ℝ} (hr : 0 ≤ r) :
    optimalOracle (Metric.closedBall (0 : Vec 1) r) (0 : Vec 1 → Vec 1 → (Fin 1 → ℝ)) e0Fin1 ∅ =
      (-r) • e0Fin1 := by
  obtain ⟨hmem, hopt⟩ := optimalOracle_closedBall_mem hr e0Fin1
  have hlow := (abs_le.mp (mem_closedBall_fin1_iff.mp hmem)).1
  have hhigh := (hopt ((-r) • e0Fin1) (by
    rw [mem_closedBall_fin1_iff, inner_e0Fin1_smul, abs_neg, abs_of_nonneg hr])).trans_eq
    (inner_e0Fin1_smul (-r))
  rw [fin1_eq_inner_smul (optimalOracle _ _ _ _), le_antisymm hhigh hlow]

private lemma optimalOracle_closedBall_neg_e0Fin1 {r : ℝ} (hr : 0 ≤ r) :
    optimalOracle (Metric.closedBall (0 : Vec 1) r)
      (0 : Vec 1 → Vec 1 → (Fin 1 → ℝ)) (-e0Fin1) ∅ = r • e0Fin1 := by
  obtain ⟨hmem, hopt⟩ := optimalOracle_closedBall_mem hr (-e0Fin1)
  have hhigh := (abs_le.mp (mem_closedBall_fin1_iff.mp hmem)).2
  have h1 := hopt (r • e0Fin1)
    (by rw [mem_closedBall_fin1_iff, inner_e0Fin1_smul, abs_of_nonneg hr])
  rw [inner_neg_left, inner_neg_left, inner_e0Fin1_smul] at h1
  rw [fin1_eq_inner_smul (optimalOracle _ _ _ _), le_antisymm hhigh (by linarith)]

/-- Counterexample showing that a uniform-over-$\mathcal{F}$ empirical-vs-reweighted risk bound
without hypothesis class complexity control fails for the unrestricted class $\mathcal{F} =
\mathrm{Set.univ}$: on $p = d = m = l = 1$ with $S = \overline{B}(0, 1)$, $\mathcal{C} = \{e_0\}$,
$\Omega_S(\mathcal{C}) = 1$, $B = 1$, $\beta \equiv 1$, $\mathcal{D} = \delta_{(0, e_0)}$, and
$\tilde{\mathcal{D}} = \delta_{(e_0, e_0)}$, for every $n \ge 1$ and every sample pair supported on
$(\mathcal{D}^n, \tilde{\mathcal{D}}^n)$ there exists $f \in \mathcal{F}$ with
$|\hat{\mathcal{R}}_{\mathcal{D}}^n(f) - \hat{\mathcal{R}}_{\beta\tilde{\mathcal{D}}}^n(f)| = 2$. -/
theorem counterexample_lem_kmm_uniform_unrestricted :
    let S : Set (EuclideanSpace ℝ (Fin 1)) := Metric.closedBall 0 1
    let C : Set (EuclideanSpace ℝ (Fin 1)) := {EuclideanSpace.single 0 (1 : ℝ)}
    let h : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → (Fin 1 → ℝ) := 0
    let U : EuclideanSpace ℝ (Fin 1) → Set (EuclideanSpace ℝ (Fin 1)) := fun _ ↦ ∅
    let wStar := optimalOracle S h
    let β : EuclideanSpace ℝ (Fin 1) → ℝ := fun _ ↦ 1
    let D : Measure (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) :=
      Measure.dirac (0, EuclideanSpace.single 0 (1 : ℝ))
    let Dtilde : Measure (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) :=
      Measure.dirac (EuclideanSpace.single 0 (1 : ℝ), EuclideanSpace.single 0 (1 : ℝ))
    let F : Set (EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1)) := univ
    IsCompact S ∧ Convex ℝ S ∧ (interior S).Nonempty ∧ IsValidOracle S h wStar ∧
      IsProbabilityMeasure D ∧ IsProbabilityMeasure Dtilde ∧ omegaBound S C = 1 ∧
      (∀ x, β x ∈ Icc (0 : ℝ) 1) ∧
      ∀ (n : ℕ), 0 < n → ∀ (pair : (Fin n → EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) ×
            (Fin n → EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1))),
          (∀ i : Fin n, pair.1 i = (0, EuclideanSpace.single 0 (1 : ℝ))) →
          (∀ i : Fin n,
            pair.2 i = (EuclideanSpace.single 0 (1 : ℝ), EuclideanSpace.single 0 (1 : ℝ))) →
          ∃ f ∈ F, |empiricalCostRisk wStar U pair.1 f -
              reweightedEmpiricalCostRisk wStar U β pair.2 f| = 2 := by
  dsimp only
  have hΩ : omegaBound (Metric.closedBall (0 : Vec 1) 1) {e0Fin1} = 1 :=
    omegaBound_closedBall_fin1_eq zero_le_one
  refine ⟨isCompact_closedBall 0 1, convex_closedBall 0 1,
    ⟨0, Metric.isOpen_ball.subset_interior_iff.mpr Metric.ball_subset_closedBall
      (Metric.mem_ball_self zero_lt_one)⟩,
    isValidOracle_optimalOracle _ _, inferInstance, inferInstance, hΩ,
    fun _ ↦ ⟨zero_le_one, le_rfl⟩, fun n hn pair hp1 hp2 ↦ ?_⟩
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  let wStar := optimalOracle (Metric.closedBall (0 : Vec 1) 1) (0 : Vec 1 → Vec 1 → (Fin 1 → ℝ))
  let f : Vec 1 → Vec 1 := fun x ↦ (1 - 2 * ‖x‖) • e0Fin1
  refine ⟨f, mem_univ f, ?_⟩
  have hf0 : f 0 = e0Fin1 := by simp [f]
  have hfe0 : f e0Fin1 = -e0Fin1 := by
    dsimp [f]; rw [norm_e0Fin1, show (1 : ℝ) - 2 * 1 = -1 by ring, neg_one_smul]
  have h1 : empiricalCostRisk wStar (fun _ ↦ ∅) pair.1 f = -1 := by
    rw [empiricalCostRisk_def, empiricalExpectation_def, Fintype.card_fin]
    have hterm : ∀ i : Fin n, inducedCostFn wStar (fun _ ↦ ∅) f (pair.1 i) = -1 := fun i ↦ by
      rw [hp1 i, inducedCostFn_apply, hf0]; dsimp only [wStar]
      rw [optimalOracle_closedBall_e0Fin1 zero_le_one, inner_e0Fin1_smul]
    simp_rw [hterm, Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
      inv_mul_cancel_left₀ hn_pos.ne']
  have h2 : reweightedEmpiricalCostRisk wStar (fun _ ↦ ∅) (fun _ ↦ 1) pair.2 f = 1 := by
    rw [reweightedEmpiricalCostRisk_def, empiricalExpectation_def, Fintype.card_fin]
    have hterm : ∀ i : Fin n, (1 : ℝ) * inducedCostFn wStar (fun _ ↦ ∅) f (pair.2 i) = 1 :=
      fun i ↦ by
        rw [one_mul, hp2 i, inducedCostFn_apply, hfe0]; dsimp only [wStar]
        rw [optimalOracle_closedBall_neg_e0Fin1 zero_le_one, inner_e0Fin1_smul]
    simp_rw [hterm, Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
      inv_mul_cancel_left₀ hn_pos.ne']
  rw [h1, h2]; norm_num

/-! ### 3. Generalization Bounds for Importance-Reweighted Truncated Empirical Risk -/

private lemma measureReal_add_subgaussian_tail_le {Ω_sp : Type*} [MeasurableSpace Ω_sp]
    {μ : Measure Ω_sp} [IsProbabilityMeasure μ] {n : ℕ} (hn : 0 < n)
    {δ Ω B : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hΩ : 0 < Ω) (hB : 0 ≤ B) {W₁ W₂ : Ω_sp → ℝ}
    (hW₁ : HasSubgaussianMGF W₁ (Ω.toNNReal ^ 2 / (4 * (n : ℝ≥0))) μ) (hW₂ : HasSubgaussianMGF W₂
      (Ω.toNNReal ^ 2 / (n : ℝ≥0) + (B * Ω).toNNReal ^ 2 / (n : ℝ≥0)) μ) :
    μ.real {ω | Ω * (√(Real.log (1 / δ) / (2 * (n : ℝ))) +
        (1 + √(2 * Real.log (2 / δ))) * √((B ^ 2 + 1) / (n : ℝ))) ≤ W₁ ω + W₂ ω} ≤ δ := by
  let c₁ : ℝ≥0 := Ω.toNNReal ^ 2 / (4 * (n : ℝ≥0))
  let c₂ : ℝ≥0 := Ω.toNNReal ^ 2 / (n : ℝ≥0) + (B * Ω).toNNReal ^ 2 / (n : ℝ≥0)
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hc₁_coe : (c₁ : ℝ) = (Ω / (2 * √(n : ℝ))) ^ 2 := by
    change (((Ω.toNNReal ^ 2 / (4 * (n : ℝ≥0))) : ℝ≥0) : ℝ) = _
    push_cast; rw [Real.coe_toNNReal _ hΩ.le, div_pow, mul_pow, Real.sq_sqrt hn_pos.le]; ring
  have hc₂_coe : (c₂ : ℝ) = (Ω * √((B ^ 2 + 1) / (n : ℝ))) ^ 2 := by
    change (((Ω.toNNReal ^ 2 / (n : ℝ≥0) + (B * Ω).toNNReal ^ 2 / (n : ℝ≥0)) : ℝ≥0) : ℝ) = _
    rw [var_proxy_reweighted_coe hΩ.le hB, mul_pow,
      Real.sq_sqrt (div_nonneg (by positivity) hn_pos.le)]; ring
  have hc₁_sqrt : (c₁.sqrt : ℝ) = Ω / (2 * √(n : ℝ)) := by
    push_cast; rw [hc₁_coe, Real.sqrt_sq (by positivity)]
  have hc₂_sqrt : (c₂.sqrt : ℝ) = Ω * √((B ^ 2 + 1) / (n : ℝ)) := by
    push_cast; rw [hc₂_coe, Real.sqrt_sq (by positivity)]
  let s : ℝ := (c₁.sqrt : ℝ) + (c₂.sqrt : ℝ)
  have hs_pos : 0 < s := by dsimp [s]; rw [hc₁_sqrt, hc₂_sqrt]; positivity
  let t₀ : ℝ := √(2 * Real.log (1 / δ)) * s
  have hlog1_nn : 0 ≤ Real.log (1 / δ) := Real.log_nonneg ((one_le_div hδ).mpr hδ1)
  have ht₀_nn : 0 ≤ t₀ := mul_nonneg (Real.sqrt_nonneg _) hs_pos.le
  have ht₀_le : t₀ ≤ Ω * (√(Real.log (1 / δ) / (2 * (n : ℝ))) +
      (1 + √(2 * Real.log (2 / δ))) * √((B ^ 2 + 1) / (n : ℝ))) := by
    dsimp [t₀, s]; rw [hc₁_sqrt, hc₂_sqrt, mul_add]
    have hterm1 : √(2 * Real.log (1 / δ)) * (Ω / (2 * √(n : ℝ))) =
        Ω * √(Real.log (1 / δ) / (2 * (n : ℝ))) := by
      have hdiv : Real.log (1 / δ) / (2 * (n : ℝ)) =
          (2 * Real.log (1 / δ)) / (2 * √(n : ℝ)) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt hn_pos.le]; have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'; field_simp
      rw [hdiv, Real.sqrt_div (by positivity), Real.sqrt_sq (by positivity)]; ring
    have hlog_le : Real.log (1 / δ) ≤ Real.log (2 / δ) :=
      Real.log_le_log (div_pos zero_lt_one hδ) (div_le_div_of_nonneg_right one_le_two hδ.le)
    have hsqrt_le : √(2 * Real.log (1 / δ)) ≤ 1 + √(2 * Real.log (2 / δ)) := by
      linarith [Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hlog_le zero_le_two)]
    have hterm2 : √(2 * Real.log (1 / δ)) * (Ω * √((B ^ 2 + 1) / (n : ℝ))) ≤
        Ω * ((1 + √(2 * Real.log (2 / δ))) * √((B ^ 2 + 1) / (n : ℝ))) := by
      calc √(2 * Real.log (1 / δ)) * (Ω * √((B ^ 2 + 1) / (n : ℝ)))
          = Ω * (√(2 * Real.log (1 / δ)) * √((B ^ 2 + 1) / (n : ℝ))) := by ring
        _ ≤ Ω * ((1 + √(2 * Real.log (2 / δ))) * √((B ^ 2 + 1) / (n : ℝ))) := by gcongr
    linarith
  have hsub : {ω | Ω * (√(Real.log (1 / δ) / (2 * (n : ℝ))) +
        (1 + √(2 * Real.log (2 / δ))) * √((B ^ 2 + 1) / (n : ℝ))) ≤ W₁ ω + W₂ ω} ⊆
      {ω | t₀ ≤ W₁ ω + W₂ ω} := fun _ hω ↦ ht₀_le.trans hω
  have htail := (hW₁.add hW₂).measure_ge_le ht₀_nn
  have hexp : Real.exp (-t₀ ^ 2 / (2 * (((c₁.sqrt + c₂.sqrt) ^ 2 : ℝ≥0) : ℝ))) = δ := by
    rw [show (((c₁.sqrt + c₂.sqrt) ^ 2 : ℝ≥0) : ℝ) = s ^ 2 by rw [NNReal.coe_pow, NNReal.coe_add]]
    have hs_ne : s ≠ 0 := hs_pos.ne'
    have harg : -t₀ ^ 2 / (2 * s ^ 2) = -Real.log (1 / δ) := by
      dsimp [t₀]; rw [mul_pow, Real.sq_sqrt (by positivity)]; field_simp
    rw [harg, Real.exp_neg, Real.exp_log (div_pos zero_lt_one hδ), inv_div, div_one]
  exact ((measureReal_mono hsub).trans htail).trans_eq hexp

private lemma measureReal_add_subgaussian_le_ge_one_sub {Ω_sp : Type*} [MeasurableSpace Ω_sp]
    {μ : Measure Ω_sp} [IsProbabilityMeasure μ] {n : ℕ} (hn : 0 < n)
    {δ Ω B : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hΩ : 0 ≤ Ω) (hB : 0 ≤ B)
    {W₁ W₂ : Ω_sp → ℝ} {A : Set Ω_sp} (h0 : Ω = 0 → ∀ ω, ω ∈ A)
    (hpos : ∀ ω, W₁ ω + W₂ ω < Ω * (√(Real.log (1 / δ) / (2 * (n : ℝ))) +
        (1 + √(2 * Real.log (2 / δ))) * √((B ^ 2 + 1) / (n : ℝ))) → ω ∈ A)
    (hW₁ : HasSubgaussianMGF W₁ (Ω.toNNReal ^ 2 / (4 * (n : ℝ≥0))) μ) (hW₂ : HasSubgaussianMGF W₂
      (Ω.toNNReal ^ 2 / (n : ℝ≥0) + (B * Ω).toNNReal ^ 2 / (n : ℝ≥0)) μ) :
    1 - δ ≤ μ.real A :=
  measureReal_ge_one_sub_of_omega hδ hΩ h0 hpos fun hΩ_pos ↦
    measureReal_add_subgaussian_tail_le hn hδ hδ1 hΩ_pos hB hW₁ hW₂

/-- Pointwise importance-reweighted truncated cost generalization bound: if $\mathcal{F}$ satisfies
the hypotheses of the Rademacher cost generalization theorem and $f \in \mathcal{F}$ satisfies the
covariate-shift unbiasedness identity under $\beta(\mathbf{x}) \in [0, B]$, then with probability
at least $1 - \delta$ over independent $n$-samples from $\mathcal{D}$ and $\tilde{\mathcal{D}}$,
$\mathcal{R}_{\mathcal{D}}(f) \le \hat{\mathcal{R}}_{\beta\tilde{\mathcal{D}}}^n(f) +
2\mathfrak{R}_{\mathrm{cost}}^n(\mathcal{F}) +
\Omega_S(\mathcal{C})\left(\sqrt{\frac{\log(1/\delta)}{2n}} +
(1 + \sqrt{2 \log(2/\delta)})\sqrt{\frac{B^2 + 1}{n}}\right)$. -/
theorem reweighted_cost_generalization_bound_pointwise {p d m n : ℕ}
    {S C : Set (EuclideanSpace ℝ (Fin d))}
    {wStar : EuclideanSpace ℝ (Fin d) → Set (EuclideanSpace ℝ (Fin m)) → EuclideanSpace ℝ (Fin d)}
    {U : EuclideanSpace ℝ (Fin p) → Set (EuclideanSpace ℝ (Fin m))}
    {D Dtilde : Measure (EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin d))}
    [IsProbabilityMeasure D] [IsProbabilityMeasure Dtilde]
    {β : EuclideanSpace ℝ (Fin p) → ℝ} {B : ℝ}
    {F : Set (EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin d))}
    {f : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin d)}
    (hn : 0 < n) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hΩ : 0 ≤ omegaBound S C) (hB : 0 ≤ B)
    (hβ_meas : Measurable β) (hβ_bdd : ∀ x, β x ∈ Icc 0 B)
    (hsep : HasCountablePointwiseDense (inducedCostClass wStar U F))
    (hmeas : ∀ f' ∈ F, Measurable (inducedCostFn wStar U f'))
    (hbdd : ∀ f' ∈ F, ∀ z, inducedCostFn wStar U f' z ∈ Icc 0 (omegaBound S C)) (hf : f ∈ F)
    (hunbiased : ∫ z, β z.1 * inducedCostFn wStar U f z ∂Dtilde = populationCostRisk wStar U D f) :
    1 - δ ≤ ((Measure.pi fun _ : Fin n ↦ D).prod (Measure.pi fun _ : Fin n ↦ Dtilde)).real
      {pair : (Fin n → EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin d)) ×
          (Fin n → EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin d)) |
        populationCostRisk wStar U D f ≤ reweightedEmpiricalCostRisk wStar U β pair.2 f +
            2 * costRademacherComplexity wStar U n D F +
            omegaBound S C * (√(Real.log (1 / δ) / (2 * (n : ℝ))) +
                (1 + √(2 * Real.log (2 / δ))) * √((B ^ 2 + 1) / (n : ℝ)))} := by
  obtain ⟨𝒢₀, hpt_exc, hsym, hrad_nn, habs_exc, hW₁_Pn⟩ :=
    exists_countable_neg_cost_excess D hn hΩ hsep hmeas hbdd
  have hf_abs : ∀ z, |inducedCostFn wStar U f z| ≤ omegaBound S C := fun z ↦
    abs_le.mpr ⟨by linarith [(hbdd f hf z).1, hΩ], (hbdd f hf z).2⟩
  refine measureReal_add_subgaussian_le_ge_one_sub hn hδ hδ1 hΩ hB
    (fun hΩ0 pair ↦ ?_) (fun pair hbad ↦ ?_)
    (hasSubgaussianMGF_comp_fst (Measure.pi fun _ : Fin n ↦ Dtilde) hW₁_Pn)
    (hasSubgaussianMGF_empirical_sub_reweighted D Dtilde hn hΩ hB hβ_meas hβ_bdd (hmeas f hf)
      hf_abs hunbiased)
  · change populationCostRisk wStar U D f ≤ _
    have hf0 : ∀ z, inducedCostFn wStar U f z = 0 := fun z ↦
      le_antisymm ((hbdd f hf z).2.trans hΩ0.le) (hbdd f hf z).1
    have hp0 : populationCostRisk wStar U D f = 0 := by
      rw [populationCostRisk_def]; simp_rw [hf0]; simp
    have hr0 : reweightedEmpiricalCostRisk wStar U β pair.2 f = 0 := by
      rw [reweightedEmpiricalCostRisk_def, empiricalExpectation_def]; simp_rw [hf0]; simp
    rw [hp0, hr0]; positivity
  · change populationCostRisk wStar U D f ≤ _; have hpt := hpt_exc pair.1 f hf; linarith

/-- Uniform-over-$\mathcal{F}$ importance-reweighted truncated cost generalization bound: if
$\mathcal{F}$ is pointwise separable, its induced cost functions take values in
$[0, \Omega_S(\mathcal{C})]$, and the covariate-shift unbiasedness identity holds for all
$f \in \mathcal{F}$ with $\beta(\mathbf{x}) \in [0, B]$, then with probability at least
$1 - \delta$ over independent $n$-samples from $\mathcal{D}$ and $\tilde{\mathcal{D}}$, every
$f \in \mathcal{F}$ satisfies
$\mathcal{R}_{\mathcal{D}}(f) \le \hat{\mathcal{R}}_{\beta\tilde{\mathcal{D}}}^n(f) +
2\mathfrak{R}_{\mathrm{cost}}^n(\mathcal{F}) +
2\bar{\mathfrak{R}}_n(\mathcal{G}_1; \mathcal{D}) +
2\bar{\mathfrak{R}}_n(\mathcal{G}_2; \tilde{\mathcal{D}}) +
\Omega_S(\mathcal{C})\left(\sqrt{\frac{\log(1/\delta)}{2n}} +
(1 + \sqrt{2 \log(2/\delta)})\sqrt{\frac{B^2 + 1}{n}}\right)$. -/
theorem reweighted_cost_generalization_bound_uniform {p d m n : ℕ}
    {S C : Set (EuclideanSpace ℝ (Fin d))}
    {wStar : EuclideanSpace ℝ (Fin d) → Set (EuclideanSpace ℝ (Fin m)) → EuclideanSpace ℝ (Fin d)}
    {U : EuclideanSpace ℝ (Fin p) → Set (EuclideanSpace ℝ (Fin m))}
    {D Dtilde : Measure (EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin d))}
    [IsProbabilityMeasure D] [IsProbabilityMeasure Dtilde]
    {β : EuclideanSpace ℝ (Fin p) → ℝ} {B : ℝ}
    {F : Set (EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin d))}
    (hn : 0 < n) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hΩ : 0 ≤ omegaBound S C) (hB : 0 ≤ B)
    (hβ_meas : Measurable β) (hβ_bdd : ∀ x, β x ∈ Icc 0 B)
    (hsep : HasCountablePointwiseDense (inducedCostClass wStar U F))
    (hmeas : ∀ f ∈ F, Measurable (inducedCostFn wStar U f))
    (hbdd : ∀ f ∈ F, ∀ z, inducedCostFn wStar U f z ∈ Icc 0 (omegaBound S C)) (hunbiased : ∀ f ∈ F,
      ∫ z, β z.1 * inducedCostFn wStar U f z ∂Dtilde = populationCostRisk wStar U D f) :
    1 - δ ≤ ((Measure.pi fun _ : Fin n ↦ D).prod (Measure.pi fun _ : Fin n ↦ Dtilde)).real
      {pair : (Fin n → EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin d)) ×
          (Fin n → EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin d)) |
        ∀ f ∈ F, populationCostRisk wStar U D f ≤ reweightedEmpiricalCostRisk wStar U β pair.2 f +
              2 * costRademacherComplexity wStar U n D F +
              2 * absPopulationRademacherComplexity (Fin n) D (inducedCostClass wStar U F) +
              2 * absPopulationRademacherComplexity (Fin n) Dtilde
                ((fun g z ↦ β z.1 * g z) '' inducedCostClass wStar U F) +
              omegaBound S C * (√(Real.log (1 / δ) / (2 * (n : ℝ))) +
                  (1 + √(2 * Real.log (2 / δ))) * √((B ^ 2 + 1) / (n : ℝ)))} := by
  have hbdd_abs : ∀ f ∈ F, ∀ z, |inducedCostFn wStar U f z| ≤ omegaBound S C := fun f hf z ↦
    abs_le.mpr ⟨by linarith [(hbdd f hf z).1, hΩ], (hbdd f hf z).2⟩
  obtain ⟨𝒢₀, hpt_exc, hsym₀, hrad₀_nn, habs_exc, hW₁_Pn⟩ :=
    exists_countable_neg_cost_excess D hn hΩ hsep hmeas hbdd
  obtain ⟨𝒢₁0, 𝒢₂0, hpt_disc, hsym₁, hsym₂, hrad₁_nn, hrad₂_nn, hdisc_bdd, hW₂⟩ :=
    exists_countable_reweighted_discrepancy D Dtilde hn hΩ hB hβ_meas hβ_bdd hsep hmeas hbdd_abs
      hunbiased
  refine measureReal_add_subgaussian_le_ge_one_sub hn hδ hδ1 hΩ hB
    (fun hΩ0 pair f hf ↦ ?_) (fun pair hbad f hf ↦ ?_)
    (hasSubgaussianMGF_comp_fst (Measure.pi fun _ : Fin n ↦ Dtilde) hW₁_Pn) hW₂
  · have h1 := (hpt_exc pair.1 f hf).trans ((le_abs_self _).trans ((habs_exc pair.1).trans hΩ0.le))
    have h2 := (le_abs_self _).trans ((hpt_disc pair f hf).trans
      ((hdisc_bdd pair).trans (by nlinarith : 2 * omegaBound S C + 2 * (B * omegaBound S C) ≤ 0)))
    have h3 : 0 ≤ omegaBound S C * (√(Real.log (1 / δ) / (2 * (n : ℝ))) +
        (1 + √(2 * Real.log (2 / δ))) * √((B ^ 2 + 1) / (n : ℝ))) := by positivity
    linarith
  · linarith [hpt_exc pair.1 f hf, (le_abs_self _).trans (hpt_disc pair f hf)]

end Papers.arxiv_2505_22881
