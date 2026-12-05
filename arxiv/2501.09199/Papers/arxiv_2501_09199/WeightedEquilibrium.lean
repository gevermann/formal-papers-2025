module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrei Martinez-Finkelshtein, Evgenii A.
   Rakhmanov, "Weighted equilibrium and the flow of derivatives of polynomials",
   arXiv:2501.09199, https://arxiv.org/abs/2501.09199. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2501_09199.WeightedEnergy

import Mathlib.Topology.Instances.EReal.Lemmas

/-!
# Weighted Equilibrium Measure, Uniqueness, and Frostman Variational Inequalities

Formalization of the weighted logarithmic equilibrium problem on `Δ = [-1, 1]` from Section 2 of
Martínez-Finkelshtein and Rakhmanov (2025), *"Weighted equilibrium and the flow of derivatives of
polynomials"*, `arXiv:2501.09199`: existence and uniqueness of `weightedEquilibriumMeasure τ φ`,
the equilibrium constant `eqConstant τ φ`, and Frostman's variational inequalities
(`\eqref{eqCondition}` quasi-everywhere on `Δ` and on `supp(λ)`).

## Main declarations

* `Papers.arxiv_2501_09199.weightedEquilibriumMeasure`,
  `Papers.arxiv_2501_09199.isMassSupported_weightedEquilibriumMeasure`,
  `Papers.arxiv_2501_09199.hasFiniteLogEnergyOnIcc_weightedEquilibriumMeasure`,
  `Papers.arxiv_2501_09199.weightedEquilibriumMeasure_isMin`,
  `Papers.arxiv_2501_09199.weightedEquilibriumMeasure_eq_of_isMin`:
  unique weighted equilibrium measure on `deltaSet`.
* `Papers.arxiv_2501_09199.eqConstant`,
  `Papers.arxiv_2501_09199.weightedEquilibrium_le_integral_of_finiteEnergy`,
  `Papers.arxiv_2501_09199.lowerSemicontinuousOn_extLogPotential_add_field`,
  `Papers.arxiv_2501_09199.exists_compact_seq_zeroCap_le_weightedEquilibrium`,
  `Papers.arxiv_2501_09199.qe_eqConstant_le_extLogPotential_add_field`,
  `Papers.arxiv_2501_09199.extLogPotential_weightedEquilibrium_add_field_le_on_support`:
  Frostman variational inequalities on `Δ` and `supp(λ)`.

## Source correspondence

Supports Section 2 (`main.tex:219-237`) of `main.tex` under
standard Lean axioms.

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory Metric ProbabilityTheory Set TauCeti Topology
open scoped BigOperators BoundedContinuousFunction ENNReal NNReal Real

namespace Papers.arxiv_2501_09199

/-! ### Part 1: Existence and uniqueness of `weightedEquilibriumMeasure` -/

private lemma exists_weightedEquilibrium_minimizer {τ : ℝ} (hτ : 0 < τ) {φ : ℝ → EReal}
    (hφ : IsAdmissibleField φ) :
    ∃ eqm : Measure ℝ, IsMassSupported τ eqm deltaSet ∧ HasFiniteLogEnergyOnIcc eqm ∧
      weightedEnergy φ eqm < ⊤ ∧
      ∀ μ : Measure ℝ, IsMassSupported τ μ deltaSet →
        weightedEnergy φ eqm ≤ weightedEnergy φ μ := by
  obtain ⟨σ, hσ_supp, _, hσ_lt⟩ := exists_isMassSupported_weightedEnergy_lt_top hτ.le hφ
  obtain ⟨M, hM, hc₀, _⟩ := exists_neg_le_of_isAdmissibleField hφ
  let S : Set EReal := {E : EReal | ∃ μ : Measure ℝ, IsMassSupported τ μ deltaSet ∧
    E = weightedEnergy φ μ}
  let E₀ : EReal := sInf S
  have hE₀_lt_top : E₀ < ⊤ :=
    (sInf_le (show weightedEnergy φ σ ∈ S from ⟨σ, hσ_supp, rfl⟩)).trans_lt hσ_lt
  have h_lb : ∀ μ : Measure ℝ, IsMassSupported τ μ deltaSet →
      -((τ ^ 2 * Real.log 2 + 2 * M * τ : ℝ) : EReal) ≤ weightedEnergy φ μ := fun μ hμ ↦
    neg_le_weightedEnergy_of_isMassSupported hM hφ hc₀ hμ
  have hE₀_bot : ⊥ < E₀ := lt_of_lt_of_le (EReal.bot_lt_coe _) (le_sInf fun E hE ↦ by
    rcases hE with ⟨μ, hμ, rfl⟩; exact h_lb μ hμ)
  let e₀ : ℝ := E₀.toReal
  have he₀ : E₀ = (e₀ : EReal) := (EReal.coe_toReal hE₀_lt_top.ne hE₀_bot.ne').symm
  have hex_seq : ∀ n : ℕ, ∃ μ : Measure ℝ, IsMassSupported τ μ deltaSet ∧
      weightedEnergy φ μ ≤ ((e₀ + ((n : ℝ) + 1)⁻¹ : ℝ) : EReal) := fun n ↦ by
    have hlt : E₀ < ((e₀ + ((n : ℝ) + 1)⁻¹ : ℝ) : EReal) := by
      rw [he₀, EReal.coe_lt_coe_iff]; linarith [show (0 : ℝ) < ((n : ℝ) + 1)⁻¹ by positivity]
    obtain ⟨E, ⟨μ, hμ, rfl⟩, hE_lt⟩ := sInf_lt_iff.1 hlt
    exact ⟨μ, hμ, hE_lt.le⟩
  choose μs hμs_supp hμs_bd using hex_seq
  obtain ⟨s, eqm, hs, heqm_supp, htend⟩ :=
    exists_subseq_tendsto_isMassSupported hμs_supp tendsto_const_nhds hτ.le
  obtain ⟨_, _, _, heqm_compl⟩ := (isMassSupported_iff τ eqm deltaSet).1 heqm_supp
  have : IsFiniteMeasure eqm := heqm_supp.isFiniteMeasure
  have : ∀ n : ℕ, IsFiniteMeasure (μs (s n)) := fun n ↦ (hμs_supp (s n)).isFiniteMeasure
  have heqm_le_m : ∀ m : ℕ, weightedEnergy φ eqm ≤ ((e₀ + ((m : ℝ) + 1)⁻¹ : ℝ) : EReal) :=
    fun m ↦ by
      refine weightedEnergy_le_of_tendsto_of_eventually_le hφ
        (Eventually.of_forall fun n ↦ ((isMassSupported_iff τ _ deltaSet).1
          (hμs_supp (s n))).2.2.2) heqm_compl htend ?_
      filter_upwards [eventually_ge_atTop m] with n hmn
      refine (hμs_bd (s n)).trans (EReal.coe_le_coe_iff.2 ?_)
      have hm_le : m ≤ s n := hmn.trans (hs.id_le n)
      gcongr
  have heqm_le_E₀ : weightedEnergy φ eqm ≤ E₀ := by
    rw [he₀]
    by_contra hlt; push Not at hlt
    rcases eq_or_ne (weightedEnergy φ eqm) ⊤ with htop | hntop
    · have h1 := heqm_le_m 0
      rw [htop, top_le_iff] at h1
      exact EReal.coe_ne_top _ h1
    · have hbot := (lt_of_lt_of_le (EReal.bot_lt_coe _) (h_lb eqm heqm_supp)).ne'
      set v := (weightedEnergy φ eqm).toReal
      have hv : weightedEnergy φ eqm = (v : EReal) := (EReal.coe_toReal hntop hbot).symm
      rw [hv, EReal.coe_lt_coe_iff] at hlt
      obtain ⟨m, hm⟩ := exists_nat_one_div_lt (show 0 < v - e₀ by linarith)
      have h1 := heqm_le_m m
      rw [hv, EReal.coe_le_coe_iff] at h1
      rw [one_div] at hm; linarith
  have heqm_lt : weightedEnergy φ eqm < ⊤ := heqm_le_E₀.trans_lt hE₀_lt_top
  have heqm_fin : HasFiniteLogEnergyOnIcc eqm :=
    ((weightedEnergy_lt_top_iff hφ heqm_compl).1 heqm_lt).1
  refine ⟨eqm, heqm_supp, heqm_fin, heqm_lt, fun μ hμ ↦ heqm_le_E₀.trans (sInf_le ⟨μ, hμ, rfl⟩)⟩

/-- The unique weighted logarithmic equilibrium measure `λ(τ, φ, Δ)` on `Δ = [-1, 1]` of total
mass `τ > 0` in the admissible external field `φ`. -/
noncomputable def weightedEquilibriumMeasure (τ : ℝ) (φ : ℝ → EReal) : Measure ℝ := by
  classical
  exact if h : 0 < τ ∧ IsAdmissibleField φ then
    Classical.choose (exists_weightedEquilibrium_minimizer h.1 h.2) else 0

/-- `weightedEquilibriumMeasure τ φ` belongs to `IsMassSupported τ · deltaSet`. -/
theorem isMassSupported_weightedEquilibriumMeasure {τ : ℝ} (hτ : 0 < τ)
    {φ : ℝ → EReal} (hφ : IsAdmissibleField φ) :
    IsMassSupported τ (weightedEquilibriumMeasure τ φ) deltaSet := by
  classical
  simp only [weightedEquilibriumMeasure, hτ, hφ, and_self, ↓reduceDIte]
  exact (Classical.choose_spec (exists_weightedEquilibrium_minimizer hτ hφ)).1

/-- `weightedEquilibriumMeasure τ φ` has finite shifted logarithmic energy on `deltaSet`. -/
theorem hasFiniteLogEnergyOnIcc_weightedEquilibriumMeasure {τ : ℝ} (hτ : 0 < τ)
    {φ : ℝ → EReal} (hφ : IsAdmissibleField φ) :
    HasFiniteLogEnergyOnIcc (weightedEquilibriumMeasure τ φ) := by
  classical
  simp only [weightedEquilibriumMeasure, hτ, hφ, and_self, ↓reduceDIte]
  exact (Classical.choose_spec (exists_weightedEquilibrium_minimizer hτ hφ)).2.1

/-- `weightedEquilibriumMeasure τ φ` has finite weighted logarithmic energy. -/
theorem weightedEnergy_weightedEquilibriumMeasure_lt_top {τ : ℝ} (hτ : 0 < τ)
    {φ : ℝ → EReal} (hφ : IsAdmissibleField φ) :
    weightedEnergy φ (weightedEquilibriumMeasure τ φ) < ⊤ := by
  classical
  simp only [weightedEquilibriumMeasure, hτ, hφ, and_self, ↓reduceDIte]
  exact (Classical.choose_spec (exists_weightedEquilibrium_minimizer hτ hφ)).2.2.1

/-- Minimality of `weightedEquilibriumMeasure τ φ` over `IsMassSupported τ · deltaSet`. -/
theorem weightedEquilibriumMeasure_isMin {τ : ℝ} (hτ : 0 < τ)
    {φ : ℝ → EReal} (hφ : IsAdmissibleField φ) {μ : Measure ℝ}
    (hμ : IsMassSupported τ μ deltaSet) :
    weightedEnergy φ (weightedEquilibriumMeasure τ φ) ≤ weightedEnergy φ μ := by
  classical
  simp only [weightedEquilibriumMeasure, hτ, hφ, and_self, ↓reduceDIte]
  exact (Classical.choose_spec (exists_weightedEquilibrium_minimizer hτ hφ)).2.2.2 μ hμ

private lemma isFiniteMeasure_ofReal_smul (a : ℝ) (μ : Measure ℝ) [IsFiniteMeasure μ] :
    IsFiniteMeasure (ENNReal.ofReal a • μ) :=
  ⟨by
    rw [smul_apply, smul_eq_mul]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)⟩

private lemma logMutualEnergy_smul_left_of_fin {a : ℝ} (ha : 0 ≤ a) {μ ν : Measure ℝ}
    (hμ : HasFiniteLogEnergyOnIcc μ) (hν : HasFiniteLogEnergyOnIcc ν) :
    logMutualEnergy (ENNReal.ofReal a • μ) ν = a * logMutualEnergy μ ν := by
  obtain ⟨hμ_m, hμ_compl, _⟩ := (hasFiniteLogEnergyOnIcc_iff μ).1 hμ
  obtain ⟨hν_m, hν_compl, _⟩ := (hasFiniteLogEnergyOnIcc_iff ν).1 hν
  have : IsFiniteMeasure (ENNReal.ofReal a • μ) := isFiniteMeasure_ofReal_smul a μ
  have hen : shiftedLogEnergy μ ν < ⊤ := shiftedLogEnergy_lt_top_of_hasFiniteLogEnergyOnIcc hμ hν
  have hμa_supp : (ENNReal.ofReal a • μ) deltaSetᶜ = 0 := by simp [hμ_compl]
  have hμa_en : shiftedLogEnergy (ENNReal.ofReal a • μ) ν < ⊤ := by
    rw [shiftedLogEnergy_def, Measure.prod_smul_left, lintegral_smul_measure,
      ← shiftedLogEnergy_def]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hen
  have h1 := tonelli_extLogPotential_of_hasFiniteLogEnergy hμ_compl hν_compl hen
  have h2 := tonelli_extLogPotential_of_hasFiniteLogEnergy hμa_supp hν_compl hμa_en
  rw [h2.1, h2.2, h1.1, h1.2, shiftedLogEnergy_def, Measure.prod_smul_left, lintegral_smul_measure,
    smul_eq_mul, ← shiftedLogEnergy_def, ENNReal.toReal_mul, ENNReal.toReal_ofReal ha,
    measureReal_def, smul_apply, smul_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal ha,
    ← measureReal_def]
  ring

private lemma logMutualEnergy_smul_right_of_fin {a : ℝ} (ha : 0 ≤ a) {μ ν : Measure ℝ}
    (hμ : HasFiniteLogEnergyOnIcc μ) (hν : HasFiniteLogEnergyOnIcc ν) :
    logMutualEnergy μ (ENNReal.ofReal a • ν) = a * logMutualEnergy μ ν := by
  obtain ⟨hμ_m, hμ_compl, _⟩ := (hasFiniteLogEnergyOnIcc_iff μ).1 hμ
  obtain ⟨hν_m, hν_compl, _⟩ := (hasFiniteLogEnergyOnIcc_iff ν).1 hν
  have : IsFiniteMeasure (ENNReal.ofReal a • ν) := isFiniteMeasure_ofReal_smul a ν
  have hen : shiftedLogEnergy μ ν < ⊤ := shiftedLogEnergy_lt_top_of_hasFiniteLogEnergyOnIcc hμ hν
  have hen' : shiftedLogEnergy ν μ < ⊤ := by rwa [shiftedLogEnergy_symm]
  have hνa_supp : (ENNReal.ofReal a • ν) deltaSetᶜ = 0 := by simp [hν_compl]
  have hνa_en : shiftedLogEnergy μ (ENNReal.ofReal a • ν) < ⊤ := by
    rw [shiftedLogEnergy_def, Measure.prod_smul_right, lintegral_smul_measure,
      ← shiftedLogEnergy_def]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hen
  rw [logMutualEnergy_comm_of_shiftedLogEnergy hμ_compl hνa_supp hνa_en,
    logMutualEnergy_smul_left_of_fin ha hν hμ,
    logMutualEnergy_comm_of_shiftedLogEnergy hν_compl hμ_compl hen']

private lemma logMutualEnergy_add_left_of_fin {μ₁ μ₂ ν : Measure ℝ}
    (hμ₁ : HasFiniteLogEnergyOnIcc μ₁) (hμ₂ : HasFiniteLogEnergyOnIcc μ₂)
    (hν : HasFiniteLogEnergyOnIcc ν) :
    logMutualEnergy (μ₁ + μ₂) ν = logMutualEnergy μ₁ ν + logMutualEnergy μ₂ ν := by
  obtain ⟨hμ₁_m, hμ₁_compl, _⟩ := (hasFiniteLogEnergyOnIcc_iff μ₁).1 hμ₁
  obtain ⟨hμ₂_m, hμ₂_compl, _⟩ := (hasFiniteLogEnergyOnIcc_iff μ₂).1 hμ₂
  obtain ⟨hν_m, hν_compl, _⟩ := (hasFiniteLogEnergyOnIcc_iff ν).1 hν
  have hadd := hasFiniteLogEnergyOnIcc_add hμ₁ hμ₂
  obtain ⟨_, hadd_compl, _⟩ := (hasFiniteLogEnergyOnIcc_iff (μ₁ + μ₂)).1 hadd
  have hen1 := shiftedLogEnergy_lt_top_of_hasFiniteLogEnergyOnIcc hμ₁ hν
  have hen2 := shiftedLogEnergy_lt_top_of_hasFiniteLogEnergyOnIcc hμ₂ hν
  have hen12 := shiftedLogEnergy_lt_top_of_hasFiniteLogEnergyOnIcc hadd hν
  have h1 := tonelli_extLogPotential_of_hasFiniteLogEnergy hμ₁_compl hν_compl hen1
  have h2 := tonelli_extLogPotential_of_hasFiniteLogEnergy hμ₂_compl hν_compl hen2
  have h12 := tonelli_extLogPotential_of_hasFiniteLogEnergy hadd_compl hν_compl hen12
  rw [h12.1, h12.2, h1.1, h1.2, h2.1, h2.2, shiftedLogEnergy_def, Measure.add_prod,
    lintegral_add_measure, ← shiftedLogEnergy_def, ← shiftedLogEnergy_def,
    ENNReal.toReal_add hen1.ne hen2.ne, measureReal_def, add_apply,
    ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _),
    ← measureReal_def, ← measureReal_def]
  ring

private lemma logMutualEnergy_add_right_of_fin {μ ν₁ ν₂ : Measure ℝ}
    (hμ : HasFiniteLogEnergyOnIcc μ) (hν₁ : HasFiniteLogEnergyOnIcc ν₁)
    (hν₂ : HasFiniteLogEnergyOnIcc ν₂) :
    logMutualEnergy μ (ν₁ + ν₂) = logMutualEnergy μ ν₁ + logMutualEnergy μ ν₂ := by
  obtain ⟨hμ_m, hμ_compl, _⟩ := (hasFiniteLogEnergyOnIcc_iff μ).1 hμ
  obtain ⟨hν₁_m, hν₁_compl, _⟩ := (hasFiniteLogEnergyOnIcc_iff ν₁).1 hν₁
  obtain ⟨hν₂_m, hν₂_compl, _⟩ := (hasFiniteLogEnergyOnIcc_iff ν₂).1 hν₂
  have hadd := hasFiniteLogEnergyOnIcc_add hν₁ hν₂
  obtain ⟨_, hadd_compl, _⟩ := (hasFiniteLogEnergyOnIcc_iff (ν₁ + ν₂)).1 hadd
  have hen1 := shiftedLogEnergy_lt_top_of_hasFiniteLogEnergyOnIcc hμ hν₁
  have hen2 := shiftedLogEnergy_lt_top_of_hasFiniteLogEnergyOnIcc hμ hν₂
  have hen12 := shiftedLogEnergy_lt_top_of_hasFiniteLogEnergyOnIcc hμ hadd
  rw [logMutualEnergy_comm_of_shiftedLogEnergy hμ_compl hadd_compl hen12,
    logMutualEnergy_add_left_of_fin hν₁ hν₂ hμ,
    logMutualEnergy_comm_of_shiftedLogEnergy hν₁_compl hμ_compl (by rwa [shiftedLogEnergy_symm]),
    logMutualEnergy_comm_of_shiftedLogEnergy hν₂_compl hμ_compl (by rwa [shiftedLogEnergy_symm])]

private lemma hasFiniteLogEnergyOnIcc_smul (a : ℝ) {μ : Measure ℝ}
    (hμ : HasFiniteLogEnergyOnIcc μ) : HasFiniteLogEnergyOnIcc (ENNReal.ofReal a • μ) := by
  obtain ⟨hμ_m, hμ_compl, hμ_en⟩ := (hasFiniteLogEnergyOnIcc_iff μ).1 hμ
  have : IsFiniteMeasure (ENNReal.ofReal a • μ) := isFiniteMeasure_ofReal_smul a μ
  refine (hasFiniteLogEnergyOnIcc_iff _).2 ⟨inferInstance, by simp [hμ_compl], ?_⟩
  rw [Measure.prod_smul_left, Measure.prod_smul_right, lintegral_smul_measure,
    lintegral_smul_measure]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hμ_en)

private lemma isMassSupported_convex_comb {τ a b : ℝ} (hτ : 0 ≤ τ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : a + b = 1) {μ ν : Measure ℝ} (hμ : IsMassSupported τ μ deltaSet)
    (hν : IsMassSupported τ ν deltaSet) :
    IsMassSupported τ (ENNReal.ofReal a • μ + ENNReal.ofReal b • ν) deltaSet := by
  obtain ⟨_, hμ_m, hμ_univ, hμ_compl⟩ := (isMassSupported_iff τ μ deltaSet).1 hμ
  obtain ⟨_, hν_m, hν_univ, hν_compl⟩ := (isMassSupported_iff τ ν deltaSet).1 hν
  have : IsFiniteMeasure (ENNReal.ofReal a • μ) := isFiniteMeasure_ofReal_smul a μ
  have : IsFiniteMeasure (ENNReal.ofReal b • ν) := isFiniteMeasure_ofReal_smul b ν
  refine (isMassSupported_iff _ _ _).2 ⟨hτ, inferInstance, ?_, ?_⟩
  · simp only [add_apply, smul_apply, smul_eq_mul, hμ_univ, hν_univ]
    rw [← ENNReal.ofReal_mul ha, ← ENNReal.ofReal_mul hb,
      ← ENNReal.ofReal_add (mul_nonneg ha hτ) (mul_nonneg hb hτ)]
    congr 1; linear_combination τ * hab
  · simp [hμ_compl, hν_compl]

private lemma logEnergy_linear_comb {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) {μ ν : Measure ℝ}
    (hμ : HasFiniteLogEnergyOnIcc μ) (hν : HasFiniteLogEnergyOnIcc ν) :
    logEnergy (ENNReal.ofReal a • μ + ENNReal.ofReal b • ν) =
      a ^ 2 * logEnergy μ + 2 * a * b * logMutualEnergy μ ν + b ^ 2 * logEnergy ν := by
  obtain ⟨hμ_m, hμ_compl, _⟩ := (hasFiniteLogEnergyOnIcc_iff μ).1 hμ
  obtain ⟨hν_m, hν_compl, _⟩ := (hasFiniteLogEnergyOnIcc_iff ν).1 hν
  have hm1 := hasFiniteLogEnergyOnIcc_smul a hμ
  have hm2 := hasFiniteLogEnergyOnIcc_smul b hν
  have hcomm : logMutualEnergy ν μ = logMutualEnergy μ ν :=
    logMutualEnergy_comm_of_shiftedLogEnergy hν_compl hμ_compl
      (shiftedLogEnergy_lt_top_of_hasFiniteLogEnergyOnIcc hν hμ)
  rw [logEnergy_def, logMutualEnergy_add_left_of_fin hm1 hm2 (hasFiniteLogEnergyOnIcc_add hm1 hm2),
    logMutualEnergy_add_right_of_fin hm1 hm1 hm2,
    logMutualEnergy_add_right_of_fin hm2 hm1 hm2,
    logMutualEnergy_smul_left_of_fin ha hμ hm1, logMutualEnergy_smul_right_of_fin ha hμ hμ,
    logMutualEnergy_smul_left_of_fin ha hμ hm2, logMutualEnergy_smul_right_of_fin hb hμ hν,
    logMutualEnergy_smul_left_of_fin hb hν hm1, logMutualEnergy_smul_right_of_fin ha hν hμ,
    logMutualEnergy_smul_left_of_fin hb hν hm2, logMutualEnergy_smul_right_of_fin hb hν hν,
    hcomm, ← logEnergy_def μ, ← logEnergy_def ν]
  ring

private lemma weightedEnergy_linear_comb {φ : ℝ → EReal} (hφ : IsAdmissibleField φ) {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) {μ ν : Measure ℝ}
    (hμ : HasFiniteLogEnergyOnIcc μ) (hν : HasFiniteLogEnergyOnIcc ν)
    (hPμ : ∫⁻ x in deltaSet, (φ x).toENNReal ∂μ < ⊤)
    (hPν : ∫⁻ x in deltaSet, (φ x).toENNReal ∂ν < ⊤) :
    HasFiniteLogEnergyOnIcc (ENNReal.ofReal a • μ + ENNReal.ofReal b • ν) ∧
      weightedEnergy φ (ENNReal.ofReal a • μ + ENNReal.ofReal b • ν) < ⊤ ∧
      weightedEnergy φ (ENNReal.ofReal a • μ + ENNReal.ofReal b • ν) =
        ((a ^ 2 * logEnergy μ + 2 * a * b * logMutualEnergy μ ν + b ^ 2 * logEnergy ν +
          2 * (a * fieldIntegral φ μ + b * fieldIntegral φ ν) : ℝ) : EReal) := by
  obtain ⟨hμ_m, _, _⟩ := (hasFiniteLogEnergyOnIcc_iff μ).1 hμ
  obtain ⟨hν_m, _, _⟩ := (hasFiniteLogEnergyOnIcc_iff ν).1 hν
  have : IsFiniteMeasure (ENNReal.ofReal a • μ) := isFiniteMeasure_ofReal_smul a μ
  have : IsFiniteMeasure (ENNReal.ofReal b • ν) := isFiniteMeasure_ofReal_smul b ν
  have hm1 := hasFiniteLogEnergyOnIcc_smul a hμ
  have hm2 := hasFiniteLogEnergyOnIcc_smul b hν
  have hfin := hasFiniteLogEnergyOnIcc_add hm1 hm2
  obtain ⟨_, hfin_compl, _⟩ := (hasFiniteLogEnergyOnIcc_iff _).1 hfin
  have hP1 : ∫⁻ x in deltaSet, (φ x).toENNReal ∂(ENNReal.ofReal a • μ) < ⊤ := by
    rw [Measure.restrict_smul, lintegral_smul_measure]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hPμ
  have hP2 : ∫⁻ x in deltaSet, (φ x).toENNReal ∂(ENNReal.ofReal b • ν) < ⊤ := by
    rw [Measure.restrict_smul, lintegral_smul_measure]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hPν
  have hP :
      ∫⁻ x in deltaSet, (φ x).toENNReal ∂(ENNReal.ofReal a • μ + ENNReal.ofReal b • ν) < ⊤ := by
    rw [Measure.restrict_add, lintegral_add_measure]
    exact ENNReal.add_lt_top.2 ⟨hP1, hP2⟩
  have hlt := (weightedEnergy_lt_top_iff hφ hfin_compl).2 ⟨hfin, hP⟩
  refine ⟨hfin, hlt, ?_⟩
  rw [weightedEnergy_eq_coe_of_lt_top hφ hfin_compl hlt, logEnergy_linear_comb ha hb hμ hν,
    fieldIntegral_add hφ hP1 hP2, fieldIntegral_smul hφ ha hPμ, fieldIntegral_smul hφ hb hPν]

/-- Uniqueness of the weighted equilibrium minimizer in `IsMassSupported τ · deltaSet`. -/
theorem weightedEquilibriumMeasure_eq_of_isMin {τ : ℝ} (hτ : 0 < τ)
    {φ : ℝ → EReal} (hφ : IsAdmissibleField φ) {μ : Measure ℝ}
    (hμ : IsMassSupported τ μ deltaSet)
    (hmin : ∀ ν : Measure ℝ, IsMassSupported τ ν deltaSet →
      weightedEnergy φ μ ≤ weightedEnergy φ ν) :
    μ = weightedEquilibriumMeasure τ φ := by
  set eqm := weightedEquilibriumMeasure τ φ
  have heqm_supp := isMassSupported_weightedEquilibriumMeasure hτ hφ
  have heqm_fin := hasFiniteLogEnergyOnIcc_weightedEquilibriumMeasure hτ hφ
  have heqm_lt := weightedEnergy_weightedEquilibriumMeasure_lt_top hτ hφ
  obtain ⟨_, hμ_m, hμ_univ, hμ_compl⟩ := (isMassSupported_iff τ μ deltaSet).1 hμ
  obtain ⟨_, heqm_m, heqm_univ, heqm_compl⟩ :=
    (isMassSupported_iff τ eqm deltaSet).1 heqm_supp
  have hμ_lt : weightedEnergy φ μ < ⊤ := (hmin eqm heqm_supp).trans_lt heqm_lt
  obtain ⟨hμ_fin, hμ_P⟩ := (weightedEnergy_lt_top_iff hφ hμ_compl).1 hμ_lt
  obtain ⟨_, heqm_P⟩ := (weightedEnergy_lt_top_iff hφ heqm_compl).1 heqm_lt
  by_contra hne
  let ν : Measure ℝ := ENNReal.ofReal (1 / 2 : ℝ) • μ + ENNReal.ofReal (1 / 2 : ℝ) • eqm
  have hν_supp := isMassSupported_convex_comb (a := 1 / 2) (b := 1 / 2) hτ.le (by norm_num)
    (by norm_num) (by norm_num) hμ heqm_supp
  obtain ⟨_, _, hν_eq⟩ := weightedEnergy_linear_comb hφ (a := 1 / 2) (b := 1 / 2) (by norm_num)
    (by norm_num) hμ_fin heqm_fin hμ_P heqm_P
  have hle_min : weightedEnergy φ eqm ≤ weightedEnergy φ ν :=
    weightedEquilibriumMeasure_isMin hτ hφ hν_supp
  have hle_μ : weightedEnergy φ μ ≤ weightedEnergy φ ν := hmin ν hν_supp
  rw [weightedEnergy_eq_coe_of_lt_top hφ heqm_compl heqm_lt, hν_eq,
    EReal.coe_le_coe_iff] at hle_min
  rw [weightedEnergy_eq_coe_of_lt_top hφ hμ_compl hμ_lt, hν_eq,
    EReal.coe_le_coe_iff] at hle_μ
  have hpos := logEnergy_add_sub_two_mul_pos_of_hasFiniteLogEnergyOnIcc hμ_fin heqm_fin hne
    (hμ_univ.trans heqm_univ.symm)
  linarith

/-! ### Part 2: Equilibrium constant `m_{τ,φ}` and Frostman inequalities -/

/-- The weighted equilibrium constant `m_{τ,φ} = τ⁻¹ (I(λ) + ∫ φ dλ)`. -/
noncomputable def eqConstant (τ : ℝ) (φ : ℝ → EReal) : ℝ :=
  τ⁻¹ * (logEnergy (weightedEquilibriumMeasure τ φ) +
    fieldIntegral φ (weightedEquilibriumMeasure τ φ))

/-- Definitional unfolding of `eqConstant`. -/
theorem eqConstant_def (τ : ℝ) (φ : ℝ → EReal) :
    eqConstant τ φ =
      τ⁻¹ * (logEnergy (weightedEquilibriumMeasure τ φ) +
        fieldIntegral φ (weightedEquilibriumMeasure τ φ)) := by rfl

/-- First-variation equilibrium inequality against every finite-energy measure of mass `τ`. -/
theorem weightedEquilibrium_le_integral_of_finiteEnergy {τ : ℝ} (hτ : 0 < τ)
    {φ : ℝ → EReal} (hφ : IsAdmissibleField φ) {σ : Measure ℝ}
    (hσ : IsMassSupported τ σ deltaSet) (hσ_fin : HasFiniteLogEnergyOnIcc σ)
    (hσ_lt : weightedEnergy φ σ < ⊤) :
    τ * eqConstant τ φ ≤
      logMutualEnergy (weightedEquilibriumMeasure τ φ) σ + fieldIntegral φ σ := by
  set eqm := weightedEquilibriumMeasure τ φ
  have heqm_supp := isMassSupported_weightedEquilibriumMeasure hτ hφ
  have heqm_fin := hasFiniteLogEnergyOnIcc_weightedEquilibriumMeasure hτ hφ
  have heqm_lt := weightedEnergy_weightedEquilibriumMeasure_lt_top hτ hφ
  obtain ⟨_, heqm_m, _, heqm_compl⟩ := (isMassSupported_iff τ eqm deltaSet).1 heqm_supp
  obtain ⟨_, hσ_m, _, hσ_compl⟩ := (isMassSupported_iff τ σ deltaSet).1 hσ
  have heqm_P := ((weightedEnergy_lt_top_iff hφ heqm_compl).1 heqm_lt).2
  have hσ_P := ((weightedEnergy_lt_top_iff hφ hσ_compl).1 hσ_lt).2
  have hm_eq : τ * eqConstant τ φ = logEnergy eqm + fieldIntegral φ eqm := by
    rw [eqConstant_def, ← mul_assoc, mul_inv_cancel₀ hτ.ne', one_mul]
  let A : ℝ :=
    logMutualEnergy eqm σ + fieldIntegral φ σ - (logEnergy eqm + fieldIntegral φ eqm)
  let B : ℝ := logEnergy eqm + logEnergy σ - 2 * logMutualEnergy eqm σ
  have hquad : ∀ n : ℕ, 0 ≤ 2 * A + ((n : ℝ) + 2)⁻¹ * B := fun n ↦ by
    let ε : ℝ := ((n : ℝ) + 2)⁻¹
    have hε0 : 0 < ε := by positivity
    have hε1 : ε ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
    have hcomb := isMassSupported_convex_comb (a := 1 - ε) (b := ε) hτ.le (by linarith)
      hε0.le (by ring) heqm_supp hσ
    obtain ⟨_, _, hwe_eq⟩ := weightedEnergy_linear_comb hφ (a := 1 - ε) (b := ε) (by linarith)
      hε0.le heqm_fin hσ_fin heqm_P hσ_P
    have hmin := weightedEquilibriumMeasure_isMin hτ hφ hcomb
    rw [weightedEnergy_eq_coe_of_lt_top hφ heqm_compl heqm_lt, hwe_eq,
      EReal.coe_le_coe_iff] at hmin
    have hdiff : ((1 - ε) ^ 2 * logEnergy eqm + 2 * (1 - ε) * ε * logMutualEnergy eqm σ +
        ε ^ 2 * logEnergy σ + 2 * ((1 - ε) * fieldIntegral φ eqm + ε * fieldIntegral φ σ)) -
        (logEnergy eqm + 2 * fieldIntegral φ eqm) = ε * (2 * A + ε * B) := by
      dsimp only [A, B]; ring
    have hpos : 0 ≤ ε * (2 * A + ε * B) := by linarith
    exact nonneg_of_mul_nonneg_right hpos hε0
  have htend : Tendsto (fun n : ℕ ↦ 2 * A + ((n : ℝ) + 2)⁻¹ * B) atTop (𝓝 (2 * A)) := by
    have h0 : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 2)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right atTop 2
        tendsto_natCast_atTop_atTop)
    simpa using (tendsto_const_nhds (x := 2 * A)).add (h0.mul tendsto_const_nhds)
  have hA : 0 ≤ 2 * A := le_of_tendsto_of_tendsto' tendsto_const_nhds htend hquad
  rw [hm_eq]
  dsimp only [A] at hA
  linarith

/-- Lower semicontinuity of `x ↦ extLogPotential μ (x : ℂ) + φ x` on `deltaSet`. -/
theorem lowerSemicontinuousOn_extLogPotential_add_field {φ : ℝ → EReal}
    (hφ : IsAdmissibleField φ) {μ : Measure ℝ} [IsFiniteMeasure μ] (hμ : μ deltaSetᶜ = 0) :
    LowerSemicontinuousOn (fun x : ℝ ↦ extLogPotential μ (x : ℂ) + φ x) deltaSet := by
  have hlsc := (lowerSemicontinuous_extLogPotential isCompact_deltaSet hμ).comp
    Complex.continuous_ofReal
  obtain ⟨hφ_lsc, hφ_bot, _⟩ := (isAdmissibleField_iff φ).1 hφ
  obtain ⟨M, _, hc₀, _⟩ := exists_neg_le_of_isAdmissibleField hφ
  intro x₀ hx₀ a ha
  rcases eq_or_ne a ⊥ with rfl | habot
  · refine eventually_nhdsWithin_of_forall fun x hx ↦ ?_
    exact lt_of_lt_of_le (EReal.bot_lt_coe (-(μ.real Set.univ * Real.log 2) + -M))
      (add_le_add (neg_log_two_mul_le_extLogPotential hμ hx) (hc₀ x hx))
  rcases eq_or_ne a ⊤ with rfl | hatop
  · exact absurd ha not_top_lt
  let r : ℝ := a.toReal
  have har : a = (r : EReal) := (EReal.coe_toReal hatop habot).symm
  rw [har] at ha ⊢
  dsimp only at ha ⊢
  have hbot1 : extLogPotential μ (x₀ : ℂ) ≠ ⊥ :=
    (bot_lt_extLogPotential_of_compact isCompact_deltaSet hμ (x₀ : ℂ)).ne'
  have hbot2 : φ x₀ ≠ ⊥ := (hφ_bot x₀ hx₀).ne'
  obtain ⟨u, v, hu, hv, huv⟩ : ∃ u v : ℝ,
      (u : EReal) < extLogPotential μ (x₀ : ℂ) ∧ (v : EReal) < φ x₀ ∧ r < u + v := by
    rcases eq_or_ne (extLogPotential μ (x₀ : ℂ)) ⊤ with htop1 | hntop1 <;>
      rcases eq_or_ne (φ x₀) ⊤ with htop2 | hntop2
    · exact ⟨max (r + M + 2) 1, -M - 1, htop1 ▸ EReal.coe_lt_top _, htop2 ▸ EReal.coe_lt_top _,
        by linarith [le_max_left (r + M + 2) 1]⟩
    · let q := (φ x₀).toReal
      have hq : φ x₀ = (q : EReal) := (EReal.coe_toReal hntop2 hbot2).symm
      exact ⟨r - (q - 1) + 1, q - 1, htop1 ▸ EReal.coe_lt_top _,
        by rw [hq, EReal.coe_lt_coe_iff]; linarith, by linarith⟩
    · let p := (extLogPotential μ (x₀ : ℂ)).toReal
      have hp : extLogPotential μ (x₀ : ℂ) = (p : EReal) := (EReal.coe_toReal hntop1 hbot1).symm
      exact ⟨p - 1, r - (p - 1) + 1, by rw [hp, EReal.coe_lt_coe_iff]; linarith,
        htop2 ▸ EReal.coe_lt_top _, by linarith⟩
    · let p := (extLogPotential μ (x₀ : ℂ)).toReal
      let q := (φ x₀).toReal
      have hp : extLogPotential μ (x₀ : ℂ) = (p : EReal) := (EReal.coe_toReal hntop1 hbot1).symm
      have hq : φ x₀ = (q : EReal) := (EReal.coe_toReal hntop2 hbot2).symm
      have ha' : (r : EReal) < extLogPotential μ (x₀ : ℂ) + φ x₀ := ha
      rw [hp, hq, ← EReal.coe_add, EReal.coe_lt_coe_iff] at ha'
      let ε := (p + q - r) / 3
      have hε : 0 < ε := by dsimp [ε]; linarith
      exact ⟨p - ε, q - ε, by rw [hp, EReal.coe_lt_coe_iff]; linarith,
        by rw [hq, EReal.coe_lt_coe_iff]; linarith, by dsimp [ε]; linarith⟩
  have h1 : ∀ᶠ x : ℝ in 𝓝[deltaSet] x₀, (u : EReal) < extLogPotential μ (x : ℂ) :=
    nhdsWithin_le_nhds (hlsc x₀ (u : EReal) hu)
  have h2 : ∀ᶠ x : ℝ in 𝓝[deltaSet] x₀, (v : EReal) < φ x := hφ_lsc x₀ hx₀ (v : EReal) hv
  filter_upwards [h1, h2] with x hx1 hx2
  change (r : EReal) < extLogPotential μ (x : ℂ) + φ x
  have hbot_l : extLogPotential μ (x : ℂ) ≠ ⊥ := (lt_of_le_of_lt bot_le hx1).ne'
  have hbot_φ : φ x ≠ ⊥ := (lt_of_le_of_lt bot_le hx2).ne'
  rcases eq_or_ne (extLogPotential μ (x : ℂ)) ⊤ with htop1 | hntop1
  · rw [htop1, EReal.top_add_of_ne_bot hbot_φ]; exact EReal.coe_lt_top r
  rcases eq_or_ne (φ x) ⊤ with htop2 | hntop2
  · rw [htop2, EReal.add_top_of_ne_bot hbot_l]; exact EReal.coe_lt_top r
  rw [← EReal.coe_toReal hntop1 hbot_l, ← EReal.coe_toReal hntop2 hbot_φ, ← EReal.coe_add,
    EReal.coe_lt_coe_iff]
  rw [← EReal.coe_toReal hntop1 hbot_l, EReal.coe_lt_coe_iff] at hx1
  rw [← EReal.coe_toReal hntop2 hbot_φ, EReal.coe_lt_coe_iff] at hx2
  linarith

/-- Sublevel compact sequence covering
`{x ∈ deltaSet | extLogPotential eqm x + φ x < eqConstant τ φ}`.
Each sublevel is compact and has zero logarithmic capacity. -/
theorem exists_compact_seq_zeroCap_le_weightedEquilibrium {τ : ℝ} (hτ : 0 < τ)
    {φ : ℝ → EReal} (hφ : IsAdmissibleField φ) :
    ∃ K : ℕ → Set ℝ, (∀ n, IsCompact (K n)) ∧ (∀ n, K n ⊆ deltaSet) ∧
      (∀ n, Complex.logCapacity (Complex.ofReal '' K n) = 0) ∧
      (⋃ n : ℕ, K n) =
        {x ∈ deltaSet | extLogPotential (weightedEquilibriumMeasure τ φ) (x : ℂ) +
          φ x < (eqConstant τ φ : EReal)} := by
  set eqm := weightedEquilibriumMeasure τ φ
  set m := eqConstant τ φ
  have heqm_supp := isMassSupported_weightedEquilibriumMeasure hτ hφ
  have heqm_fin := hasFiniteLogEnergyOnIcc_weightedEquilibriumMeasure hτ hφ
  obtain ⟨_, heqm_m, _, heqm_compl⟩ := (isMassSupported_iff τ eqm deltaSet).1 heqm_supp
  obtain ⟨_, hφ_bot, _⟩ := (isAdmissibleField_iff φ).1 hφ
  let K : ℕ → Set ℝ := fun n ↦
    {x ∈ deltaSet | extLogPotential eqm (x : ℂ) + φ x ≤ ((m - ((n : ℝ) + 1)⁻¹ : ℝ) : EReal)}
  have hlsc := lowerSemicontinuousOn_extLogPotential_add_field hφ heqm_compl
  have hKc : ∀ n : ℕ, IsCompact (K n) := fun n ↦ by
    obtain ⟨v, hv, heq⟩ := (lowerSemicontinuousOn_iff_preimage_Iic.1 hlsc)
      ((m - ((n : ℝ) + 1)⁻¹ : ℝ) : EReal)
    have hcl : IsClosed (K n) := by
      have : K n = deltaSet ∩ v := heq
      rw [this]; exact isClosed_deltaSet.inter hv
    exact isCompact_deltaSet.of_isClosed_subset hcl (Set.sep_subset _ _)
  have hcap : ∀ n : ℕ, Complex.logCapacity (Complex.ofReal '' K n) = 0 := fun n ↦ by
    by_contra hne
    have hpos : 0 < Complex.logCapacity (Complex.ofReal '' K n) :=
      lt_of_le_of_ne (Complex.logCapacity_nonneg _) (Ne.symm hne)
    obtain ⟨σ₀, hσ₀_K, hσ₀_fin, _⟩ := exists_hasFiniteLogEnergyOnIcc_of_logCapacity_pos
      (hKc n) (Set.sep_subset _ _) hpos
    obtain ⟨_, hσ₀_m, hσ₀_univ, hσ₀_complK⟩ := (isMassSupported_iff 1 σ₀ (K n)).1 hσ₀_K
    obtain ⟨_, _, hσ₀_e⟩ := (hasFiniteLogEnergyOnIcc_iff σ₀).1 hσ₀_fin
    let σ : Measure ℝ := ENNReal.ofReal τ • σ₀
    have : IsFiniteMeasure σ := isFiniteMeasure_ofReal_smul τ σ₀
    have hσ_complK : σ (K n)ᶜ = 0 := by simp [σ, hσ₀_complK]
    have hσ_compl_delta : σ deltaSetᶜ = 0 :=
      measure_mono_null (Set.compl_subset_compl.2 (Set.sep_subset _ _)) hσ_complK
    have hσ_supp : IsMassSupported τ σ deltaSet :=
      (isMassSupported_iff _ _ _).2 ⟨hτ.le, inferInstance, by simp [σ, hσ₀_univ], hσ_compl_delta⟩
    have hσ_fin : HasFiniteLogEnergyOnIcc σ := by
      refine (hasFiniteLogEnergyOnIcc_iff _).2 ⟨inferInstance, hσ_compl_delta, ?_⟩
      dsimp only [σ]
      rw [Measure.prod_smul_left, Measure.prod_smul_right, lintegral_smul_measure,
        lintegral_smul_measure]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top
        (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hσ₀_e)
    have hen := shiftedLogEnergy_lt_top_of_hasFiniteLogEnergyOnIcc heqm_fin hσ_fin
    have hen' : shiftedLogEnergy σ eqm < ⊤ := by rwa [shiftedLogEnergy_symm]
    let C_φ : ℝ := m - ((n : ℝ) + 1)⁻¹ + eqm.real Set.univ * Real.log 2
    have hφ_ub : ∀ x ∈ K n, φ x ≤ (C_φ : EReal) := fun x hx ↦ by
      have h1 : extLogPotential eqm (x : ℂ) + φ x ≤ ((m - ((n : ℝ) + 1)⁻¹ : ℝ) : EReal) := hx.2
      have h2 := neg_log_two_mul_le_extLogPotential heqm_compl hx.1
      rcases eq_or_ne (φ x) ⊤ with htop | hntop
      · rw [htop, EReal.add_top_of_ne_bot (bot_lt_extLogPotential_of_compact isCompact_deltaSet
          heqm_compl (x : ℂ)).ne', top_le_iff] at h1
        exact absurd h1 (EReal.coe_ne_top _)
      · have hbotφ := (hφ_bot x hx.1).ne'
        have htop_l : extLogPotential eqm (x : ℂ) ≠ ⊤ := fun h ↦ by
          rw [h, EReal.top_add_of_ne_bot hbotφ, top_le_iff] at h1
          exact EReal.coe_ne_top _ h1
        have hbot_l := (bot_lt_extLogPotential_of_compact isCompact_deltaSet heqm_compl
          (x : ℂ)).ne'
        rw [← EReal.coe_toReal hntop hbotφ, ← EReal.coe_toReal htop_l hbot_l,
          ← EReal.coe_add, EReal.coe_le_coe_iff] at h1
        rw [← EReal.coe_toReal htop_l hbot_l, ← EReal.coe_neg, EReal.coe_le_coe_iff] at h2
        rw [← EReal.coe_toReal hntop hbotφ, EReal.coe_le_coe_iff]
        dsimp only [C_φ]; linarith
    have hP_lt : ∫⁻ x in deltaSet, (φ x).toENNReal ∂σ < ⊤ := by
      calc ∫⁻ x in deltaSet, (φ x).toENNReal ∂σ
          ≤ ∫⁻ _x in deltaSet, ENNReal.ofReal (max C_φ 0) ∂σ := by
            refine setLIntegral_mono_ae measurable_const.aemeasurable ?_
            filter_upwards [mem_ae_iff.2 hσ_complK] with x hx _
            exact (EReal.toENNReal_le_toENNReal (hφ_ub x hx)).trans (by simp)
        _ = ENNReal.ofReal (max C_φ 0) * σ deltaSet := setLIntegral_const _ _
        _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top σ _)
    have hwe_lt := (weightedEnergy_lt_top_iff hφ hσ_compl_delta).2 ⟨hσ_fin, hP_lt⟩
    have hvar := weightedEquilibrium_le_integral_of_finiteEnergy hτ hφ hσ_supp hσ_fin hwe_lt
    have hton := tonelli_extLogPotential_of_hasFiniteLogEnergy hσ_compl_delta heqm_compl hen'
    have hcomm := logMutualEnergy_comm_of_shiftedLogEnergy heqm_compl hσ_compl_delta hen
    obtain ⟨_, hint_φ, hfield⟩ := fieldIntegral_eq_integral_rep_of_lt_top hφ hσ_compl_delta hP_lt
    have hae_lt : ∀ᵐ x : ℝ ∂σ, extLogPotential eqm (x : ℂ) < ⊤ := by
      filter_upwards [mem_ae_iff.2 hσ_complK] with x hx
      by_contra htop
      have h1 : extLogPotential eqm (x : ℂ) = ⊤ := top_le_iff.1 (not_lt.1 htop)
      have hle := hx.2
      rw [h1, EReal.top_add_of_ne_bot (hφ_bot x hx.1).ne', top_le_iff] at hle
      exact EReal.coe_ne_top _ hle
    have hint_pot : Integrable (fun x : ℝ ↦ (extLogPotential eqm (x : ℂ)).toReal) σ := by
      have hint_prod := integrable_neg_log_abs_sub_prod_of_shiftedLogEnergy hσ_compl_delta
        heqm_compl hen'
      refine hint_prod.integral_prod_left.congr ?_
      filter_upwards [hae_lt] with x hlt
      obtain ⟨_, _, heq⟩ := extLogPotential_eq_coe_logPotential_of_lt_top isCompact_deltaSet
        heqm_compl hlt
      rw [heq, EReal.toReal_coe, logPotential_def]
      refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
      dsimp only
      rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    have hsum_le : ∫ x : ℝ, ((extLogPotential eqm (x : ℂ)).toReal + (φ x).toReal) ∂σ ≤
        ∫ _x : ℝ, (m - ((n : ℝ) + 1)⁻¹) ∂σ := by
      refine integral_mono_ae (hint_pot.add hint_φ) (integrable_const _) ?_
      filter_upwards [mem_ae_iff.2 hσ_complK] with x hx
      have h1 := hx.2
      have hbot_l := (bot_lt_extLogPotential_of_compact isCompact_deltaSet heqm_compl (x : ℂ)).ne'
      have hbot_φ := (hφ_bot x hx.1).ne'
      have hlt_l : extLogPotential eqm (x : ℂ) ≠ ⊤ := fun h ↦ by
        rw [h, EReal.top_add_of_ne_bot hbot_φ, top_le_iff] at h1; exact EReal.coe_ne_top _ h1
      have hlt_φ : φ x ≠ ⊤ := fun h ↦ by
        rw [h, EReal.add_top_of_ne_bot hbot_l, top_le_iff] at h1; exact EReal.coe_ne_top _ h1
      rwa [← EReal.coe_toReal hlt_l hbot_l, ← EReal.coe_toReal hlt_φ hbot_φ,
        ← EReal.coe_add, EReal.coe_le_coe_iff] at h1
    rw [integral_add hint_pot hint_φ, integral_const, smul_eq_mul, hσ_supp.measureReal_univ,
      ← hfield, ← hton.1, ← hcomm] at hsum_le
    have hpos_inv : (0 : ℝ) < ((n : ℝ) + 1)⁻¹ := by positivity
    nlinarith
  refine ⟨K, hKc, fun n ↦ Set.sep_subset _ _, hcap, ?_⟩
  ext x
  simp only [Set.mem_iUnion, Set.mem_ofPred_eq, K]
  constructor
  · rintro ⟨n, hx, hle⟩
    have hn0 : (0 : ℝ) < ((n : ℝ) + 1)⁻¹ := by positivity
    exact ⟨hx, hle.trans_lt (EReal.coe_lt_coe_iff.2 (by linarith))⟩
  · rintro ⟨hx, hlt⟩
    have hbot : ⊥ < extLogPotential eqm (x : ℂ) + φ x := by
      have h1 := bot_lt_extLogPotential_of_compact isCompact_deltaSet heqm_compl (x : ℂ)
      have h2 := hφ_bot x hx
      rcases eq_or_ne (extLogPotential eqm (x : ℂ)) ⊤ with htop1 | hntop1 <;>
        rcases eq_or_ne (φ x) ⊤ with htop2 | hntop2
      · rw [htop1, htop2]; simp
      · rw [htop1, EReal.top_add_of_ne_bot h2.ne']; exact bot_lt_top
      · rw [htop2, EReal.add_top_of_ne_bot h1.ne']; exact bot_lt_top
      · rw [← EReal.coe_toReal hntop1 h1.ne', ← EReal.coe_toReal hntop2 h2.ne',
          ← EReal.coe_add]; exact EReal.bot_lt_coe _
    have hntop : extLogPotential eqm (x : ℂ) + φ x ≠ ⊤ := (hlt.trans_le le_top).ne
    set s : ℝ := (extLogPotential eqm (x : ℂ) + φ x).toReal
    have hcoe : extLogPotential eqm (x : ℂ) + φ x = (s : EReal) :=
      (EReal.coe_toReal hntop hbot.ne').symm
    rw [hcoe, EReal.coe_lt_coe_iff] at hlt
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (by linarith : 0 < m - s)
    rw [one_div] at hn
    exact ⟨n, hx, by rw [hcoe, EReal.coe_le_coe_iff]; linarith⟩

/-- **Frostman variational lower bound (quasi-everywhere)**: `eqConstant τ φ ≤ U^λ(x) + φ(x)`
outside a set `E` of zero inner logarithmic capacity. -/
theorem qe_eqConstant_le_extLogPotential_add_field {τ : ℝ} (hτ : 0 < τ)
    {φ : ℝ → EReal} (hφ : IsAdmissibleField φ) :
    ∃ E : Set ℝ, IsZeroCapacity E ∧ ∀ x ∈ deltaSet \ E,
      (eqConstant τ φ : EReal) ≤
        extLogPotential (weightedEquilibriumMeasure τ φ) (x : ℂ) + φ x := by
  obtain ⟨K, hKc, _, hcap, hcov⟩ := exists_compact_seq_zeroCap_le_weightedEquilibrium hτ hφ
  refine ⟨{x ∈ deltaSet | extLogPotential (weightedEquilibriumMeasure τ φ) (x : ℂ) + φ x <
      (eqConstant τ φ : EReal)},
    (isZeroCapacity_iff _).2 fun C hC hCc ↦ ?_,
    fun x hx ↦ not_lt.1 fun hlt ↦ hx.2 ⟨hx.1, hlt⟩⟩
  by_contra hne
  have hpos : 0 < Complex.logCapacity (Complex.ofReal '' C) :=
    lt_of_le_of_ne (Complex.logCapacity_nonneg _) (Ne.symm hne)
  have hC_delta : C ⊆ deltaSet := hC.trans (Set.sep_subset _ _)
  obtain ⟨σ, hσ_C, hσ_fin, _⟩ := exists_hasFiniteLogEnergyOnIcc_of_logCapacity_pos hCc hC_delta hpos
  obtain ⟨_, hσ_m, hσ_univ, hσ_complC⟩ := (isMassSupported_iff 1 σ C).1 hσ_C
  have hzero : ∀ n : ℕ, σ (K n) = 0 := fun n ↦
    measure_eq_zero_of_isZeroCapacity_of_hasFiniteLogEnergyOnIcc hσ_fin
      (hKc n).isClosed.measurableSet ((isZeroCapacity_iff _).2 fun D hD _ ↦ le_antisymm
      ((Complex.logCapacity_mono (Set.image_mono hD)
        ((hKc n).image Complex.continuous_ofReal).isBounded).trans_eq (hcap n))
      (Complex.logCapacity_nonneg _))
  have hC_sub : C ⊆ ⋃ n : ℕ, K n := by rw [hcov]; exact hC
  have hσC_zero : σ C = 0 :=
    le_antisymm ((measure_mono hC_sub).trans ((measure_iUnion_le K).trans (by simp [hzero])))
      zero_le
  have hσC_one : σ C = 1 := by
    have h1 : σ C + σ Cᶜ = σ Set.univ := measure_add_measure_compl hCc.measurableSet
    rw [hσ_complC, add_zero, hσ_univ, ENNReal.ofReal_one] at h1
    exact h1
  exact one_ne_zero (hσC_one.symm.trans hσC_zero)

/-- **Frostman variational upper bound on support**: `U^λ(x) + φ(x) ≤ eqConstant τ φ` for every
`x ∈ (weightedEquilibriumMeasure τ φ).support`. -/
theorem extLogPotential_weightedEquilibrium_add_field_le_on_support {τ : ℝ} (hτ : 0 < τ)
    {φ : ℝ → EReal} (hφ : IsAdmissibleField φ) :
    ∀ x ∈ (weightedEquilibriumMeasure τ φ).support,
      extLogPotential (weightedEquilibriumMeasure τ φ) (x : ℂ) + φ x ≤
        (eqConstant τ φ : EReal) := by
  set eqm := weightedEquilibriumMeasure τ φ
  set m := eqConstant τ φ
  have heqm_supp := isMassSupported_weightedEquilibriumMeasure hτ hφ
  have heqm_fin := hasFiniteLogEnergyOnIcc_weightedEquilibriumMeasure hτ hφ
  have heqm_lt := weightedEnergy_weightedEquilibriumMeasure_lt_top hτ hφ
  obtain ⟨_, heqm_m, _, heqm_compl⟩ := (isMassSupported_iff τ eqm deltaSet).1 heqm_supp
  obtain ⟨_, _, heqm_e⟩ := (hasFiniteLogEnergyOnIcc_iff eqm).1 heqm_fin
  rw [← shiftedLogEnergy_def] at heqm_e
  obtain ⟨_, hφ_bot, _⟩ := (isAdmissibleField_iff φ).1 hφ
  have heqm_P := ((weightedEnergy_lt_top_iff hφ heqm_compl).1 heqm_lt).2
  obtain ⟨K, hKc, _, hcap, hcov⟩ := exists_compact_seq_zeroCap_le_weightedEquilibrium hτ hφ
  have heqm_ae_ge : ∀ᵐ x : ℝ ∂eqm, (m : EReal) ≤ extLogPotential eqm (x : ℂ) + φ x := by
    have hK_zero : ∀ n : ℕ, eqm (K n) = 0 := fun n ↦
      measure_eq_zero_of_isZeroCapacity_of_hasFiniteLogEnergyOnIcc heqm_fin
        (hKc n).isClosed.measurableSet ((isZeroCapacity_iff _).2 fun D hD _ ↦ le_antisymm
        ((Complex.logCapacity_mono (Set.image_mono hD)
          ((hKc n).image Complex.continuous_ofReal).isBounded).trans_eq (hcap n))
        (Complex.logCapacity_nonneg _))
    have hnull : eqm {x ∈ deltaSet | extLogPotential eqm (x : ℂ) + φ x < (m : EReal)} = 0 := by
      rw [← hcov]
      exact le_antisymm ((measure_iUnion_le K).trans (by simp [hK_zero])) zero_le
    rw [ae_iff]
    have hsub : {x : ℝ | ¬ (m : EReal) ≤ extLogPotential eqm (x : ℂ) + φ x} ⊆
        {x ∈ deltaSet | extLogPotential eqm (x : ℂ) + φ x < (m : EReal)} ∪ deltaSetᶜ := by
      intro x hx
      rw [Set.mem_ofPred_eq, not_le] at hx
      by_cases hd : x ∈ deltaSet <;> [exact Or.inl ⟨hd, hx⟩; exact Or.inr hd]
    exact le_antisymm ((measure_mono hsub).trans ((measure_union_le _ _).trans
      (by rw [hnull, heqm_compl, add_zero]))) zero_le
  have hton := tonelli_extLogPotential_of_hasFiniteLogEnergy heqm_compl heqm_compl heqm_e
  obtain ⟨hae_φ, hint_φ, hfield⟩ := fieldIntegral_eq_integral_rep_of_lt_top hφ heqm_compl heqm_P
  have hae_l :
      ∀ᵐ x : ℝ ∂eqm, extLogPotential eqm (x : ℂ) < ⊤ ∧ ⊥ < extLogPotential eqm (x : ℂ) := by
    have hlt_ae : ∀ᵐ x : ℝ ∂eqm, ∫⁻ y, shiftedLogKernel x y ∂eqm < ⊤ :=
      ae_lt_top measurable_shiftedLogKernel.lintegral_prod_right'
        (by rw [← shiftedLogEnergy_eq_lintegral_lintegral]; exact heqm_e.ne)
    filter_upwards [mem_ae_iff.2 heqm_compl, hlt_ae] with x hx hlt
    exact ⟨(extLogPotential_lt_top_iff_lintegral_shiftedLogKernel heqm_compl hx).2 hlt,
      bot_lt_extLogPotential_of_compact isCompact_deltaSet heqm_compl (x : ℂ)⟩
  have hint_l : Integrable (fun x : ℝ ↦ (extLogPotential eqm (x : ℂ)).toReal) eqm := by
    have hint_prod := integrable_neg_log_abs_sub_prod_of_shiftedLogEnergy heqm_compl
      heqm_compl heqm_e
    refine hint_prod.integral_prod_left.congr ?_
    filter_upwards [hae_l] with x ⟨hlt, _⟩
    obtain ⟨_, _, heq⟩ := extLogPotential_eq_coe_logPotential_of_lt_top isCompact_deltaSet
      heqm_compl hlt
    rw [heq, EReal.toReal_coe, logPotential_def]
    refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
    dsimp only
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  intro x₀ hx₀
  by_contra hgt; push Not at hgt
  have hx₀_delta : x₀ ∈ deltaSet := heqm_supp.support_subset isClosed_deltaSet hx₀
  obtain ⟨r, hr, ε, hε, hball_lt⟩ : ∃ r > 0, ∃ ε > 0, ∀ x ∈ Metric.ball x₀ r ∩ deltaSet,
      ((m + ε : ℝ) : EReal) < extLogPotential eqm (x : ℂ) + φ x := by
    have hbot_x₀ : ⊥ < extLogPotential eqm (x₀ : ℂ) + φ x₀ := by
      have h1 := bot_lt_extLogPotential_of_compact isCompact_deltaSet heqm_compl (x₀ : ℂ)
      have h2 := hφ_bot x₀ hx₀_delta
      rcases eq_or_ne (extLogPotential eqm (x₀ : ℂ)) ⊤ with htop1 | hntop1 <;>
        rcases eq_or_ne (φ x₀) ⊤ with htop2 | hntop2
      · rw [htop1, htop2]; simp
      · rw [htop1, EReal.top_add_of_ne_bot h2.ne']; exact bot_lt_top
      · rw [htop2, EReal.add_top_of_ne_bot h1.ne']; exact bot_lt_top
      · rw [← EReal.coe_toReal hntop1 h1.ne', ← EReal.coe_toReal hntop2 h2.ne',
          ← EReal.coe_add]; exact EReal.bot_lt_coe _
    obtain ⟨ε, hε, hlt_ε⟩ : ∃ ε > 0,
        ((m + ε : ℝ) : EReal) < extLogPotential eqm (x₀ : ℂ) + φ x₀ := by
      rcases eq_or_ne (extLogPotential eqm (x₀ : ℂ) + φ x₀) ⊤ with htop | hntop
      · exact ⟨1, one_pos, htop ▸ EReal.coe_lt_top _⟩
      · set s : ℝ := (extLogPotential eqm (x₀ : ℂ) + φ x₀).toReal
        have hcoe : extLogPotential eqm (x₀ : ℂ) + φ x₀ = (s : EReal) :=
          (EReal.coe_toReal hntop hbot_x₀.ne').symm
        rw [hcoe, EReal.coe_lt_coe_iff] at hgt
        exact ⟨(s - m) / 2, by linarith, by rw [hcoe, EReal.coe_lt_coe_iff]; linarith⟩
    have hlsc := lowerSemicontinuousOn_extLogPotential_add_field hφ heqm_compl x₀ hx₀_delta
      ((m + ε : ℝ) : EReal) hlt_ε
    obtain ⟨r, hr, hmem⟩ := Metric.mem_nhdsWithin_iff.1 hlsc
    exact ⟨r, hr, ε, hε, fun x hx ↦ hmem hx⟩
  let B := Metric.ball x₀ r
  have hB_pos : 0 < eqm.real B := by
    have hpos : 0 < eqm B := by
      by_contra h0
      have h0' : eqm B = 0 := le_antisymm (not_lt.1 h0) zero_le
      exact Measure.mem_support_iff.1 hx₀ (Filter.eventually_smallSets.2
        ⟨B, isOpen_ball.mem_nhds (mem_ball_self hr),
          fun s hs hlt ↦ hlt.not_ge ((measure_mono hs).trans_eq h0')⟩)
    exact ENNReal.toReal_pos hpos.ne' (measure_ne_top eqm B)
  have hae_bound : ∀ᵐ x : ℝ ∂eqm,
      m + B.indicator (fun _ ↦ ε) x ≤ (extLogPotential eqm (x : ℂ)).toReal + (φ x).toReal := by
    filter_upwards [mem_ae_iff.2 heqm_compl, heqm_ae_ge, hae_l, hae_φ] with x hx hge ⟨hlt1, hbot1⟩
      ⟨hlt2, hbot2⟩
    set a : ℝ := (extLogPotential eqm (x : ℂ)).toReal
    set b : ℝ := (φ x).toReal
    have hsum_eq : extLogPotential eqm (x : ℂ) + φ x = ((a + b : ℝ) : EReal) := by
      rw [← EReal.coe_toReal hlt1.ne hbot1.ne', ← EReal.coe_toReal hlt2.ne hbot2.ne', EReal.coe_add]
    by_cases hxB : x ∈ B
    · rw [Set.indicator_of_mem hxB]
      have h1 := hball_lt x ⟨hxB, hx⟩
      rw [hsum_eq, EReal.coe_lt_coe_iff] at h1
      exact h1.le
    · rw [Set.indicator_of_notMem hxB, add_zero]
      rw [hsum_eq, EReal.coe_le_coe_iff] at hge
      exact hge
  have hint_ind_B : Integrable (B.indicator fun _ ↦ ε) eqm :=
    (integrable_indicator_iff measurableSet_ball).2
      (integrableOn_const (C := ε) (measure_ne_top eqm B))
  have hint_lhs : Integrable (fun x : ℝ ↦ m + B.indicator (fun _ ↦ ε) x) eqm :=
    (integrable_const m).add hint_ind_B
  have hint_rhs :
      Integrable (fun x : ℝ ↦ (extLogPotential eqm (x : ℂ)).toReal + (φ x).toReal) eqm :=
    hint_l.add hint_φ
  have hint_mono := integral_mono_ae hint_lhs hint_rhs hae_bound
  have hind1 : ∫ x : ℝ, (m + B.indicator (fun _ ↦ ε) x) ∂eqm = m * τ + ε * eqm.real B := by
    rw [integral_add (integrable_const m) hint_ind_B, integral_const, smul_eq_mul,
      heqm_supp.measureReal_univ, integral_indicator measurableSet_ball, setIntegral_const,
      smul_eq_mul]
    ring
  have hadd_int : ∫ x : ℝ, ((extLogPotential eqm (x : ℂ)).toReal + (φ x).toReal) ∂eqm =
      (∫ x : ℝ, (extLogPotential eqm (x : ℂ)).toReal ∂eqm) + ∫ x : ℝ, (φ x).toReal ∂eqm :=
    integral_add hint_l hint_φ
  rw [hind1, hadd_int, ← hton.1, ← logEnergy_def, ← hfield] at hint_mono
  have hm_eq : m * τ = logEnergy eqm + fieldIntegral φ eqm := by
    dsimp only [m, eqm]
    rw [eqConstant_def, mul_comm, ← mul_assoc, mul_inv_cancel₀ hτ.ne', one_mul]
  nlinarith

end Papers.arxiv_2501_09199
