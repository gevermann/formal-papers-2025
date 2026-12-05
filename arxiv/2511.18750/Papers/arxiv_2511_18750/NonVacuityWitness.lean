module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Samya Praharaj, Koulik Khamaru, "On
   Instability of Minimax Optimal Optimism-Based Bandit Algorithms", arXiv:2511.18750 (v1),
   https://arxiv.org/abs/2511.18750. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_18750.MossTable1
public import Papers.arxiv_2511_18750.MossTable2
public import Papers.arxiv_2511_18750.BatchedWeakLimits

import PaperLib.Probability.Concentration.GaussianLinearForm
import Mathlib.Probability.ProductMeasure
import TauCeti.Probability.Independence.InfinitePi

/-!
# Joint-Hypothesis Non-Vacuity Witnesses for `arXiv:2511.18750v1`

This module constructs explicit non-degenerate product-space instances demonstrating that all
joint hypotheses of the main instability theorems and Appendix B batched-bandit theorems are
simultaneously satisfiable:

* `witness_instability_anytimeMOSS_gaussian`: `K = 2` arms with standard normal `N(0, 1)` rewards,
  uniform tie-breaking, and `ucbAnytimeMOSS` satisfying `(A1)`–`(A3)` and violating stability.
* `witness_instability_anytimeKLSwitch_bounded01`: `K = 2` arms with symmetric Bernoulli
  `{0, 1}` rewards satisfying `HasKLMeanPinsker`, `[0, 1]` support, positive variance, and
  instability for `ucbAnytimeKLSwitch`.
* `witness_instability_anytimeKLSwitch_expFamily`: `K = 2` arms instantiated as a canonical
  1-parameter exponential family at interior parameter `θ₀ = 0`, satisfying all hypotheses of
  `cor_instab_AnytimeKLSwitch_expFamily`.
* `witness_batched_bandits_gaussian`: `2`-arm standard normal batched bandit space jointly
  satisfying all hypotheses of `lemma_batched_unstable` and the weak-convergence limits
  `etc_arm0_tendstoInDistribution`, `ucb_arm0_tendstoInDistribution`, and
  `thompson_arm0_tendstoInDistribution`.

## Main declarations

* `Papers.«arxiv-2511.18750».witness_instability_anytimeMOSS_gaussian`
* `Papers.«arxiv-2511.18750».witness_instability_anytimeKLSwitch_bounded01`
* `Papers.«arxiv-2511.18750».witness_instability_anytimeKLSwitch_expFamily`
* `Papers.«arxiv-2511.18750».witness_batched_bandits_gaussian`
-/

public section

open Filter MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2511_18750

section NonVacuityWitnesses

private lemma iIndepFun_prod_fst {Ω₁ Ω₂ ι α : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    [MeasurableSpace α] {P₁ : Measure Ω₁} {P₂ : Measure Ω₂} [IsProbabilityMeasure P₂]
    {f : ι → Ω₁ → α} (hf : iIndepFun f P₁) (hfm : ∀ i, Measurable (f i)) :
    iIndepFun (fun i (ω : Ω₁ × Ω₂) ↦ f i ω.1) (P₁.prod P₂) := by
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro S sets hsets
  have hmap : ∀ s : Set Ω₁, MeasurableSet s → (P₁.prod P₂) (Prod.fst ⁻¹' s) = P₁ s := fun s hs ↦ by
    rw [← Measure.map_apply measurable_fst hs, Measure.map_fst_prod, measure_univ, one_smul]
  have hEq : (⋂ i ∈ S, (fun ω : Ω₁ × Ω₂ ↦ f i ω.1) ⁻¹' sets i) =
      Prod.fst ⁻¹' (⋂ i ∈ S, f i ⁻¹' sets i) := by ext; simp
  calc (P₁.prod P₂) (⋂ i ∈ S, (fun ω : Ω₁ × Ω₂ ↦ f i ω.1) ⁻¹' sets i)
      = P₁ (⋂ i ∈ S, f i ⁻¹' sets i) :=
          hEq ▸ hmap _ (.biInter S.countable_toSet fun i hi ↦ (hsets i hi).preimage (hfm i))
    _ = ∏ i ∈ S, P₁ (f i ⁻¹' sets i) := iIndepFun_iff_measure_inter_preimage_eq_mul.mp hf S hsets
    _ = ∏ i ∈ S, (P₁.prod P₂) ((fun ω : Ω₁ × Ω₂ ↦ f i ω.1) ⁻¹' sets i) :=
        Finset.prod_congr rfl fun i hi ↦ (hmap _ ((hsets i hi).preimage (hfm i))).symm

private lemma iIndepFun_prod_snd {Ω₁ Ω₂ ι α : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    [MeasurableSpace α] {P₁ : Measure Ω₁} [IsProbabilityMeasure P₁] {P₂ : Measure Ω₂}
    [IsProbabilityMeasure P₂] {g : ι → Ω₂ → α} (hg : iIndepFun g P₂)
    (hgm : ∀ i, Measurable (g i)) :
    iIndepFun (fun i (ω : Ω₁ × Ω₂) ↦ g i ω.2) (P₁.prod P₂) := by
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro S sets hsets
  have hmap : ∀ s : Set Ω₂, MeasurableSet s → (P₁.prod P₂) (Prod.snd ⁻¹' s) = P₂ s := fun s hs ↦ by
    rw [← Measure.map_apply measurable_snd hs, Measure.map_snd_prod, measure_univ, one_smul]
  have hEq : (⋂ i ∈ S, (fun ω : Ω₁ × Ω₂ ↦ g i ω.2) ⁻¹' sets i) =
      Prod.snd ⁻¹' (⋂ i ∈ S, g i ⁻¹' sets i) := by ext; simp
  calc (P₁.prod P₂) (⋂ i ∈ S, (fun ω : Ω₁ × Ω₂ ↦ g i ω.2) ⁻¹' sets i)
      = P₂ (⋂ i ∈ S, g i ⁻¹' sets i) :=
          hEq ▸ hmap _ (.biInter S.countable_toSet fun i hi ↦ (hsets i hi).preimage (hgm i))
    _ = ∏ i ∈ S, P₂ (g i ⁻¹' sets i) := iIndepFun_iff_measure_inter_preimage_eq_mul.mp hg S hsets
    _ = ∏ i ∈ S, (P₁.prod P₂) ((fun ω : Ω₁ × Ω₂ ↦ g i ω.2) ⁻¹' sets i) :=
        Finset.prod_congr rfl fun i hi ↦ (hmap _ ((hsets i hi).preimage (hgm i))).symm

private lemma bandit_product_space (K : ℕ) (ν : Measure ℝ) [IsProbabilityMeasure ν] :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (tape : Fin K → ℕ → Ω → ℝ) (tie : ℕ → Ω → TiePriority K),
      (∀ s, Measurable (tie s)) ∧
      (∀ b j, HasLaw (tape b j) ν P) ∧ (∀ s, HasLaw (tie s) (unifPermMeasure K) P) ∧
      iIndepFun (fun p : Fin K × ℕ ↦ tape p.1 p.2) P ∧ iIndepFun tie P ∧
      Indep (⨆ s, MeasurableSpace.comap (tie s) inferInstance)
        (⨆ p : Fin K × ℕ, MeasurableSpace.comap (tape p.1 p.2) inferInstance) P := by
  let Ω₁ := Fin K × ℕ → ℝ
  let Ω₂ := ℕ → TiePriority K
  let Ω := Ω₁ × Ω₂
  let P₁ : Measure Ω₁ := Measure.infinitePi fun _ ↦ ν
  let P₂ : Measure Ω₂ := Measure.infinitePi fun _ ↦ unifPermMeasure K
  let P : Measure Ω := P₁.prod P₂
  let tape : Fin K → ℕ → Ω → ℝ := fun b j ω ↦ ω.1 (b, j)
  let tie : ℕ → Ω → TiePriority K := fun s ω ↦ ω.2 s
  have htape_m : ∀ b j, Measurable (tape b j) :=
    fun b j ↦ (measurable_pi_apply (b, j)).comp measurable_fst
  have htie_m : ∀ s, Measurable (tie s) := fun s ↦ (measurable_pi_apply s).comp measurable_snd
  have htape_law : ∀ b j, HasLaw (tape b j) ν P := fun b j ↦
    ⟨(htape_m b j).aemeasurable, by
      change P.map ((fun x : Ω₁ ↦ x (b, j)) ∘ Prod.fst) = ν
      rw [← Measure.map_map (measurable_pi_apply (b, j)) measurable_fst, Measure.map_fst_prod,
        measure_univ, one_smul, Measure.infinitePi_map_eval]⟩
  have htie_law : ∀ s, HasLaw (tie s) (unifPermMeasure K) P := fun s ↦
    ⟨(htie_m s).aemeasurable, by
      change P.map ((fun y : Ω₂ ↦ y s) ∘ Prod.snd) = unifPermMeasure K
      rw [← Measure.map_map (measurable_pi_apply s) measurable_snd, Measure.map_snd_prod,
        measure_univ, one_smul, Measure.infinitePi_map_eval]⟩
  have ht1 := TauCeti.Probability.iIndepFun_eval_infinitePi (fun _ : Fin K × ℕ ↦ ν)
  have ht2 := TauCeti.Probability.iIndepFun_eval_infinitePi (fun _ : ℕ ↦ unifPermMeasure K)
  have hjoint_indep : Indep (⨆ s, MeasurableSpace.comap (tie s) inferInstance)
      (⨆ p : Fin K × ℕ, MeasurableSpace.comap (tape p.1 p.2) inferInstance) P := by
    have hind : IndepFun (Prod.snd : Ω → Ω₂) (Prod.fst : Ω → Ω₁) P :=
      (@indepFun_prod Ω₁ Ω₂ _ _ P₁ P₂ _ _ Ω₁ Ω₂ _ _ id id measurable_id measurable_id).symm
    rw [IndepFun_iff_Indep] at hind
    refine indep_of_indep_of_le hind (iSup_le fun s ↦ ?_) (iSup_le fun p ↦ ?_)
    · change MeasurableSpace.comap ((fun y : Ω₂ ↦ y s) ∘ Prod.snd) inferInstance ≤ _
      rw [← MeasurableSpace.comap_comp]
      exact MeasurableSpace.comap_mono (measurable_iff_comap_le.mp (measurable_pi_apply s))
    · change MeasurableSpace.comap ((fun x : Ω₁ ↦ x p) ∘ Prod.fst) inferInstance ≤ _
      rw [← MeasurableSpace.comap_comp]
      exact MeasurableSpace.comap_mono (measurable_iff_comap_le.mp (measurable_pi_apply p))
  exact ⟨Ω, inferInstance, P, inferInstance, tape, tie, htie_m, htape_law, htie_law,
    iIndepFun_prod_fst ht1 measurable_pi_apply, iIndepFun_prod_snd ht2 measurable_pi_apply,
    hjoint_indep⟩

/-- Symmetric Bernoulli `{0, 1}` probability measure used as a non-degenerate bounded and
exponential-family reward witness. -/
private noncomputable def rademacher01 : Measure ℝ :=
  (1 / 2 : ℝ≥0∞) • Measure.dirac 0 + (1 / 2 : ℝ≥0∞) • Measure.dirac 1

private instance : IsProbabilityMeasure rademacher01 where
  measure_univ := by
    simp [rademacher01, ← two_mul, ENNReal.mul_inv_cancel]

private lemma rademacher01_ae_mem_Icc : ∀ᵐ x ∂rademacher01, x ∈ Set.Icc (0 : ℝ) 1 := by
  rw [ae_iff]
  simp [rademacher01, Set.mem_Icc]

private lemma rademacher01_variance_pos : 0 < √(variance id rademacher01) := by
  refine Real.sqrt_pos.mpr ?_
  have hint_id : Integrable (fun x : ℝ ↦ x) rademacher01 :=
    Integrable.of_mem_Icc 0 1 aemeasurable_id rademacher01_ae_mem_Icc
  have hmean : ∫ x, x ∂rademacher01 = 1 / 2 := by
    rw [rademacher01, integral_add_measure hint_id.left_of_add_measure
        hint_id.right_of_add_measure,
      integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac]
    norm_num
  have hint_sq : Integrable (fun x : ℝ ↦ (x - 1 / 2) ^ 2) rademacher01 :=
    Integrable.of_mem_Icc 0 1 (by fun_prop) (rademacher01_ae_mem_Icc.mono fun x hx ↦
      ⟨sq_nonneg _, by nlinarith [hx.1, hx.2]⟩)
  have hvar : variance id rademacher01 = ∫ x, (x - 1 / 2) ^ 2 ∂rademacher01 := by
    rw [variance_eq_integral aemeasurable_id]
    simp only [id_eq, hmean]
  rw [hvar, rademacher01, integral_add_measure hint_sq.left_of_add_measure
      hint_sq.right_of_add_measure,
    integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac]
  norm_num

/-- **Joint-hypothesis non-vacuity witness for `thm_Instability` / `thm_anytime_instability` /
`cor_instab_AnytimeMOSS`**: on a concrete `2`-arm product space with standard normal `N(0, 1)`
rewards and uniform tie-breaking, all standing and structural hypotheses `(A1)`–`(A3)` hold
simultaneously and `ucbAnytimeMOSS` is provably unstable. -/
theorem witness_instability_anytimeMOSS_gaussian :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (ν : Measure ℝ) (_ : IsProbabilityMeasure ν)
      (tape : Fin 2 → ℕ → Ω → ℝ) (tie : ℕ → Ω → TiePriority 2),
      HasSubgaussianMGF (fun x ↦ x - 0) 1 ν ∧ 0 < √(variance id ν) ∧
      IsMeasurableUCB (ucbAnytimeMOSS (K := 2)) ∧
      IsSymmetricUCB (ucbAnytimeMOSS (K := 2)) ∧
      IsHorizonIndepUCB (ucbAnytimeMOSS (K := 2)) ∧
      IsNonPulledAntitone (ucbVanillaMOSS (K := 2)) ∧
      HasTailSandwich (ucbAnytimeMOSS (K := 2)) 0 (√(Real.log (4 * (2 : ℝ)))) (4 * 2 ^ 2) ∧
      (∀ s, Measurable (tie s)) ∧ (∀ b j, HasLaw (tape b j) ν P) ∧
      (∀ s, HasLaw (tie s) (unifPermMeasure 2) P) ∧
      iIndepFun (fun p : Fin 2 × ℕ ↦ tape p.1 p.2) P ∧ iIndepFun tie P ∧
      Indep (⨆ s, MeasurableSpace.comap (tie s) inferInstance)
        (⨆ p : Fin 2 × ℕ, MeasurableSpace.comap (tape p.1 p.2) inferInstance) P ∧
      ¬ IsStableBandit P
        (fun T a ω ↦ pullCount (runOptimismAct ucbAnytimeMOSS T tape tie) a T ω) := by
  obtain ⟨Ω, _, P, _, tape, tie, htie_m, htape_law, htie_law, htape_ind, htie_ind, hjoint⟩ :=
    bandit_product_space 2 (gaussianReal 0 1)
  have hwit := gaussianLinearForm_stdNormal_witness
  have hsubG : HasSubgaussianMGF (fun x : ℝ ↦ x - 0) 1 (gaussianReal 0 1) := by
    simpa only [sub_zero] using (show HasSubgaussianMGF (fun x : ℝ ↦ x) 1 _ from hwit.1)
  have hσ_pos : 0 < √(variance id (gaussianReal 0 1)) := by simp [hwit.2.1]
  exact ⟨Ω, inferInstance, P, inferInstance, gaussianReal 0 1, inferInstance, tape, tie,
    hsubG, hσ_pos, ucbAnytimeMOSS_isMeasurableUCB, ucbAnytimeMOSS_isSymmetricUCB,
    ucbAnytimeMOSS_isHorizonIndepUCB, ucbVanillaMOSS_isNonPulledAntitone,
    ucbAnytimeMOSS_hasTailSandwich,
    htie_m, htape_law, htie_law, htape_ind, htie_ind, hjoint,
    cor_instab_AnytimeMOSS (by decide) hsubG hσ_pos htie_m htape_law htie_law htape_ind
      htie_ind hjoint⟩

/-- **Joint-hypothesis non-vacuity witness for `[0, 1]`-bounded Table 2 instability**: on a
concrete `2`-arm product space with symmetric Bernoulli `{0, 1}` rewards, all hypotheses of
`cor_instab_AnytimeKLSwitch_bounded01` hold simultaneously and `ucbAnytimeKLSwitch` is provably
unstable. -/
theorem witness_instability_anytimeKLSwitch_bounded01 :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (ν : Measure ℝ) (_ : IsProbabilityMeasure ν)
      (tape : Fin 2 → ℕ → Ω → ℝ) (tie : ℕ → Ω → TiePriority 2),
      (∀ᵐ x ∂ν, x ∈ Set.Icc (0 : ℝ) 1) ∧ 0 < √(variance id ν) ∧
      HasKLMeanPinsker (Set.Icc (0 : ℝ) 1) bernoulliKL 2 ∧
      (∀ s, Measurable (tie s)) ∧ (∀ b j, HasLaw (tape b j) ν P) ∧
      (∀ s, HasLaw (tie s) (unifPermMeasure 2) P) ∧
      iIndepFun (fun p : Fin 2 × ℕ ↦ tape p.1 p.2) P ∧ iIndepFun tie P ∧
      Indep (⨆ s, MeasurableSpace.comap (tie s) inferInstance)
        (⨆ p : Fin 2 × ℕ, MeasurableSpace.comap (tape p.1 p.2) inferInstance) P ∧
      ¬ IsStableBandit P
        (fun T a ω ↦ pullCount
          (runOptimismAct (ucbAnytimeKLSwitch (Set.Icc 0 1) bernoulliKL) T tape tie) a T ω) := by
  obtain ⟨Ω, _, P, _, tape, tie, htie_m, htape_law, htie_law, htape_ind, htie_ind, hjoint⟩ :=
    bandit_product_space 2 rademacher01
  exact ⟨Ω, inferInstance, P, inferInstance, rademacher01, inferInstance, tape, tie,
    rademacher01_ae_mem_Icc, rademacher01_variance_pos, hasKLMeanPinsker_bernoulliKL,
    htie_m, htape_law, htie_law, htape_ind, htie_ind, hjoint,
    cor_instab_AnytimeKLSwitch_bounded01 (by decide) rademacher01_ae_mem_Icc
      rademacher01_variance_pos htie_m htape_law htie_law htape_ind htie_ind hjoint⟩

/-- **Joint-hypothesis non-vacuity witness for canonical exponential-family Table 2 instability**:
on a concrete `2`-arm product space with tilted Bernoulli exponential family (`Θ = (-1, 1)`,
`θ₀ = 0`), all hypotheses of `cor_instab_AnytimeKLSwitch_expFamily` hold simultaneously and
`ucbAnytimeKLSwitch` is provably unstable. -/
theorem witness_instability_anytimeKLSwitch_expFamily :
    ∃ (α : Type) (_ : MeasurableSpace α) (μ₀ : Measure α) (_ : NeZero μ₀)
      (X : α → ℝ) (Θ : Set ℝ) (θ₀ : ℝ)
      (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (ν : Measure ℝ) (_ : IsProbabilityMeasure ν)
      (tape : Fin 2 → ℕ → Ω → ℝ) (tie : ℕ → Ω → TiePriority 2),
      Convex ℝ Θ ∧ Θ ⊆ interior (integrableExpSet X μ₀) ∧
      (∀ θ ∈ Θ, variance X (μ₀.tilted (θ * X ·)) ≤ 1) ∧
      θ₀ ∈ interior Θ ∧ HasLaw X ν (μ₀.tilted (θ₀ * X ·)) ∧
      ¬ IsStableBandit P
        (fun T a ω ↦ pullCount (runOptimismAct (ucbAnytimeKLSwitch
          ((fun θ ↦ ∫ ω, X ω ∂(μ₀.tilted (θ * X ·))) '' Θ)
          (expFamilyKL X μ₀ Θ)) T tape tie) a T ω) := by
  obtain ⟨Ω, _, P, _, tape, tie, htie_m, htape_law, htie_law, htape_ind, htie_ind, hjoint⟩ :=
    bandit_product_space 2 rademacher01
  have htilt0 : rademacher01.tilted ((0 : ℝ) * id ·) = rademacher01 := by
    simp [Measure.tilted]
  have hlaw : HasLaw (id : ℝ → ℝ) rademacher01 (rademacher01.tilted ((0 : ℝ) * id ·)) := by
    rw [htilt0]; exact HasLaw.id
  have hint_univ : integrableExpSet (id : ℝ → ℝ) rademacher01 = Set.univ := by
    ext θ; simp only [integrableExpSet, Set.mem_ofPred_eq, mem_univ, iff_true]
    refine Integrable.of_mem_Icc 0 (Real.exp |θ|) (by fun_prop) ?_
    filter_upwards [rademacher01_ae_mem_Icc] with x hx
    refine ⟨Real.exp_nonneg _, Real.exp_le_exp.mpr ?_⟩
    calc θ * x ≤ |θ * x| := le_abs_self _
      _ = |θ| * |x| := abs_mul θ x
      _ ≤ |θ| * 1 := mul_le_mul_of_nonneg_left
          (by rw [abs_of_nonneg hx.1]; exact hx.2) (abs_nonneg θ)
      _ = |θ| := mul_one _
  have hΘ_sub : Set.Ioo (-1 : ℝ) 1 ⊆ interior (integrableExpSet (id : ℝ → ℝ) rademacher01) := by
    rw [hint_univ, interior_univ]; exact Set.subset_univ _
  have hV_ub : ∀ θ ∈ Set.Ioo (-1 : ℝ) 1,
      variance (id : ℝ → ℝ) (rademacher01.tilted (θ * id ·)) ≤ 1 := by
    intro θ _
    have hint_θ : Integrable (fun x : ℝ ↦ Real.exp (θ * id x)) rademacher01 := by
      have : θ ∈ integrableExpSet (id : ℝ → ℝ) rademacher01 := by rw [hint_univ]; trivial
      exact this
    have hprob : IsProbabilityMeasure (rademacher01.tilted (θ * id ·)) :=
      isProbabilityMeasure_tilted hint_θ
    have hsupp_t : ∀ᵐ x ∂(rademacher01.tilted (θ * id ·)), x ∈ Set.Icc (0 : ℝ) 1 := by
      rw [Measure.tilted, ae_iff]
      have hnull : rademacher01 (Set.Icc (0 : ℝ) 1)ᶜ = 0 := ae_iff.mp rademacher01_ae_mem_Icc
      change (rademacher01.withDensity _) (Set.Icc (0 : ℝ) 1)ᶜ = 0
      rw [withDensity_apply _ measurableSet_Icc.compl]
      exact setLIntegral_measure_zero _ _ hnull
    let m : ℝ := ∫ x, x ∂(rademacher01.tilted (θ * id ·))
    have hint_id : Integrable (fun x : ℝ ↦ x) (rademacher01.tilted (θ * id ·)) :=
      Integrable.of_mem_Icc 0 1 aemeasurable_id hsupp_t
    have hm_nn : 0 ≤ m := integral_nonneg_of_ae (hsupp_t.mono fun _ hx ↦ hx.1)
    have hm_le1 : m ≤ 1 := by
      have h1 := integral_mono_ae hint_id (integrable_const (1 : ℝ))
        (hsupp_t.mono fun _ hx ↦ hx.2)
      rw [integral_const, probReal_univ] at h1
      simpa [m] using h1
    have hvar_eq : variance (id : ℝ → ℝ) (rademacher01.tilted (θ * id ·)) =
        ∫ x, (x - m) ^ 2 ∂(rademacher01.tilted (θ * id ·)) := by
      rw [variance_eq_integral aemeasurable_id]; rfl
    rw [hvar_eq]
    have hint_sq : Integrable (fun x : ℝ ↦ (x - m) ^ 2) (rademacher01.tilted (θ * id ·)) :=
      Integrable.of_mem_Icc 0 1 (by fun_prop) (hsupp_t.mono fun x hx ↦
        ⟨sq_nonneg _, by
          have hdiff : |x - m| ≤ 1 := abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩
          nlinarith [sq_abs (x - m), abs_nonneg (x - m)]⟩)
    have hle1 : ∫ x, (x - m) ^ 2 ∂(rademacher01.tilted (θ * id ·)) ≤
        ∫ _ : ℝ, (1 : ℝ) ∂(rademacher01.tilted (θ * id ·)) := by
      refine integral_mono_ae hint_sq (integrable_const 1) ?_
      filter_upwards [hsupp_t] with x hx
      have hdiff : |x - m| ≤ 1 := abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩
      nlinarith [sq_abs (x - m), abs_nonneg (x - m)]
    rw [integral_const, probReal_univ] at hle1
    simpa using hle1
  obtain ⟨_, _, _, hsubG⟩ :=
    mem_Ioo_and_hasSubgaussianMGF_of_mem_Icc rademacher01_ae_mem_Icc rademacher01_variance_pos
  exact ⟨ℝ, inferInstance, rademacher01, inferInstance, id, Set.Ioo (-1) 1, 0,
    Ω, inferInstance, P, inferInstance, rademacher01, inferInstance, tape, tie,
    convex_Ioo (-1) 1, hΘ_sub, hV_ub, by simp [interior_Ioo], hlaw,
    cor_instab_AnytimeKLSwitch_expFamily (by decide) (convex_Ioo (-1) 1) hΘ_sub zero_lt_one hV_ub
      (by simp [interior_Ioo]) hlaw hsubG rademacher01_variance_pos htie_m htape_law htie_law
      htape_ind htie_ind hjoint⟩

/-- **Joint-hypothesis non-vacuity witness for Appendix B batched bandits**: on a concrete `2`-arm
standard normal batched-bandit product space, all hypotheses of `lemma_batched_unstable` and the
three weak-convergence theorems (`etc_arm0_tendstoInDistribution`, `ucb_arm0_tendstoInDistribution`,
`thompson_arm0_tendstoInDistribution`) hold simultaneously. -/
theorem witness_batched_bandits_gaussian :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (ep1Act : ℕ → Ω → Fin 2) (tape : Fin 2 → ℕ → Ω → ℝ) (U : ℕ → Ω → ℝ),
      (¬ IsStableBandit P
        (fun T a ω ↦ pullCount (batchedAct (etcProb2 (1 / 2) tape ep1Act) ep1Act U T) a T ω)) ∧
      (¬ IsStableBandit P
        (fun T a ω ↦ pullCount
          (batchedAct (batchedUCBProb2 (3 / 4) tape ep1Act) ep1Act U T) a T ω)) ∧
      (¬ IsStableBandit P
        (fun T a ω ↦ pullCount
          (batchedAct (thompsonProb2 (1 / 4) (3 / 4) tape ep1Act) ep1Act U T) a T ω)) ∧
      TendstoInDistribution
        (fun (T : ℕ) ω ↦
          √(pullCount (batchedAct (etcProb2 (1 / 2) tape ep1Act) ep1Act U T) 0 T ω : ℝ) *
            (empMean tape (batchedAct (etcProb2 (1 / 2) tape ep1Act) ep1Act U T) 0 T ω - 0) / 1)
        atTop (etcLimitRV (1 / 2)) (fun _ ↦ P) (stdGaussian (EuclideanSpace ℝ (Fin 4))) ∧
      TendstoInDistribution
        (fun (T : ℕ) ω ↦
          √(pullCount (batchedAct (batchedUCBProb2 (3 / 4) tape ep1Act) ep1Act U T) 0 T ω : ℝ) *
            (empMean tape (batchedAct (batchedUCBProb2 (3 / 4) tape ep1Act) ep1Act U T)
              0 T ω - 0) / 1)
        atTop (ucbLimitRV (3 / 4)) (fun _ ↦ P) (stdGaussian (EuclideanSpace ℝ (Fin 4))) ∧
      TendstoInDistribution
        (fun (T : ℕ) ω ↦
          √(pullCount (batchedAct (thompsonProb2 (1 / 4) (3 / 4) tape ep1Act) ep1Act U T)
              0 T ω : ℝ) *
            (empMean tape (batchedAct (thompsonProb2 (1 / 4) (3 / 4) tape ep1Act) ep1Act U T)
              0 T ω - 0))
        atTop (thompsonLimitRV (1 / 4) (3 / 4)) (fun _ ↦ P)
        (stdGaussian (EuclideanSpace ℝ (Fin 4))) := by
  let Ω₁ := ℕ → TiePriority 2
  let Ω₂ := Fin 2 × ℕ → ℝ
  let Ω₃ := ℕ → ℝ
  let Ω := Ω₁ × (Ω₂ × Ω₃)
  let P₁ : Measure Ω₁ := Measure.infinitePi fun _ ↦ unifPermMeasure 2
  let P₂ : Measure Ω₂ := Measure.infinitePi fun _ ↦ gaussianReal 0 1
  let P₃ : Measure Ω₃ := Measure.infinitePi fun _ ↦ uniformMeasure 0 1
  let P : Measure Ω := P₁.prod (P₂.prod P₃)
  let ep1Act : ℕ → Ω → Fin 2 := fun s ω ↦ (ω.1 s).1 0
  let tape : Fin 2 → ℕ → Ω → ℝ := fun a j ω ↦ ω.2.1 (a, j)
  let U : ℕ → Ω → ℝ := fun j ω ↦ ω.2.2 j
  have hproj0 : Measurable (fun p : TiePriority 2 ↦ p.1 0) :=
    (measurable_pi_apply (0 : Fin 2)).comp measurable_subtype_coe
  have hep1_m : ∀ s, Measurable (ep1Act s) :=
    fun s ↦ hproj0.comp ((measurable_pi_apply s).comp measurable_fst)
  have htape_m : ∀ a j, Measurable (tape a j) :=
    fun a j ↦ ((measurable_pi_apply (a, j)).comp measurable_fst).comp measurable_snd
  have hU_m : ∀ j, Measurable (U j) :=
    fun j ↦ ((measurable_pi_apply j).comp measurable_snd).comp measurable_snd
  have hep1_law : ∀ s, P.real {ω | ep1Act s ω = 0} = 1 / 2 := fun s ↦ by
    have hpre : {ω : Ω | ep1Act s ω = 0} =
        Prod.fst ⁻¹' ((fun x : Ω₁ ↦ (x s).1 0) ⁻¹' {(0 : Fin 2)}) := by
      ext ω; simp [ep1Act]
    have hm1 : Measurable (fun x : Ω₁ ↦ (x s).1 0) := hproj0.comp (measurable_pi_apply s)
    rw [hpre, ← map_measureReal_apply measurable_fst (hm1 (measurableSet_singleton (0 : Fin 2))),
      Measure.map_fst_prod, measure_univ, one_smul]
    have hmap : P₁.map (fun x : Ω₁ ↦ x s) = unifPermMeasure 2 := Measure.infinitePi_map_eval _ s
    rw [show ((fun x : Ω₁ ↦ (x s).1 0) ⁻¹' {(0 : Fin 2)}) =
        (fun x : Ω₁ ↦ x s) ⁻¹' ((fun p : TiePriority 2 ↦ p.1 0) ⁻¹' {(0 : Fin 2)}) from rfl,
      ← map_measureReal_apply (measurable_pi_apply s)
        (hproj0 (measurableSet_singleton (0 : Fin 2))),
      hmap]
    simp only [Measure.real, unifPermMeasure_def, smul_apply, smul_eq_mul,
      Measure.count_apply_finite _ (Set.toFinite _)]
    have hcard_all : Fintype.card (TiePriority 2) = 2 := by decide
    have hcard_zero :
        (Set.toFinite ((fun p : TiePriority 2 ↦ p.1 0) ⁻¹' ({0} : Set (Fin 2)))).toFinset.card =
          1 := by
      have hset : ((fun p : TiePriority 2 ↦ p.1 0) ⁻¹' ({0} : Set (Fin 2))) =
          {p : TiePriority 2 | p.1 0 = 0} := rfl
      simp_rw [hset, Set.toFinite_toFinset, Set.toFinset_ofPred]
      decide
    rw [hcard_all, hcard_zero]
    norm_num
  have htape_law : ∀ a j, HasLaw (tape a j) (gaussianReal 0 1) P := fun a j ↦
    ⟨(htape_m a j).aemeasurable, by
      change P.map (((fun x : Ω₂ ↦ x (a, j)) ∘ Prod.fst) ∘ Prod.snd) = gaussianReal 0 1
      rw [← Measure.map_map ((measurable_pi_apply (a, j)).comp measurable_fst) measurable_snd,
        Measure.map_snd_prod, measure_univ, one_smul,
        ← Measure.map_map (measurable_pi_apply (a, j)) measurable_fst, Measure.map_fst_prod,
        measure_univ, one_smul, Measure.infinitePi_map_eval]⟩
  have hU_law : ∀ j, HasLaw (U j) (uniformMeasure 0 1) P := fun j ↦
    ⟨(hU_m j).aemeasurable, by
      change P.map (((fun x : Ω₃ ↦ x j) ∘ Prod.snd) ∘ Prod.snd) = uniformMeasure 0 1
      rw [← Measure.map_map ((measurable_pi_apply j).comp measurable_snd) measurable_snd,
        Measure.map_snd_prod, measure_univ, one_smul,
        ← Measure.map_map (measurable_pi_apply j) measurable_snd, Measure.map_snd_prod,
        measure_univ, one_smul, Measure.infinitePi_map_eval]⟩
  have hep1_ind : iIndepFun ep1Act P :=
    (iIndepFun_prod_fst
      (TauCeti.Probability.iIndepFun_eval_infinitePi (fun _ : ℕ ↦ unifPermMeasure 2))
      measurable_pi_apply).comp (fun (_ : ℕ) (p : TiePriority 2) ↦ p.1 0) (fun _ ↦ hproj0)
  have htape_ind : iIndepFun (fun p : Fin 2 × ℕ ↦ tape p.1 p.2) P :=
    iIndepFun_prod_snd
      (iIndepFun_prod_fst (TauCeti.Probability.iIndepFun_eval_infinitePi _) measurable_pi_apply)
      fun p ↦ (measurable_pi_apply p).comp measurable_fst
  have hU_ind : iIndepFun U P :=
    iIndepFun_prod_snd
      (iIndepFun_prod_snd (TauCeti.Probability.iIndepFun_eval_infinitePi _) measurable_pi_apply)
      fun j ↦ (measurable_pi_apply j).comp measurable_snd
  have hind_1_23 : Indep (⨆ s, MeasurableSpace.comap (ep1Act s) inferInstance)
      ((⨆ p : Fin 2 × ℕ, MeasurableSpace.comap (tape p.1 p.2) inferInstance) ⊔
        (⨆ j, MeasurableSpace.comap (U j) inferInstance)) P := by
    have hind : IndepFun (Prod.fst : Ω → Ω₁) (Prod.snd : Ω → Ω₂ × Ω₃) P :=
      @indepFun_prod Ω₁ (Ω₂ × Ω₃) _ _ P₁ (P₂.prod P₃) _ _ Ω₁ (Ω₂ × Ω₃) _ _ id id
        measurable_id measurable_id
    rw [IndepFun_iff_Indep] at hind
    refine indep_of_indep_of_le hind (iSup_le fun s ↦ ?_)
      (sup_le (iSup_le fun p ↦ ?_) (iSup_le fun j ↦ ?_))
    · change MeasurableSpace.comap (((fun p : TiePriority 2 ↦ p.1 0) ∘ (fun x : Ω₁ ↦ x s)) ∘
        Prod.fst) inferInstance ≤ _
      rw [← MeasurableSpace.comap_comp]
      exact MeasurableSpace.comap_mono
        (measurable_iff_comap_le.mp (hproj0.comp (measurable_pi_apply s)))
    · change MeasurableSpace.comap (((fun x : Ω₂ ↦ x p) ∘ Prod.fst) ∘ Prod.snd) inferInstance ≤ _
      rw [← MeasurableSpace.comap_comp]
      exact MeasurableSpace.comap_mono
        (measurable_iff_comap_le.mp ((measurable_pi_apply p).comp measurable_fst))
    · change MeasurableSpace.comap (((fun x : Ω₃ ↦ x j) ∘ Prod.snd) ∘ Prod.snd) inferInstance ≤ _
      rw [← MeasurableSpace.comap_comp]
      exact MeasurableSpace.comap_mono
        (measurable_iff_comap_le.mp ((measurable_pi_apply j).comp measurable_snd))
  have hind_2_3 : Indep (⨆ p : Fin 2 × ℕ, MeasurableSpace.comap (tape p.1 p.2) inferInstance)
      (⨆ j, MeasurableSpace.comap (U j) inferInstance) P := by
    have hind : IndepFun (Prod.fst : Ω₂ × Ω₃ → Ω₂) (Prod.snd : Ω₂ × Ω₃ → Ω₃) (P₂.prod P₃) :=
      indepFun_prod measurable_id measurable_id
    have hmp : MeasurePreserving (Prod.snd : Ω → Ω₂ × Ω₃) P (P₂.prod P₃) :=
      measurePreserving_snd
    have hind' : IndepFun (Prod.fst ∘ Prod.snd : Ω → Ω₂) (Prod.snd ∘ Prod.snd : Ω → Ω₃) P := by
      rw [indepFun_iff_map_prod_eq_prod_map_map
        (measurable_fst.comp measurable_snd).aemeasurable
        (measurable_snd.comp measurable_snd).aemeasurable]
      change P.map ((fun q : Ω₂ × Ω₃ ↦ (q.1, q.2)) ∘ Prod.snd) =
        (P.map (Prod.fst ∘ Prod.snd)).prod (P.map (Prod.snd ∘ Prod.snd))
      rw [← Measure.map_map (measurable_fst.prodMk measurable_snd) measurable_snd, hmp.map_eq,
        ← Measure.map_map measurable_fst measurable_snd, hmp.map_eq,
        ← Measure.map_map measurable_snd measurable_snd, hmp.map_eq]
      exact (indepFun_iff_map_prod_eq_prod_map_map measurable_fst.aemeasurable
        measurable_snd.aemeasurable).mp hind
    rw [IndepFun_iff_Indep] at hind'
    refine indep_of_indep_of_le hind' (iSup_le fun p ↦ ?_) (iSup_le fun j ↦ ?_)
    · change MeasurableSpace.comap ((fun x : Ω₂ ↦ x p) ∘ (Prod.fst ∘ Prod.snd)) inferInstance ≤ _
      rw [← MeasurableSpace.comap_comp]
      exact MeasurableSpace.comap_mono (measurable_iff_comap_le.mp (measurable_pi_apply p))
    · change MeasurableSpace.comap ((fun x : Ω₃ ↦ x j) ∘ (Prod.snd ∘ Prod.snd)) inferInstance ≤ _
      rw [← MeasurableSpace.comap_comp]
      exact MeasurableSpace.comap_mono (measurable_iff_comap_le.mp (measurable_pi_apply j))
  have hwit := gaussianLinearForm_stdNormal_witness
  have hmemLp : ∀ _ : Fin 2, MemLp (id : ℝ → ℝ) 2 (gaussianReal 0 1) :=
    fun _ ↦ by simpa using hwit.1.memLp (2 : ℝ≥0)
  have hmean : ∀ _ : Fin 2, ∫ x, x ∂(gaussianReal 0 1) = 0 := fun _ ↦ integral_id_gaussianReal
  have hvar : ∀ _ : Fin 2, variance id (gaussianReal 0 1) = 1 := fun _ ↦ hwit.2.1
  obtain ⟨h1, h2, h3⟩ := lemma_batched_unstable (μ := fun _ ↦ 0) rfl hep1_m hep1_law hep1_ind
    htape_m htape_law htape_ind hmemLp hmean hvar hU_m hU_law hU_ind hind_1_23 hind_2_3
    (eps := 1 / 2) (piMaxUCB := 3 / 4) (piMinTS := 1 / 4) (piMaxTS := 3 / 4)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact ⟨Ω, inferInstance, P, inferInstance, ep1Act, tape, U, h1, h2, h3,
    etc_arm0_tendstoInDistribution (μ := fun _ ↦ 0) (σ := fun _ ↦ 1) rfl
      (fun _ ↦ zero_lt_one) rfl hep1_m hep1_law hep1_ind htape_m htape_law htape_ind
      hmemLp hmean (fun a ↦ by simp [hvar a]) hU_m hU_law hU_ind hind_1_23 hind_2_3
      (by norm_num) (by norm_num),
    ucb_arm0_tendstoInDistribution (μ := fun _ ↦ 0) (σ := fun _ ↦ 1) rfl
      (fun _ ↦ zero_lt_one) rfl hep1_m hep1_law hep1_ind htape_m htape_law htape_ind
      hmemLp hmean (fun a ↦ by simp [hvar a]) hU_m hU_law hU_ind hind_1_23 hind_2_3
      (by norm_num) (by norm_num),
    thompson_arm0_tendstoInDistribution (μ := fun _ ↦ 0) rfl hep1_m hep1_law hep1_ind
      htape_m htape_law htape_ind hmemLp hmean hvar hU_m hU_law hU_ind hind_1_23 hind_2_3
      (by norm_num) (by norm_num) (by norm_num)⟩

end NonVacuityWitnesses

end Papers.arxiv_2511_18750
