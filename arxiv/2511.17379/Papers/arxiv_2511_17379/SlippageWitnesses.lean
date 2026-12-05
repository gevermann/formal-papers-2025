module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lan Wen, Aaron L. Sarvet, Jessica G. Young,
   "On treating right-censoring events like treatments", arXiv:2511.17379 (v1),
   https://arxiv.org/abs/2511.17379v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_17379.SlippageModel

import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Probability.Independence.InfinitePi

/-!
# Causal-Class Non-Vacuity Witnesses for the Section 7 Mechanism

Establishes joint non-vacuity of the causal model classes $\mathcal{M}_1$, $\mathcal{M}_2$, and
$\mathcal{M}_2'$ on the Section 7 Bernoulli-sigmoid data-generating mechanism (`SlippageModel.lean`)
of Lan Wen, Aaron L. Sarvet, and Jessica G. Young, *"On treating right-censoring events like
treatments"* (`arXiv:2511.17379v1`):

1. Finite-codomain conditional expectation formula `condExp_indicator_comap_finite_ae_eq` and
   coordinate noise-splitting criterion for `CondIndepOn`.
2. Counterfactual consistency (`IsConsistentElim`, `IsConsistentNat`), conditional censoring and
   treatment exchangeability (`CondCensoringExchangeable`, `CondTreatmentExchangeableElim`),
   sequential positivity (`HasSequentialPositivity`), and factual conditional independence
   (`CondIndepNonObsFactual`).
3. Joint inhabitation: `IsInClassM1` holds for all $(\alpha, \gamma) \in \mathbb{R}^2$ and all
   horizons $K$, while at $\alpha = 0$ both `IsInClassM2` and `IsInClassM2PrimeWithIrrelevance`
   hold simultaneously for all $\gamma \in \mathbb{R}$ and all horizons $K$ (including $K = 5$).

## Main declarations

- `Papers.arxiv_2511_17379.condExp_indicator_comap_finite_ae_eq`
- `Papers.arxiv_2511_17379.isConsistentElim_slippage`,
  `Papers.arxiv_2511_17379.isConsistentNat_slippage`,
  `Papers.arxiv_2511_17379.condCensoringExchangeable_slippage`,
  `Papers.arxiv_2511_17379.condTreatmentExchangeableElim_slippage`,
  `Papers.arxiv_2511_17379.hasSequentialPositivity_slippage`
- `Papers.arxiv_2511_17379.isInClassM1_slippage`,
  `Papers.arxiv_2511_17379.isInClassM1_slippage_five`,
  `Papers.arxiv_2511_17379.isInClassM2_slippage_zero`,
  `Papers.arxiv_2511_17379.isInClassM2_slippage_zero_five`,
  `Papers.arxiv_2511_17379.condIndepNonObsFactual_slippage_zero`,
  `Papers.arxiv_2511_17379.isInClassM2Prime_slippage_zero`,
  `Papers.arxiv_2511_17379.isInClassM2PrimeWithIrrelevance_slippage_zero`,
  `Papers.arxiv_2511_17379.isInClassM2PrimeWithIrrelevance_slippage_zero_five`

## Source correspondence

- `newmain.tex:740-759`: `isInClassM1_slippage`, `isInClassM1_slippage_five`,
  `isInClassM2_slippage_zero`, `isInClassM2_slippage_zero_five`,
  `condIndepNonObsFactual_slippage_zero`, `isInClassM2Prime_slippage_zero`,
  `isInClassM2PrimeWithIrrelevance_slippage_zero`.

## Formalization Notes

None in Section 7 itself; causal class membership is established for the repaired $A_{k-1}$-indexed
classes `IsInClassM1`, `IsInClassM2`, and `IsInClassM2Prime`.
-/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology

namespace Papers.arxiv_2511_17379

public section

/-! ### 1. Conditional independence on finite-covariate strata from coordinate noise splitting -/

section NoiseSplitting

/-- Closed-form conditional expectation of an indicator given a finite-codomain random variable
`W` under any finite measure `μ`. -/
theorem condExp_indicator_comap_finite_ae_eq {Ω₀ 𝒲 : Type*} {mΩ : MeasurableSpace Ω₀}
    [MeasurableSpace 𝒲] [Finite 𝒲] [MeasurableSingletonClass 𝒲] {μ : Measure Ω₀}
    [IsFiniteMeasure μ] {W : Ω₀ → 𝒲} (hW : Measurable W) {E : Set Ω₀} (hE : MeasurableSet E) :
    (fun ω ↦ μ.real (W ⁻¹' {W ω} ∩ E) / μ.real (W ⁻¹' {W ω})) =ᵐ[μ]
      μ⟦E | MeasurableSpace.comap W inferInstance⟧ := by
  classical
  let _ : Fintype 𝒲 := Fintype.ofFinite 𝒲
  have hm' : MeasurableSpace.comap W inferInstance ≤ mΩ := hW.comap_le
  let _ : SigmaFinite (μ.trim hm') := inferInstance
  let g : Ω₀ → ℝ := fun ω ↦ μ.real (W ⁻¹' {W ω} ∩ E) / μ.real (W ⁻¹' {W ω})
  have hg_sm : StronglyMeasurable[MeasurableSpace.comap W inferInstance] g :=
    (Measurable.stronglyMeasurable (measurable_of_countable
      (fun w : 𝒲 ↦ μ.real (W ⁻¹' {w} ∩ E) / μ.real (W ⁻¹' {w})))).comp_measurable
      (comap_measurable W)
  have hg_meas : Measurable g := (hg_sm.mono hm').measurable
  have hg_int : Integrable g μ := by
    refine Integrable.of_mem_Icc 0 1 hg_meas.aemeasurable (Eventually.of_forall fun ω ↦ ?_)
    refine ⟨div_nonneg measureReal_nonneg measureReal_nonneg, ?_⟩
    exact div_le_one_of_le₀ (measureReal_mono inter_subset_left) measureReal_nonneg
  let f : Ω₀ → ℝ := E.indicator (fun _ ↦ 1)
  have hf_int : Integrable f μ :=
    (integrable_const (1 : ℝ)).indicator hE
  refine ae_eq_condExp_of_forall_setIntegral_eq hm' hf_int (fun _ _ _ ↦ hg_int.integrableOn)
    (fun s hs _ ↦ ?_) hg_sm.aestronglyMeasurable
  obtain ⟨D, _, rfl⟩ := hs
  let D_fin : Finset 𝒲 := Finset.univ.filter (· ∈ D)
  have hcov : W ⁻¹' D = ⋃ w ∈ D_fin, W ⁻¹' {w} := by
    ext ω; simp [D_fin]
  have hdisj : (D_fin : Set 𝒲).PairwiseDisjoint (fun w ↦ W ⁻¹' {w}) :=
    fun w₁ _ w₂ _ hne ↦ disjoint_left.mpr fun ω h1 h2 ↦ hne (h1.symm.trans h2)
  rw [hcov,
    MeasureTheory.integral_biUnion_finset D_fin (fun w _ ↦ hW (measurableSet_singleton w)) hdisj
      (fun _ _ ↦ hg_int.integrableOn),
    MeasureTheory.integral_biUnion_finset D_fin (fun w _ ↦ hW (measurableSet_singleton w)) hdisj
      (fun _ _ ↦ hf_int.integrableOn)]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  have hatom_g : (∫ ω in W ⁻¹' {w}, g ω ∂μ) = μ.real (W ⁻¹' {w} ∩ E) := by
    have hcongr : EqOn g (fun _ ↦ μ.real (W ⁻¹' {w} ∩ E) / μ.real (W ⁻¹' {w})) (W ⁻¹' {w}) :=
      fun ω hω ↦ by simp [g, mem_singleton_iff.mp hω]
    rw [setIntegral_congr_fun (hW (measurableSet_singleton w)) hcongr, setIntegral_const,
      smul_eq_mul]
    by_cases h0 : μ.real (W ⁻¹' {w}) = 0
    · rw [h0, zero_mul]
      have hnull : μ (W ⁻¹' {w}) = 0 :=
        (measureReal_eq_zero_iff (μ := μ)).mp h0
      have hnull_inter : μ (W ⁻¹' {w} ∩ E) = 0 := measure_mono_null inter_subset_left hnull
      simp [measureReal_def, hnull_inter]
    · exact mul_div_cancel₀ _ h0
  have hatom_f : (∫ ω in W ⁻¹' {w}, f ω ∂μ) =
      μ.real (W ⁻¹' {w} ∩ E) := by
    rw [setIntegral_indicator hE, setIntegral_const, smul_eq_mul, mul_one]
  rw [hatom_g, hatom_f]

private lemma condIndepOn_of_indepFun_noise {Ω₀ 𝒱 𝒰 𝒳 𝒵 𝒲 : Type*} [MeasurableSpace Ω₀]
    [StandardBorelSpace Ω₀] [MeasurableSpace 𝒱] [MeasurableSpace 𝒰] [MeasurableSpace 𝒳]
    [MeasurableSpace 𝒵] [MeasurableSpace 𝒲] [Finite 𝒲] [MeasurableSingletonClass 𝒲]
    {P : Measure Ω₀} {V : Ω₀ → 𝒱} {U : Ω₀ → 𝒰} (hV : Measurable V)
    (_hU : Measurable U) (hindep : IndepFun V U P) {X : Ω₀ → 𝒳} {Z : Ω₀ → 𝒵} {W : Ω₀ → 𝒲}
    (hX : Measurable X) (hZ : Measurable Z) (hW : Measurable W) {S : Set Ω₀} {S₀ : Set 𝒱}
    (hS₀ : MeasurableSet S₀) (hS : S = V ⁻¹' S₀) {ψ : 𝒱 → 𝒲} (hψ : Measurable ψ)
    (hW_eq : W = ψ ∘ V) {φX : 𝒱 → 𝒳} (hφX : Measurable φX) (hX_on : ∀ ω ∈ S, X ω = φX (V ω))
    {φZ : 𝒲 × 𝒰 → 𝒵} (hφZ : Measurable φZ) (hZ_on : ∀ ω ∈ S, Z ω = φZ (W ω, U ω)) :
    CondIndepOn P X Z W S := by
  rw [condIndepOn_iff_condIndepFun hW, condIndepFun_iff_condExp_inter_preimage_eq_mul hX hZ]
  intro A B hA hB
  let μ := P[|S]
  have hXA : MeasurableSet (X ⁻¹' A) := hX hA
  have hZB : MeasurableSet (Z ⁻¹' B) := hZ hB
  filter_upwards [condExp_indicator_comap_finite_ae_eq (μ := μ) hW (hXA.inter hZB),
    condExp_indicator_comap_finite_ae_eq (μ := μ) hW hXA,
    condExp_indicator_comap_finite_ae_eq (μ := μ) hW hZB] with ω h12 h1 h2
  rw [← h12, ← h1, ← h2]
  set w := W ω
  have hS_meas : MeasurableSet S := hS ▸ hV hS₀
  have hcond_real : ∀ E : Set Ω₀, μ.real E = (P S)⁻¹.toReal * P.real (S ∩ E) := by
    intro E
    rw [measureReal_def, cond_apply hS_meas, ENNReal.toReal_mul]
    rfl
  by_cases hw0 : μ.real (W ⁻¹' {w}) = 0
  · have hnull : μ (W ⁻¹' {w}) = 0 := (measureReal_eq_zero_iff (μ := μ)).mp hw0
    have hn12 : μ.real (W ⁻¹' {w} ∩ (X ⁻¹' A ∩ Z ⁻¹' B)) = 0 :=
      (measureReal_eq_zero_iff (μ := μ)).mpr (measure_mono_null inter_subset_left hnull)
    have hn1 : μ.real (W ⁻¹' {w} ∩ X ⁻¹' A) = 0 :=
      (measureReal_eq_zero_iff (μ := μ)).mpr (measure_mono_null inter_subset_left hnull)
    rw [hn12, hn1, zero_div, zero_mul]
  · rw [div_mul_div_comm, div_eq_div_iff hw0 (mul_ne_zero hw0 hw0)]
    simp only [hcond_real]
    let EV : Set 𝒱 := S₀ ∩ ψ ⁻¹' {w}
    let EVX : Set 𝒱 := EV ∩ φX ⁻¹' A
    let EUZ : Set 𝒰 := (fun u ↦ φZ (w, u)) ⁻¹' B
    have hEV_meas : MeasurableSet EV := hS₀.inter (hψ (measurableSet_singleton w))
    have hEVX_meas : MeasurableSet EVX := hEV_meas.inter (hφX hA)
    have hEUZ_meas : MeasurableSet EUZ := (measurable_const.prodMk measurable_id |> hφZ.comp) hB
    have heq_W : S ∩ W ⁻¹' {w} = V ⁻¹' EV := by
      ext x; simp [hS, hW_eq, EV]
    have heq_X : S ∩ (W ⁻¹' {w} ∩ X ⁻¹' A) = V ⁻¹' EVX := by
      ext x
      simp only [mem_inter_iff, mem_preimage, mem_singleton_iff, EVX, EV]
      refine ⟨fun ⟨hxS, hxW, hxX⟩ ↦ ⟨⟨?_, ?_⟩, ?_⟩,
        fun ⟨⟨hxS₀, hxψ⟩, hxφ⟩ ↦ ?_⟩
      · have hxpre : x ∈ V ⁻¹' S₀ := hS ▸ hxS
        exact hxpre
      · rwa [hW_eq] at hxW
      · rwa [← hX_on x hxS]
      · have hxS : x ∈ S := by rw [hS]; exact hxS₀
        refine ⟨hxS, ?_, ?_⟩
        · rw [hW_eq]; exact hxψ
        · rw [hX_on x hxS]; exact hxφ
    have heq_Z : S ∩ (W ⁻¹' {w} ∩ Z ⁻¹' B) = V ⁻¹' EV ∩ U ⁻¹' EUZ := by
      ext x
      simp only [mem_inter_iff, mem_preimage, mem_singleton_iff, EV, EUZ]
      refine ⟨fun ⟨hxS, hxW, hxZ⟩ ↦ ⟨⟨?_, ?_⟩, ?_⟩,
        fun ⟨⟨hxS₀, hxψ⟩, hxU⟩ ↦ ?_⟩
      · have hxpre : x ∈ V ⁻¹' S₀ := hS ▸ hxS
        exact hxpre
      · rwa [hW_eq] at hxW
      · rw [hZ_on x hxS, hxW] at hxZ; exact hxZ
      · have hxS : x ∈ S := by rw [hS]; exact hxS₀
        have hxW : W x = w := by rw [hW_eq]; exact hxψ
        refine ⟨hxS, hxW, ?_⟩
        rw [hZ_on x hxS, hxW]; exact hxU
    have heq_XZ : S ∩ (W ⁻¹' {w} ∩ (X ⁻¹' A ∩ Z ⁻¹' B)) = V ⁻¹' EVX ∩ U ⁻¹' EUZ := by
      ext x
      have hx1 : (x ∈ S ∩ (W ⁻¹' {w} ∩ X ⁻¹' A)) = (x ∈ V ⁻¹' EVX) := by rw [heq_X]
      have hx2 : (x ∈ S ∩ (W ⁻¹' {w} ∩ Z ⁻¹' B)) = (x ∈ V ⁻¹' EV ∩ U ⁻¹' EUZ) := by rw [heq_Z]
      simp only [mem_inter_iff, mem_preimage, EVX] at hx1 hx2 ⊢
      tauto
    have hind1 : P.real (V ⁻¹' EV ∩ U ⁻¹' EUZ) = P.real (V ⁻¹' EV) * P.real (U ⁻¹' EUZ) := by
      simp only [measureReal_def,
        hindep.measure_inter_preimage_eq_mul _ _ hEV_meas hEUZ_meas, ENNReal.toReal_mul]
    have hind2 : P.real (V ⁻¹' EVX ∩ U ⁻¹' EUZ) = P.real (V ⁻¹' EVX) * P.real (U ⁻¹' EUZ) := by
      simp only [measureReal_def,
        hindep.measure_inter_preimage_eq_mul _ _ hEVX_meas hEUZ_meas, ENNReal.toReal_mul]
    rw [heq_W, heq_X, heq_Z, heq_XZ, hind1, hind2]
    ring

private def zeroAtSet (J : Set ℕ) [DecidablePred (· ∈ J)] (ω : ℕ → ℝ) (i : ℕ) : ℝ :=
  if i ∈ J then 0 else ω i

private lemma measurable_zeroAtSet (J : Set ℕ) [DecidablePred (· ∈ J)] :
    Measurable (zeroAtSet J) := by
  refine measurable_pi_iff.mpr fun i ↦ ?_
  by_cases hi : i ∈ J
  · simp [zeroAtSet, hi, measurable_const]
  · simp [zeroAtSet, hi, measurable_pi_apply i]

private lemma indepFun_zeroAtSet (J : Set ℕ) [DecidablePred (· ∈ J)] :
    IndepFun (zeroAtSet J) (fun (ω : ℕ → ℝ) (j : J) ↦ ω j.1) slippageMeasure := by
  have hbase : IndepFun (fun (ω : ℕ → ℝ) (i : ((Jᶜ : Set ℕ))) ↦ ω i.1)
      (fun (ω : ℕ → ℝ) (j : J) ↦ ω j.1) slippageMeasure :=
    iIndepFun_slippageCoord.indepFun_set Jᶜ J disjoint_compl_left
      (fun i ↦ measurable_pi_apply i)
  let extJ : ((Jᶜ : Set ℕ) → ℝ) → (ℕ → ℝ) :=
    fun v i ↦ if hi : i ∈ J then 0 else v ⟨i, hi⟩
  have hext : Measurable extJ := by
    refine measurable_pi_iff.mpr fun i ↦ ?_
    by_cases hi : i ∈ J
    · simp [extJ, hi, measurable_const]
    · simp [extJ, hi, measurable_pi_apply]
  have hcomp : extJ ∘ (fun (ω : ℕ → ℝ) (i : (Jᶜ : Set ℕ)) ↦ ω i.1) = zeroAtSet J := by
    ext ω i; by_cases hi : i ∈ J <;> simp [extJ, zeroAtSet, hi]
  rw [← hcomp]
  exact hbase.comp hext measurable_id

private def zeroAt (c : ℕ) (ω : ℕ → ℝ) : ℕ → ℝ :=
  zeroAtSet {c} ω

private lemma measurable_zeroAt (c : ℕ) : Measurable (zeroAt c) :=
  measurable_zeroAtSet {c}

private lemma zeroAt_apply_of_ne {c i : ℕ} (h : i ≠ c) (ω : ℕ → ℝ) :
    zeroAt c ω i = ω i := by
  simp [zeroAt, zeroAtSet, h]

private lemma indepFun_zeroAt (c : ℕ) :
    IndepFun (zeroAt c) (fun ω ↦ ω c) slippageMeasure :=
  (indepFun_zeroAtSet {c}).comp measurable_id
    (measurable_pi_apply (⟨c, mem_singleton c⟩ : ({c} : Set ℕ)))

end NoiseSplitting

/-! ### 2. Consistency, sequential positivity, and causal classes $\mathcal{M}_1$, $\mathcal{M}_2$,
$\mathcal{M}_2'$ -/

section CausalClassWitnesses

private lemma measurable_decide_le {Ω' : Type*} [MeasurableSpace Ω'] {f g : Ω' → ℝ}
    (hf : Measurable f) (hg : Measurable g) :
    Measurable (fun ω ↦ decide (f ω ≤ g ω)) := by
  have hset : MeasurableSet {ω | f ω ≤ g ω} := measurableSet_le hf hg
  have heq : (fun ω ↦ decide (f ω ≤ g ω)) =
      fun ω ↦ if ω ∈ {ω' | f ω' ≤ g ω'} then true else false := by
    ext ω; by_cases h : f ω ≤ g ω <;> simp [h]
  rw [heq]
  exact Measurable.ite hset measurable_const measurable_const

private lemma measurable_finite_real {α : Type*} [MeasurableSpace α] [Countable α]
    [MeasurableSingletonClass α] (f : α → ℝ) : Measurable f :=
  fun _ _ ↦ .of_discrete

private lemma slippageCov_eq_elim_of_act0 {g : (m : ℕ) → SlippageActSpace m} {ω : ℕ → ℝ}
    (hA : slippageAct0 ω = g 0) (m : ℕ) :
    slippageCovElim g m ω = slippageCov m ω := by
  simp [hA]

private lemma slippageCensNat_eq_of_act0 (γ : ℝ) {g : (m : ℕ) → SlippageActSpace m} {ω : ℕ → ℝ}
    (hA : slippageAct0 ω = g 0) (m : ℕ) (j : Unit) :
    slippageCensNat γ g m j ω = slippageCens γ m j ω := by
  simp [hA]

private lemma slippageSurvNat_eq_of_act0 (α γ : ℝ) {g : (m : ℕ) → SlippageActSpace m} {ω : ℕ → ℝ}
    (hA : slippageAct0 ω = g 0) :
    ∀ m, slippageSurvNat α γ g m ω = slippageSurv α γ m ω
  | 0 => by simp
  | m + 1 => by
      simp [hA, slippageSurvNat_eq_of_act0 α γ hA m]

private lemma slippageSurvElim_eq_of_act0_uncens (α γ : ℝ) {g : (m : ℕ) → SlippageActSpace m}
    {k : ℕ} {ω : ℕ → ℝ} (hA : slippageAct0 ω = g 0)
    (hC : ∀ m ≤ k, slippageCens γ m () ω = false) :
    ∀ m ≤ k, slippageSurvElim α g m ω = slippageSurv α γ m ω
  | 0, _ => by simp
  | m + 1, hm => by
      have ih := slippageSurvElim_eq_of_act0_uncens α γ hA hC m (by omega)
      have hcm : slippageCensAux γ (slippageAct0 ω) (m + 1) ω = false := by
        simpa using hC (m + 1) hm
      have hcm' : slippageCensAux γ (g 0) (m + 1) ω = false := by rwa [← hA]
      simp only [slippageSurvElim_succ, slippageSurv_succ, ih, hA, hcm']

/-- Counterfactual consistency `IsConsistentElim` holds for every `(α, γ, g, K)`. -/
theorem isConsistentElim_slippage (α γ : ℝ) (g : (m : ℕ) → SlippageActSpace m) (K : ℕ) :
    IsConsistentElim slippageCov slippageAct (slippageCens γ) (slippageSurv α γ)
      slippageCovElim (slippageSurvElim α) g K := by
  rw [isConsistentElim_iff]
  intro k hk1 _ ω hA hC
  have hA0 : slippageAct0 ω = g 0 := by rw [← slippageAct_zero]; exact hA 0 (by omega)
  refine ⟨funext fun i ↦ ?_, funext fun i ↦ ?_⟩
  · simp only [histUpTo_apply]; exact slippageCov_eq_elim_of_act0 hA0 i.1
  · simp only [histUpTo_apply]
    exact slippageSurvElim_eq_of_act0_uncens α γ hA0 (fun m hm ↦ hC m hm ()) i.1
      (Nat.lt_succ_iff.mp i.2)

/-- Counterfactual consistency `IsConsistentNat` holds for every `(α, γ, g, K)`. -/
theorem isConsistentNat_slippage (α γ : ℝ) (g : (m : ℕ) → SlippageActSpace m) (K : ℕ) :
    IsConsistentNat slippageCov slippageAct (slippageCens γ) (slippageSurv α γ)
      slippageCovNat (slippageCensNat γ) (slippageSurvNat α γ) g K := by
  rw [isConsistentNat_iff]
  intro k hk1 _ ω hA
  have hA0 : slippageAct0 ω = g 0 := by rw [← slippageAct_zero]; exact hA 0 (by omega)
  refine ⟨funext fun i ↦ ?_, fun m _ j ↦ slippageCensNat_eq_of_act0 γ hA0 m j, funext fun i ↦ ?_⟩
  · simp only [histUpTo_apply, slippageCovNat_apply, slippageCov_apply, hA0]
  · simp only [histUpTo_apply]; exact slippageSurvNat_eq_of_act0 α γ hA0 i.1

private lemma slippageBaselineCov_zeroAtSet {J : Set ℕ} [DecidablePred (· ∈ J)]
    (h0 : slotL10 ∉ J) (h1 : slotL20 ∉ J) (ω : ℕ → ℝ) :
    slippageBaselineCov (zeroAtSet J ω) = slippageBaselineCov ω := by
  simp [slippageBaselineCov_apply, zeroAtSet, h0, h1]

private lemma slippageAct0_zeroAt_slotC (k : ℕ) (ω : ℕ → ℝ) :
    slippageAct0 (zeroAt (slotC k) ω) = slippageAct0 ω := by
  have h0 : slotL10 ≠ slotC k := by rw [slotL10_def, slotC_def]; omega
  have h1 : slotL20 ≠ slotC k := by rw [slotL20_def, slotC_def]; omega
  have h2 : slotA0 ≠ slotC k := by rw [slotA0_def, slotC_def]; omega
  simp [slippageAct0_apply, slippageBaselineCov_apply, zeroAt, zeroAtSet, h0, h1, h2]

private lemma slippageCovAux_zeroAt_slotC (a₀ : Bool) (k : ℕ) :
    ∀ m ω, slippageCovAux a₀ m (zeroAt (slotC k) ω) = slippageCovAux a₀ m ω
  | 0, ω => by
      have h0 : slotL10 ≠ slotC k := by rw [slotL10_def, slotC_def]; omega
      have h1 : slotL20 ≠ slotC k := by rw [slotL20_def, slotC_def]; omega
      simp [slippageBaselineCov_apply, zeroAt, zeroAtSet, h0, h1]
  | m + 1, ω => by
      have h1 : slotL1 (m + 1) ≠ slotC k := by rw [slotL1_def, slotC_def]; omega
      have h2 : slotL2 (m + 1) ≠ slotC k := by rw [slotL2_def, slotC_def]; omega
      simp [slippageCovAux_zeroAt_slotC a₀ k m ω, zeroAt_apply_of_ne h1, zeroAt_apply_of_ne h2]

private lemma slippageCov_zeroAt_slotC (k m : ℕ) (ω : ℕ → ℝ) :
    slippageCov m (zeroAt (slotC k) ω) = slippageCov m ω := by
  simp [slippageAct0_zeroAt_slotC, slippageCovAux_zeroAt_slotC]

private lemma slippageSurvElim_zeroAt_slotC (α : ℝ) (g : (m : ℕ) → SlippageActSpace m) (k : ℕ) :
    ∀ m ω, slippageSurvElim α g m (zeroAt (slotC k) ω) = slippageSurvElim α g m ω
  | 0, _ => by simp
  | m + 1, ω => by
      have hy : slotY (m + 1) ≠ slotC k := by rw [slotY_def, slotC_def]; omega
      rw [slippageSurvElim_succ, slippageSurvElim_succ,
        slippageSurvElim_zeroAt_slotC α g k m ω,
        slippageCovAux_zeroAt_slotC (a₀ := g 0), zeroAt_apply_of_ne hy]

private lemma slippageCensAux_zeroAt_slotC_of_lt (γ : ℝ) (a₀ : Bool) {k m : ℕ} (hmk : m < k)
    (ω : ℕ → ℝ) : slippageCensAux γ a₀ m (zeroAt (slotC k) ω) = slippageCensAux γ a₀ m ω := by
  induction m with
  | zero => simp
  | succ i ih =>
      have hc : slotC (i + 1) ≠ slotC k := by rw [slotC_def, slotC_def]; omega
      simp [ih (by omega), slippageCovAux_zeroAt_slotC, zeroAt_apply_of_ne hc]

private lemma slippageSurv_zeroAt_slotC_of_lt (α γ : ℝ) {k m : ℕ} (hmk : m < k) (ω : ℕ → ℝ) :
    slippageSurv α γ m (zeroAt (slotC k) ω) = slippageSurv α γ m ω := by
  induction m with
  | zero => simp
  | succ i ih =>
      have hy : slotY (i + 1) ≠ slotC k := by rw [slotY_def, slotC_def]; omega
      have hc : slotC (i + 1) ≠ slotC k := by rw [slotC_def, slotC_def]; omega
      simp [ih (by omega), slippageAct0_zeroAt_slotC, slippageCovAux_zeroAt_slotC,
        slippageCensAux_zeroAt_slotC_of_lt γ _ (by omega : i < k), zeroAt_apply_of_ne hy,
        zeroAt_apply_of_ne hc]

private lemma slippageSurv_zero_zeroAt_slotC (γ : ℝ) (k : ℕ) :
    ∀ m ω, slippageSurv 0 γ m (zeroAt (slotC k) ω) = slippageSurv 0 γ m ω
  | 0, _ => by simp
  | m + 1, ω => by
      have hy : slotY (m + 1) ≠ slotC k := by rw [slotY_def, slotC_def]; omega
      simp only [slippageSurv_succ, slippageSurv_zero_zeroAt_slotC γ k m ω,
        slippageAct0_zeroAt_slotC, slippageCovAux_zeroAt_slotC, zeroAt_apply_of_ne hy,
        slippageSurvProb_def, zero_mul, add_zero]

private lemma slippageCovAux_zeroAt_slotA0 (a₀ : Bool) :
    ∀ m ω, slippageCovAux a₀ m (zeroAt slotA0 ω) = slippageCovAux a₀ m ω
  | 0, ω => by
      have h0 : slotL10 ≠ slotA0 := by rw [slotL10_def, slotA0_def]; omega
      have h1 : slotL20 ≠ slotA0 := by rw [slotL20_def, slotA0_def]; omega
      simp [slippageBaselineCov_apply, zeroAt, zeroAtSet, h0, h1]
  | m + 1, ω => by
      have h1 : slotL1 (m + 1) ≠ slotA0 := by rw [slotL1_def, slotA0_def]; omega
      have h2 : slotL2 (m + 1) ≠ slotA0 := by rw [slotL2_def, slotA0_def]; omega
      simp [slippageCovAux_zeroAt_slotA0 a₀ m ω, zeroAt_apply_of_ne h1, zeroAt_apply_of_ne h2]

private lemma slippageSurvElim_zeroAt_slotA0 (α : ℝ) (g : (m : ℕ) → SlippageActSpace m) :
    ∀ m ω, slippageSurvElim α g m (zeroAt slotA0 ω) = slippageSurvElim α g m ω
  | 0, _ => by simp
  | m + 1, ω => by
      have hy : slotY (m + 1) ≠ slotA0 := by rw [slotY_def, slotA0_def]; omega
      rw [slippageSurvElim_succ, slippageSurvElim_succ,
        slippageSurvElim_zeroAt_slotA0 α g m ω,
        slippageCovAux_zeroAt_slotA0 (a₀ := g 0), zeroAt_apply_of_ne hy]

private lemma stratumSurvUncens_zeroAt_slotC (α γ : ℝ) (g : (m : ℕ) → SlippageActSpace m)
    {k m : ℕ} (hmk : m < k) :
    zeroAt (slotC k) ⁻¹'
        stratumSurvUncens slippageAct (slippageCens γ) (slippageSurv α γ) g m =
      stratumSurvUncens slippageAct (slippageCens γ) (slippageSurv α γ) g m := by
  ext ω
  simp only [mem_preimage, mem_stratumSurvUncens_iff, nonObsIndicator_slippageCens]
  refine ⟨fun ⟨hY, hA, hC⟩ ↦ ⟨fun i hi ↦ ?_, fun i hi ↦ ?_, fun i hi ↦ ?_⟩,
    fun ⟨hY, hA, hC⟩ ↦ ⟨fun i hi ↦ ?_, fun i hi ↦ ?_, fun i hi ↦ ?_⟩⟩
  · rw [← slippageSurv_zeroAt_slotC_of_lt α γ (by omega : i < k)]; exact hY i hi
  · cases i with
    | zero => simpa [slippageAct0_zeroAt_slotC] using hA 0 hi
    | succ j => rfl
  · simpa [slippageAct0_zeroAt_slotC,
      slippageCensAux_zeroAt_slotC_of_lt γ _ (by omega : i < k)] using hC i hi
  · rw [slippageSurv_zeroAt_slotC_of_lt α γ (by omega : i < k)]; exact hY i hi
  · cases i with
    | zero => simpa [slippageAct0_zeroAt_slotC] using hA 0 hi
    | succ j => rfl
  · simpa [slippageAct0_zeroAt_slotC,
      slippageCensAux_zeroAt_slotC_of_lt γ _ (by omega : i < k)] using hC i hi

/-- Conditional censoring exchangeability (`CondCensoringExchangeable`, Assumption 1.1) holds for
all `(α, γ, g, K)`. -/
theorem condCensoringExchangeable_slippage (α γ : ℝ) (g : (m : ℕ) → SlippageActSpace m) (K : ℕ) :
    CondCensoringExchangeable slippageMeasure slippageCov slippageAct (slippageCens γ)
      (slippageSurv α γ) (slippageSurvElim α) g K := by
  rw [condCensoringExchangeable_iff]
  intro k hk1 _
  let g0 : Bool := g 0
  let S := stratumActUncens slippageAct (slippageCens γ) (slippageSurv α γ) g k
  have hS_meas : MeasurableSet S :=
    measurableSet_stratumActUncens measurable_slippageAct (measurable_slippageCens γ)
      (measurable_slippageSurv α γ) g k
  have hS_eq : S = zeroAt (slotC k) ⁻¹' S := by
    ext ω
    simp only [S, mem_preimage, mem_stratumActUncens_iff]
    have hpre : zeroAt (slotC k) ω ∈
        stratumSurvUncens slippageAct (slippageCens γ) (slippageSurv α γ) g (k - 1) ↔
        ω ∈ stratumSurvUncens slippageAct (slippageCens γ) (slippageSurv α γ) g (k - 1) := by
      have h := Set.ext_iff.mp (stratumSurvUncens_zeroAt_slotC α γ g (by omega : k - 1 < k)) ω
      simpa [mem_preimage] using h
    rw [hpre]
    cases hkm : k - 1 with
    | zero => simp [slippageAct0_zeroAt_slotC]
    | succ j => simp
  let lastIdx : Fin (k - 1 + 1) := ⟨k - 1, Nat.lt_succ_self _⟩
  let φZ : ((Fin (k - 1 + 1) → Bool × Bool) × ℝ) → (Unit → Bool) :=
    fun p _ ↦ decide (p.2 ≤ slippageCensProb γ g0 (p.1 lastIdx))
  have hφZ : Measurable φZ := by
    refine measurable_pi_iff.mpr fun _ ↦ ?_
    exact measurable_decide_le measurable_snd
      ((measurable_finite_real (fun w : Fin (k - 1 + 1) → Bool × Bool ↦
        slippageCensProb γ g0 (w lastIdx))).comp measurable_fst)
  refine condIndepOn_of_indepFun_noise (measurable_zeroAt (slotC k))
    (measurable_pi_apply (slotC k)) (indepFun_zeroAt (slotC k))
    (measurable_futureFrom (measurable_slippageSurvElim α g) k K)
    (measurable_pi_iff.mpr fun j ↦ measurable_slippageCens γ k j)
    (measurable_histUpTo measurable_slippageCov (k - 1)) hS_meas hS_eq
    (measurable_histUpTo measurable_slippageCov (k - 1))
    (by
      funext ω; ext i
      · simp only [Function.comp_apply, histUpTo_apply]
        exact (congrArg Prod.fst (slippageCov_zeroAt_slotC k i.1 ω)).symm
      · simp only [Function.comp_apply, histUpTo_apply]
        exact (congrArg Prod.snd (slippageCov_zeroAt_slotC k i.1 ω)).symm)
    (measurable_futureFrom (measurable_slippageSurvElim α g) k K)
    (fun ω _ ↦ by
      funext m; simp only [futureFrom_apply]
      exact (slippageSurvElim_zeroAt_slotC α g k m.1.1 ω).symm)
    hφZ ?_
  intro ω hω
  ext ⟨⟩
  rw [mem_stratumActUncens_iff, mem_stratumSurvUncens_iff] at hω
  obtain ⟨⟨_, hA_lt, hC_le⟩, hA_last⟩ := hω
  have hA0 : slippageAct0 ω = g0 := by
    dsimp only [g0]
    rw [← slippageAct_zero]
    by_cases hk1_eq : k = 1
    · subst hk1_eq; exact hA_last
    · exact hA_lt 0 (by omega)
  have hCk1 : slippageCensAux γ (slippageAct0 ω) (k - 1) ω = false := by
    have h := hC_le (k - 1) le_rfl
    simpa using h
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk1
  have hsub : m + 1 - 1 = m := Nat.add_sub_cancel m 1
  have hCk1' : slippageCensAux γ g0 m ω = false := by
    rw [hsub, hA0] at hCk1; exact hCk1
  have hcov : histUpTo slippageCov (m + 1 - 1) ω lastIdx = slippageCovAux g0 m ω := by
    simp [histUpTo_apply, lastIdx, hsub, hA0]
  simp only [slippageCens_apply, hA0, φZ, hcov]
  rw [slippageCensAux_succ, hCk1']
  simp

/-- Conditional treatment exchangeability (`CondTreatmentExchangeableElim`, Assumption 1.2) holds
for all `(α, γ, g, K)`. -/
theorem condTreatmentExchangeableElim_slippage (α γ : ℝ) (g : (m : ℕ) → SlippageActSpace m)
    (K : ℕ) :
    CondTreatmentExchangeableElim slippageMeasure slippageCov slippageAct (slippageCens γ)
      (slippageSurv α γ) (slippageSurvElim α) g K := by
  rw [condTreatmentExchangeableElim_iff]
  intro k hk1 _
  rcases eq_or_lt_of_le hk1 with rfl | hk2
  · simp only [Nat.sub_self,
      stratumSurvUncens_zero_eq_univ (isSurvivalProcess_slippageSurv α γ)
        (isMonotoneCensoring_slippageCens γ) g]
    let φZ : ((Fin 1 → Bool × Bool) × ℝ) → Bool := fun p ↦
      decide (p.2 ≤ Real.sigmoid (1 - 2 * boolIndReal (p.1 0).1 + boolIndReal (p.1 0).2 +
        boolIndReal (p.1 0).1 * boolIndReal (p.1 0).2))
    have hφZ : Measurable φZ :=
      measurable_decide_le measurable_snd
        ((measurable_finite_real (fun w : Fin 1 → Bool × Bool ↦
          Real.sigmoid (1 - 2 * boolIndReal (w 0).1 + boolIndReal (w 0).2 +
            boolIndReal (w 0).1 * boolIndReal (w 0).2))).comp measurable_fst)
    have hW_eq : histUpTo slippageCov 0 =
        histUpTo slippageCov 0 ∘ zeroAt slotA0 := by
      funext ω; ext i
      · have hi0 : i = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (by omega)
        subst hi0
        have h0 : slotL10 ≠ slotA0 := by rw [slotL10_def, slotA0_def]; omega
        simp [histUpTo_apply, slippageBaselineCov_apply, zeroAt, zeroAtSet, h0]
      · have hi0 : i = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (by omega)
        subst hi0
        have h1 : slotL20 ≠ slotA0 := by rw [slotL20_def, slotA0_def]; omega
        simp [histUpTo_apply, slippageBaselineCov_apply, zeroAt, zeroAtSet, h1]
    refine condIndepOn_of_indepFun_noise (measurable_zeroAt slotA0)
      (measurable_pi_apply slotA0) (indepFun_zeroAt slotA0)
      (measurable_futureFrom (measurable_slippageSurvElim α g) 1 K)
      (measurable_slippageAct 0) (measurable_histUpTo measurable_slippageCov 0)
      MeasurableSet.univ rfl (measurable_histUpTo measurable_slippageCov 0) hW_eq
      (measurable_futureFrom (measurable_slippageSurvElim α g) 1 K)
      (fun ω _ ↦ by
        funext m; simp only [futureFrom_apply]
        exact (slippageSurvElim_zeroAt_slotA0 α g m.1.1 ω).symm)
      hφZ (fun ω _ ↦ by
        have h1 : @Eq Bool (slippageAct 0 ω) (φZ (histUpTo slippageCov 0 ω, ω slotA0)) := by
          dsimp only [φZ]
          rw [slippageAct_zero, slippageAct0_apply]
          simp only [histUpTo_apply, Fin.val_zero, slippageCov_apply, slippageCovAux_zero]
        exact h1)
  · obtain ⟨m, hm⟩ : ∃ m, k - 1 = m + 1 := ⟨k - 2, by omega⟩
    rw [condIndepOn_def, hm]
    exact condIndepFun_const_right _ ()

/-- Sequential positivity (`HasSequentialPositivity`, Assumption 1.4) holds for all `(α, γ, K)`
since `0 < Real.sigmoid η < 1` everywhere. -/
theorem hasSequentialPositivity_slippage (α γ : ℝ) (g : (m : ℕ) → SlippageActSpace m) (K : ℕ) :
    HasSequentialPositivity slippageMeasure slippageCov slippageAct (slippageCens γ)
      (slippageSurv α γ) g K := by
  rw [hasSequentialPositivity_iff_pointwise measurable_slippageCov measurable_slippageAct
    (measurable_slippageCens γ) (measurable_slippageSurv α γ)]
  intro k hk1 _ lbar hPB
  let B := stratumSurvUncens slippageAct (slippageCens γ) (slippageSurv α γ) g (k - 1) ∩
    {ω | histUpTo slippageCov (k - 1) ω = lbar}
  have hB_meas : MeasurableSet B :=
    (measurableSet_stratumSurvUncens measurable_slippageAct (measurable_slippageCens γ)
      (measurable_slippageSurv α γ) g (k - 1)).inter
      ((measurable_histUpTo measurable_slippageCov (k - 1)) (measurableSet_singleton lbar))
  refine cond_pos_of_inter_ne_zero hB_meas ?_
  rcases eq_or_lt_of_le hk1 with rfl | hk2
  · classical
    let J : Set ℕ := {slotA0, slotC 1}
    have h0J : slotL10 ∉ J := by
      simp [J, slotL10_def, slotA0_def, slotC_def]
    have h1J : slotL20 ∉ J := by
      simp [J, slotL20_def, slotA0_def, slotC_def]
    have hB_pre : B = zeroAtSet J ⁻¹' B := by
      ext ω
      simp only [B, Nat.sub_self,
        stratumSurvUncens_zero_eq_univ (isSurvivalProcess_slippageSurv α γ)
          (isMonotoneCensoring_slippageCens γ) g, univ_inter, mem_preimage, mem_ofPred_eq]
      have hcov0 : histUpTo slippageCov 0 (zeroAtSet J ω) = histUpTo slippageCov 0 ω := by
        funext i
        have hi0 : i = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (by omega)
        subst hi0
        simp only [histUpTo_apply, slippageCov_apply, slippageCovAux_zero]
        exact slippageBaselineCov_zeroAtSet h0J h1J ω
      rw [hcov0]
    let pA := Real.sigmoid (1 - 2 * boolIndReal (lbar 0).1 + boolIndReal (lbar 0).2 +
      boolIndReal (lbar 0).1 * boolIndReal (lbar 0).2)
    let g0 : Bool := g 0
    let pC := slippageCensProb γ g0 (lbar 0)
    let EA : Set ℝ := if g0 = true then {u | decide (u ≤ pA) = true}
      else {u | decide (u ≤ pA) = false}
    let EC : Set ℝ := {u | decide (u ≤ pC) = false}
    let jA : J := ⟨slotA0, Or.inl rfl⟩
    let jC : J := ⟨slotC 1, Or.inr rfl⟩
    let UJ : (ℕ → ℝ) → ℝ × ℝ := fun ω ↦ (ω slotA0, ω (slotC 1))
    have hUJ_indep : IndepFun (zeroAtSet J) UJ slippageMeasure :=
      (indepFun_zeroAtSet J).comp measurable_id
        ((measurable_pi_apply jA).prodMk (measurable_pi_apply jC))
    have hinter_eq : B ∩ {ω | slippageAct 0 ω = g 0 ∧
        nonObsIndicator (slippageCens γ) 1 ω = false} =
        zeroAtSet J ⁻¹' B ∩ UJ ⁻¹' (EA ×ˢ EC) := by
      rw [← hB_pre]
      ext ω
      simp only [mem_inter_iff, mem_ofPred_eq, nonObsIndicator_slippageCens, mem_preimage,
        mem_prod, UJ]
      refine ⟨fun ⟨hωB, hA, hC⟩ ↦ ⟨hωB, ?_⟩, fun ⟨hωB, hEA, hEC⟩ ↦ ⟨hωB, ?_⟩⟩
      · have hl0 : slippageBaselineCov ω = lbar 0 := by
          have h := congrFun hωB.2 ⟨0, Nat.zero_lt_one⟩
          simpa [histUpTo_apply] using h
        have hA' : slippageAct0 ω = g0 := by
          dsimp only [g0]; rw [← slippageAct_zero]; exact hA
        refine ⟨?_, ?_⟩
        · rw [slippageAct0_apply, hl0] at hA'
          cases hg0 : g0 <;> simpa [EA, hg0, pA] using hA'
        · simp only [slippageCens_apply, slippageCensAux_succ, slippageCensAux_zero,
            Bool.false_eq_true, ↓reduceIte, hA'] at hC
          have hl0' : slippageCovAux g0 0 ω = lbar 0 := by
            simpa [slippageCovAux_zero] using hl0
          rw [hl0'] at hC
          exact hC
      · have hl0 : slippageBaselineCov ω = lbar 0 := by
          have h := congrFun hωB.2 ⟨0, Nat.zero_lt_one⟩
          simpa [histUpTo_apply] using h
        have hA' : slippageAct0 ω = g0 := by
          rw [slippageAct0_apply, hl0]
          cases hg0 : g0 <;> simpa [EA, hg0, pA] using hEA
        refine ⟨by rw [slippageAct_zero]; exact hA', ?_⟩
        simp only [slippageCens_apply, slippageCensAux_succ, slippageCensAux_zero,
          Bool.false_eq_true, ↓reduceIte, hA']
        have hl0' : slippageCovAux g0 0 ω = lbar 0 := by
          simpa [slippageCovAux_zero] using hl0
        rw [hl0']
        exact hEC
    have hEA_meas : MeasurableSet EA := by
      cases hg0 : g0 <;> simp only [EA, hg0, Bool.false_eq_true, ↓reduceIte]
      · have heq : {u : ℝ | decide (u ≤ pA) = false} = Ioi pA := by ext u; simp
        rw [heq]; exact measurableSet_Ioi
      · have heq : {u : ℝ | decide (u ≤ pA) = true} = Iic pA := by ext u; simp
        rw [heq]; exact measurableSet_Iic
    have hEC_meas : MeasurableSet EC := by
      have heq : EC = Ioi pC := by ext u; simp [EC]
      rw [heq]; exact measurableSet_Ioi
    rw [hinter_eq, hUJ_indep.measure_inter_preimage_eq_mul _ _ hB_meas (hEA_meas.prod hEC_meas),
      ← hB_pre]
    have hpair : slippageMeasure (UJ ⁻¹' (EA ×ˢ EC)) =
        slippageUnitMeasure EA * slippageUnitMeasure EC := by
      have hne : slotA0 ≠ slotC 1 := by rw [slotA0_def, slotC_def]; omega
      have hind := iIndepFun_slippageCoord.indepFun hne
      have h1 : UJ ⁻¹' (EA ×ˢ EC) =
          (fun ω : ℕ → ℝ ↦ ω slotA0) ⁻¹' EA ∩ (fun ω : ℕ → ℝ ↦ ω (slotC 1)) ⁻¹' EC := rfl
      rw [h1, hind.measure_inter_preimage_eq_mul _ _ hEA_meas hEC_meas,
        ← Measure.map_apply (measurable_pi_apply slotA0) hEA_meas,
        ← Measure.map_apply (measurable_pi_apply (slotC 1)) hEC_meas,
        slippageMeasure_def, Measure.infinitePi_map_eval, Measure.infinitePi_map_eval]
    rw [hpair]
    have hEA_pos : slippageUnitMeasure EA ≠ 0 := by
      rw [← measureReal_ne_zero_iff]
      cases hg0 : g0 <;> simp only [EA, hg0, Bool.false_eq_true, ↓reduceIte]
      · rw [slippageUnitMeasure_real_gt (Real.sigmoid_nonneg _) (Real.sigmoid_le_one _)]
        linarith [Real.sigmoid_lt_one (1 - 2 * boolIndReal (lbar 0).1 + boolIndReal (lbar 0).2 +
          boolIndReal (lbar 0).1 * boolIndReal (lbar 0).2)]
      · rw [slippageUnitMeasure_real_le (Real.sigmoid_nonneg _) (Real.sigmoid_le_one _)]
        exact (Real.sigmoid_pos _).ne'
    have hEC_pos : slippageUnitMeasure EC ≠ 0 := by
      rw [← measureReal_ne_zero_iff]
      dsimp only [EC]
      rw [slippageUnitMeasure_real_gt
        (by dsimp only [pC]; rw [slippageCensProb_def]; exact Real.sigmoid_nonneg _)
        (by dsimp only [pC]; rw [slippageCensProb_def]; exact Real.sigmoid_le_one _)]
      dsimp only [pC]
      rw [slippageCensProb_def]
      linarith [Real.sigmoid_lt_one (γ - boolIndReal g0 + boolIndReal (lbar 0).1 +
        boolIndReal (lbar 0).2)]
    exact mul_ne_zero hPB.ne' (mul_ne_zero hEA_pos hEC_pos)
  · have hB_pre : B = zeroAt (slotC k) ⁻¹' B := by
      ext ω
      simp only [B, mem_inter_iff, mem_preimage]
      have hpre : zeroAt (slotC k) ω ∈
          stratumSurvUncens slippageAct (slippageCens γ) (slippageSurv α γ) g (k - 1) ↔
          ω ∈ stratumSurvUncens slippageAct (slippageCens γ) (slippageSurv α γ) g (k - 1) := by
        have h := Set.ext_iff.mp (stratumSurvUncens_zeroAt_slotC α γ g (by omega : k - 1 < k)) ω
        simpa [mem_preimage] using h
      rw [hpre]
      have hcov : histUpTo slippageCov (k - 1) (zeroAt (slotC k) ω) =
          histUpTo slippageCov (k - 1) ω := by
        funext i; simp only [histUpTo_apply]; exact slippageCov_zeroAt_slotC k i.1 ω
      simp only [mem_ofPred_eq, hcov]
    let lastIdx : Fin (k - 1 + 1) := ⟨k - 1, Nat.lt_succ_self _⟩
    let g0 : Bool := g 0
    let pC := slippageCensProb γ g0 (lbar lastIdx)
    let EC : Set ℝ := {u | decide (u ≤ pC) = false}
    have hinter_eq : B ∩ {ω | slippageAct (k - 1) ω = g (k - 1) ∧
        nonObsIndicator (slippageCens γ) k ω = false} =
        zeroAt (slotC k) ⁻¹' B ∩ (fun ω ↦ ω (slotC k)) ⁻¹' EC := by
      rw [← hB_pre]
      ext ω
      simp only [mem_inter_iff, mem_ofPred_eq, nonObsIndicator_slippageCens, mem_preimage, EC]
      obtain ⟨m, hm⟩ : ∃ m, k - 1 = m + 1 := ⟨k - 2, by omega⟩
      have hk_eq : k = m + 2 := by omega
      have hC_step : ∀ hωB : ω ∈ B,
          slippageCens γ k () ω = decide (ω (slotC k) ≤ pC) := by
        intro hωB
        have hS := mem_stratumSurvUncens_iff.mp hωB.1
        have hA0 : slippageAct0 ω = g0 := by
          dsimp only [g0]; rw [← slippageAct_zero]; exact hS.2.1 0 (by omega)
        have hCk1 : slippageCensAux γ g0 (m + 1) ω = false := by
          have h := hS.2.2 (k - 1) le_rfl
          rw [nonObsIndicator_slippageCens] at h
          simpa [hA0, hm] using h
        have hl : slippageCovAux g0 (m + 1) ω = lbar lastIdx := by
          have h1 := congrFun hωB.2 lastIdx
          simp only [histUpTo_apply, slippageCov_apply, hA0] at h1
          change slippageCovAux g0 (k - 1) ω = lbar lastIdx at h1
          rw [hm] at h1
          exact h1
        rw [hk_eq, slippageCens_apply, hA0, slippageCensAux_succ, hCk1]
        simp only [Bool.false_eq_true, ↓reduceIte, hl, pC]
      refine ⟨fun ⟨hωB, _, hC⟩ ↦ ⟨hωB, ?_⟩, fun ⟨hωB, hEC⟩ ↦ ⟨hωB, ?_, ?_⟩⟩
      · rwa [hC_step hωB] at hC
      · rw [hm]; rfl
      · rw [hC_step hωB]; exact hEC
    have hEC_meas : MeasurableSet EC := by
      have heq : EC = Ioi pC := by ext u; simp [EC]
      rw [heq]; exact measurableSet_Ioi
    rw [hinter_eq,
      (indepFun_zeroAt (slotC k)).measure_inter_preimage_eq_mul _ _ hB_meas hEC_meas, ← hB_pre,
      ← Measure.map_apply (measurable_pi_apply (slotC k)) hEC_meas, slippageMeasure_def,
      Measure.infinitePi_map_eval, ← slippageMeasure_def]
    have hEC_pos : slippageUnitMeasure EC ≠ 0 := by
      rw [← measureReal_ne_zero_iff]
      dsimp only [EC]
      rw [slippageUnitMeasure_real_gt
        (by dsimp only [pC]; rw [slippageCensProb_def]; exact Real.sigmoid_nonneg _)
        (by dsimp only [pC]; rw [slippageCensProb_def]; exact Real.sigmoid_le_one _)]
      dsimp only [pC]
      rw [slippageCensProb_def]
      linarith [Real.sigmoid_lt_one (γ - boolIndReal g0 + boolIndReal (lbar lastIdx).1 +
        boolIndReal (lbar lastIdx).2)]
    exact mul_ne_zero hPB.ne' hEC_pos

/-- Joint inhabitation of causal class $\mathcal{M}_1$ (`IsInClassM1`) for ALL parameters
`(α, γ) ∈ ℝ²` and all horizons `K : ℕ`. -/
theorem isInClassM1_slippage (α γ : ℝ) (K : ℕ) :
    IsInClassM1 slippageMeasure slippageCov slippageAct (slippageCens γ) (slippageSurv α γ)
      slippageCovElim (slippageSurvElim α) slippageRegime K := by
  rw [isInClassM1_iff]
  exact ⟨condCensoringExchangeable_slippage α γ slippageRegime K,
    condTreatmentExchangeableElim_slippage α γ slippageRegime K,
    isConsistentElim_slippage α γ slippageRegime K,
    hasSequentialPositivity_slippage α γ slippageRegime K⟩

/-- Explicit horizon-`K = 5` non-vacuity witness for $\mathcal{M}_1$ matching `newmain.tex:746`. -/
theorem isInClassM1_slippage_five (α γ : ℝ) :
    IsInClassM1 slippageMeasure slippageCov slippageAct (slippageCens γ) (slippageSurv α γ)
      slippageCovElim (slippageSurvElim α) slippageRegime 5 :=
  isInClassM1_slippage α γ 5

/-- When $\alpha = 0$, the Section 7 data-generating mechanism inhabits causal class $\mathcal{M}_2$
(`IsInClassM2`) for all $\gamma \in \mathbb{R}$ and all horizons `K : ℕ`. -/
theorem isInClassM2_slippage_zero (γ : ℝ) (K : ℕ) :
    IsInClassM2 slippageMeasure slippageCov slippageAct (slippageCens γ) (slippageSurv 0 γ)
      (slippageSurvElim 0) slippageCovNat (slippageCensNat γ) (slippageSurvNat 0 γ)
      slippageRegime K := by
  rw [isInClassM2_iff]
  have hnat_eq : slippageSurvNat 0 γ slippageRegime = slippageSurvElim 0 slippageRegime :=
    funext₂ (slippageSurvNat_zero_eq_elim γ slippageRegime)
  refine ⟨fun k _ _ ↦ rightCensoringIrrelevance_slippage_zero γ k,
    hasSequentialPositivity_slippage 0 γ slippageRegime K, ?_, ?_,
    isConsistentNat_slippage 0 γ slippageRegime K⟩
  · rw [condIndepNonObsNat_iff]
    intro k hk1 hkK
    rw [hnat_eq]
    have hex := (condCensoringExchangeable_iff.mp
      (condCensoringExchangeable_slippage 0 γ slippageRegime K)) k hk1 hkK
    have hcomp := hex.comp measurable_id (measurable_pi_apply ())
    have hZ : ((fun f : Unit → Bool ↦ f ()) ∘ fun ω j ↦ slippageCens γ k j ω) =
        nonObsIndicator (slippageCens γ) k := by
      ext ω; simp
    rw [Function.id_comp, hZ] at hcomp
    exact hcomp
  · rw [condTreatmentExchangeableNat_iff]
    intro k hk1 hkK
    rw [hnat_eq]
    exact (condTreatmentExchangeableElim_iff.mp
      (condTreatmentExchangeableElim_slippage 0 γ slippageRegime K)) k hk1 hkK

/-- Explicit horizon-`K = 5` non-vacuity witness for $\mathcal{M}_2$ at $\alpha = 0$. -/
theorem isInClassM2_slippage_zero_five (γ : ℝ) :
    IsInClassM2 slippageMeasure slippageCov slippageAct (slippageCens γ) (slippageSurv 0 γ)
      (slippageSurvElim 0) slippageCovNat (slippageCensNat γ) (slippageSurvNat 0 γ)
      slippageRegime 5 :=
  isInClassM2_slippage_zero γ 5

/-- When $\alpha = 0$, factual conditional independence `CondIndepNonObsFactual` (Assumption 2.1b)
holds for all $\gamma \in \mathbb{R}$ and `K : ℕ`. -/
theorem condIndepNonObsFactual_slippage_zero (γ : ℝ) (K : ℕ) :
    CondIndepNonObsFactual slippageMeasure slippageCov slippageAct (slippageCens γ)
      (slippageSurv 0 γ) K := by
  rw [condIndepNonObsFactual_iff]
  intro k hk1 _
  let S : Set (ℕ → ℝ) := {ω | ∀ m < k, nonObsIndicator (slippageCens γ) m ω = false}
  have hS_meas : MeasurableSet S := by
    have heq : S = ⋂ m : Fin k, nonObsIndicator (slippageCens γ) m.1 ⁻¹' {false} := by
      ext ω; simp [S, Fin.forall_iff]
    rw [heq]
    exact MeasurableSet.iInter fun m ↦
      (measurable_nonObsIndicator (measurable_slippageCens γ m.1)) (measurableSet_singleton false)
  have hS_eq : S = zeroAt (slotC k) ⁻¹' S := by
    ext ω
    simp only [S, mem_preimage, mem_ofPred_eq, nonObsIndicator_slippageCens, slippageCens_apply]
    refine ⟨fun h m hm ↦ ?_, fun h m hm ↦ ?_⟩
    · simpa [slippageAct0_zeroAt_slotC, slippageCensAux_zeroAt_slotC_of_lt γ _ hm] using h m hm
    · simpa [slippageAct0_zeroAt_slotC, slippageCensAux_zeroAt_slotC_of_lt γ _ hm] using h m hm
  let W := fun ω : ℕ → ℝ ↦
    (histUpTo slippageCov (k - 1) ω, histUpTo slippageAct (k - 1) ω,
      histUpTo (slippageSurv 0 γ) (k - 1) ω)
  have hW_meas : Measurable W :=
    (measurable_histUpTo measurable_slippageCov (k - 1)).prodMk
      ((measurable_histUpTo measurable_slippageAct (k - 1)).prodMk
        (measurable_histUpTo (measurable_slippageSurv 0 γ) (k - 1)))
  have hW_eq : W = W ∘ zeroAt (slotC k) := by
    funext ω
    simp only [W, Function.comp_apply, Prod.mk.injEq]
    refine ⟨funext fun i ↦ ?_, funext fun i ↦ ?_, funext fun i ↦ ?_⟩
    · simp only [histUpTo_apply]; exact (slippageCov_zeroAt_slotC k i.1 ω).symm
    · simp only [histUpTo_apply]
      cases hi : i.1 with
      | zero => rw [slippageAct_zero, slippageAct_zero, slippageAct0_zeroAt_slotC]
      | succ j => rfl
    · simp only [histUpTo_apply]; exact (slippageSurv_zero_zeroAt_slotC γ k i.1 ω).symm
  let X := fun ω : ℕ → ℝ ↦
    (futureFrom (slippageSurv 0 γ) k K ω, futureFrom slippageCov k K ω,
      futureFrom slippageAct k K ω)
  have hX_meas : Measurable X :=
    (measurable_futureFrom (measurable_slippageSurv 0 γ) k K).prodMk
      ((measurable_futureFrom measurable_slippageCov k K).prodMk
        (measurable_futureFrom measurable_slippageAct k K))
  let idx0 : Fin (k - 1 + 1) := ⟨0, Nat.zero_lt_succ _⟩
  let lastIdx : Fin (k - 1 + 1) := ⟨k - 1, Nat.lt_succ_self _⟩
  let φZ : (((Fin (k - 1 + 1) → Bool × Bool) × ((i : Fin (k - 1 + 1)) → SlippageActSpace i.1) ×
      (Fin (k - 1 + 1) → Bool)) × ℝ) → Bool :=
    fun p ↦ decide (p.2 ≤ slippageCensProb γ (p.1.2.1 idx0) (p.1.1 lastIdx))
  have hφZ : Measurable φZ :=
    measurable_decide_le measurable_snd
      ((measurable_finite_real (fun w : (Fin (k - 1 + 1) → Bool × Bool) ×
          ((i : Fin (k - 1 + 1)) → SlippageActSpace i.1) × (Fin (k - 1 + 1) → Bool) ↦
        slippageCensProb γ (w.2.1 idx0) (w.1 lastIdx))).comp measurable_fst)
  refine condIndepOn_of_indepFun_noise (measurable_zeroAt (slotC k))
    (measurable_pi_apply (slotC k)) (indepFun_zeroAt (slotC k)) hX_meas
    (measurable_nonObsIndicator (measurable_slippageCens γ k)) hW_meas hS_meas hS_eq hW_meas
    hW_eq hX_meas (fun ω _ ↦ ?_) hφZ (fun ω hω ↦ ?_)
  · simp only [X, Prod.mk.injEq]
    refine ⟨funext fun m ↦ ?_, funext fun m ↦ ?_, funext fun m ↦ ?_⟩
    · simp only [futureFrom_apply]; exact (slippageSurv_zero_zeroAt_slotC γ k m.1.1 ω).symm
    · simp only [futureFrom_apply]; exact (slippageCov_zeroAt_slotC k m.1.1 ω).symm
    · simp only [futureFrom_apply]
      cases m.1.1 with
      | zero => rw [slippageAct_zero, slippageAct_zero, slippageAct0_zeroAt_slotC]
      | succ j => rfl
  · have hCk1 : slippageCensAux γ (slippageAct0 ω) (k - 1) ω = false := by
      have h := hω (k - 1) (by omega)
      simpa using h
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk1
    have hsub : m + 1 - 1 = m := Nat.add_sub_cancel m 1
    have hCk1' : slippageCensAux γ (slippageAct0 ω) m ω = false := by rwa [hsub] at hCk1
    have hcov : (W ω).1 lastIdx = slippageCovAux (slippageAct0 ω) m ω := by
      simp [W, histUpTo_apply, lastIdx, hsub]
    have hact : ((W ω).2.1 idx0 : Bool) = slippageAct0 ω := by
      dsimp only [W]
      rw [histUpTo_apply]
      dsimp only [idx0]
      rw [slippageAct_zero]
    simp only [nonObsIndicator_slippageCens, slippageCens_apply, slippageCensAux_succ, φZ,
      hcov, hact]
    rw [hCk1']
    simp

/-- When $\alpha = 0$, the Section 7 data-generating mechanism inhabits causal class
$\mathcal{M}_2'$ (`IsInClassM2Prime`) for all $\gamma \in \mathbb{R}$ and `K : ℕ`. -/
theorem isInClassM2Prime_slippage_zero (γ : ℝ) (K : ℕ) :
    IsInClassM2Prime slippageMeasure slippageCov slippageAct (slippageCens γ) (slippageSurv 0 γ)
      slippageCovNat (slippageCensNat γ) (slippageSurvNat 0 γ) slippageRegime K := by
  rw [isInClassM2Prime_iff]
  have hnat_eq : slippageSurvNat 0 γ slippageRegime = slippageSurvElim 0 slippageRegime :=
    funext₂ (slippageSurvNat_zero_eq_elim γ slippageRegime)
  refine ⟨hasSequentialPositivity_slippage 0 γ slippageRegime K,
    condIndepNonObsFactual_slippage_zero γ K, ?_, isConsistentNat_slippage 0 γ slippageRegime K⟩
  rw [condTreatmentExchangeableUncensFree_iff]
  intro k hk1 hkK
  rw [hnat_eq]
  rcases eq_or_lt_of_le hk1 with rfl | hk2
  · have hadh0 : stratumSurvAdherent slippageAct (slippageSurv 0 γ) slippageRegime 0 = univ := by
      ext ω
      simp only [mem_stratumSurvAdherent_iff, mem_univ, iff_true]
      refine ⟨fun i hi ↦ ?_, fun i hi ↦ absurd hi (Nat.not_lt_zero i)⟩
      obtain rfl : i = 0 := by omega
      simp
    have hunc0 : stratumSurvUncens slippageAct (slippageCens γ) (slippageSurv 0 γ)
        slippageRegime 0 = univ :=
      stratumSurvUncens_zero_eq_univ (isSurvivalProcess_slippageSurv 0 γ)
        (isMonotoneCensoring_slippageCens γ) slippageRegime
    have hex := (condTreatmentExchangeableElim_iff.mp
      (condTreatmentExchangeableElim_slippage 0 γ slippageRegime K)) 1 le_rfl hkK
    simpa [Nat.sub_self, hadh0, hunc0] using hex
  · obtain ⟨m, hm⟩ : ∃ m, k - 1 = m + 1 := ⟨k - 2, by omega⟩
    rw [condIndepOn_def, hm]
    exact condIndepFun_const_right _ ()

/-- When $\alpha = 0$, the Section 7 data-generating mechanism inhabits
`IsInClassM2PrimeWithIrrelevance` for all $\gamma \in \mathbb{R}$ and `K : ℕ`. -/
theorem isInClassM2PrimeWithIrrelevance_slippage_zero (γ : ℝ) (K : ℕ) :
    IsInClassM2PrimeWithIrrelevance slippageMeasure slippageCov slippageAct (slippageCens γ)
      (slippageSurv 0 γ) (slippageSurvElim 0) slippageCovNat (slippageCensNat γ)
      (slippageSurvNat 0 γ) slippageRegime K := by
  rw [isInClassM2PrimeWithIrrelevance_iff]
  exact ⟨fun k _ _ ↦ rightCensoringIrrelevance_slippage_zero γ k,
    isInClassM2Prime_slippage_zero γ K⟩

/-- Explicit horizon-`K = 5` joint non-vacuity witness for $\mathcal{M}_1 \cap \mathcal{M}_2 \cap
\mathcal{M}_2'$ at $\alpha = 0$. -/
theorem isInClassM2PrimeWithIrrelevance_slippage_zero_five (γ : ℝ) :
    IsInClassM2PrimeWithIrrelevance slippageMeasure slippageCov slippageAct (slippageCens γ)
      (slippageSurv 0 γ) (slippageSurvElim 0) slippageCovNat (slippageCensNat γ)
      (slippageSurvNat 0 γ) slippageRegime 5 :=
  isInClassM2PrimeWithIrrelevance_slippage_zero γ 5

end CausalClassWitnesses

end

end Papers.arxiv_2511_17379
