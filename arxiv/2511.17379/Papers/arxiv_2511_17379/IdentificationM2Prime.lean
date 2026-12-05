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

public import Papers.arxiv_2511_17379.CondDistribChainRule

import PaperLib.Probability.Kernel.SharedCondLaw
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Papers.arxiv_2511_17379.FactualCensoringEquiv
import Papers.arxiv_2511_17379.IdentificationM1M2
import TauCeti.Probability.Independence.Conditional

/-!
# Identification under Causal Model Class $\mathcal{M}_2'$

Proves the Section 6 (`newmain.tex:728-734`) longitudinal $g$-formula identification theorems under
causal model class $\mathcal{M}_2'$ via the monotone-$\Delta_k$ equivalence
`condIndepNonObsFactual_iff_histDelta`, sequential absolute continuity of the uncensored-free vs.
uncensored covariate-history pushforwards, and `ProbabilityTheory.SharedCondLaw` density transfer
in Lan Wen, Aaron L. Sarvet, and Jessica G. Young, *"On treating right-censoring events like
treatments"* (`arXiv:2511.17379v1`).

## Main declarations

- `Papers.arxiv_2511_17379.psi2_eq_gFormula_of_isInClassM2Prime`
- `Papers.arxiv_2511_17379.psi2_eq_gFormula_of_isInClassM2PrimeWithIrrelevance`
- `Papers.arxiv_2511_17379.psi1_eq_gFormula_of_isInClassM1_or_isInClassM2PrimeWithIrrelevance`
- `Papers.arxiv_2511_17379.causalContrast2_eq_gFormula_sub_of_isInClassM2Prime`

## Source correspondence

- `newmain.tex:728-734` (Section 6 $\mathcal{M}_2'$ extension of Proposition 3):
  `psi2_eq_gFormula_of_isInClassM2Prime`,
  `psi2_eq_gFormula_of_isInClassM2PrimeWithIrrelevance`,
  `psi1_eq_gFormula_of_isInClassM1_or_isInClassM2PrimeWithIrrelevance`,
  `causalContrast2_eq_gFormula_sub_of_isInClassM2Prime`.

## Formalization Notes

- `newmain.tex:730`: Identification holds under the repaired $A_{k-1}$-indexed uncensored-free
  treatment exchangeability assumption (`CondTreatmentExchangeableUncensFree`); see
  `README.md#formalization-notes` and
  `ErrataCounterexamples.lean`.
- `newmain.tex:733`: $\mathcal{M}_2'$ identifies $\Psi_2^g$ without right-censoring event
  irrelevance (`IsInClassM2Prime`), whereas identifying $\Psi_1^g$ additionally requires
  right-censoring event irrelevance (`IsInClassM2PrimeWithIrrelevance`).
-/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal ProbabilityTheory

namespace Papers.arxiv_2511_17379

public section

section IdentificationM2Prime

private lemma mul_ae_eq_of_cond_true_map_ae_eq {Ω 𝒲 : Type*} [MeasurableSpace Ω]
    [MeasurableSpace 𝒲] {μ : Measure Ω} [IsFiniteMeasure μ] {B : Ω → Bool} {W : Ω → 𝒲}
    (hB : Measurable B) (hW : Measurable W) {I₁ I₂ : 𝒲 → ℝ}
    (hI₁ : Measurable I₁) (hI₂ : Measurable I₂)
    (hae : I₁ =ᵐ[(μ[|B ⁻¹' {true}]).map W] I₂) :
    (fun w ↦ (condDistrib B W μ w).real {true} * I₁ w) =ᵐ[μ.map W]
      (fun w ↦ (condDistrib B W μ w).real {true} * I₂ w) := by
  let N : Set 𝒲 := {w | I₁ w ≠ I₂ w}
  have hN : MeasurableSet N := (measurableSet_eq_fun hI₁ hI₂).compl
  have hN_map : (μ[|B ⁻¹' {true}]).map W N = 0 := by
    change ∀ᵐ w ∂(μ[|B ⁻¹' {true}]).map W, I₁ w = I₂ w at hae
    rw [ae_iff] at hae
    exact hae
  have hμ_null : μ (W ⁻¹' N ∩ B ⁻¹' {true}) = 0 := by
    by_cases hμB : μ (B ⁻¹' {true}) = 0
    · exact measure_mono_null inter_subset_right hμB
    · rw [Measure.map_apply hW hN,
        cond_apply (hB (measurableSet_singleton true))] at hN_map
      rcases mul_eq_zero.mp hN_map with hinv | hinter
      · exact absurd hinv (ENNReal.inv_ne_zero.mpr (measure_ne_top μ _))
      · rwa [inter_comm] at hinter
  have hint_zero : (∫ w in N, (condDistrib B W μ w).real {true} ∂(μ.map W)) = 0 := by
    rw [setIntegral_condDistrib_bool_map_eq_measureReal hB hW hN, measureReal_def]
    rw [show W ⁻¹' N ∩ {ω | B ω = true} = W ⁻¹' N ∩ B ⁻¹' {true} from rfl,
      hμ_null, ENNReal.toReal_zero]
  have hf_meas : Measurable (fun w ↦ (condDistrib B W μ w).real {true}) := by
    simp_rw [measureReal_def]
    exact (Kernel.measurable_coe _ (measurableSet_singleton true)).ennreal_toReal
  have hf_int : Integrable (fun w ↦ (condDistrib B W μ w).real {true}) (μ.map W) := by
    refine Integrable.of_mem_Icc 0 1 hf_meas.aemeasurable (Eventually.of_forall fun w ↦ ?_)
    refine ⟨measureReal_nonneg, ?_⟩
    rw [measureReal_def]
    exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one)
  have hae_zero_N : (fun w ↦ (condDistrib B W μ w).real {true}) =ᵐ[(μ.map W).restrict N] 0 :=
    (setIntegral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall fun _ ↦ measureReal_nonneg)
      hf_int.integrableOn).mp hint_zero
  change ∀ᵐ w ∂(μ.map W).restrict N, (condDistrib B W μ w).real {true} = 0 at hae_zero_N
  rw [ae_restrict_iff' hN] at hae_zero_N
  filter_upwards [hae_zero_N] with w hw
  by_cases heq : I₁ w = I₂ w
  · rw [heq]
  · have h0 : (condDistrib B W μ w).real {true} = 0 := hw heq
    simp [h0]

private lemma condIndepOn_prod_left_cond {Ω 𝒳 𝒵 𝒲 : Type*} [mΩ : MeasurableSpace Ω]
    [StandardBorelSpace Ω] [MeasurableSpace 𝒳] [MeasurableSpace 𝒵] [MeasurableSpace 𝒲]
    {P : Measure Ω} {X : Ω → 𝒳} {Z : Ω → 𝒵} {W : Ω → 𝒲} {S : Set Ω}
    (hCI : CondIndepOn P X Z W S) (hX : Measurable X) (hZ : Measurable Z) (hW : Measurable W) :
    CondIndepOn P (fun ω ↦ (X ω, W ω)) Z W S := by
  rw [condIndepOn_iff_condIndepFun hW, condIndepFun_iff_condIndep] at hCI ⊢
  let mX := MeasurableSpace.comap X inferInstance
  let mW := MeasurableSpace.comap W inferInstance
  let mZ := MeasurableSpace.comap Z inferInstance
  have hmX : mX ≤ mΩ := hX.comap_le
  have hmW : mW ≤ mΩ := hW.comap_le
  have hmZ : mZ ≤ mΩ := hZ.comap_le
  have hprod : MeasurableSpace.comap (fun ω ↦ (X ω, W ω)) inferInstance = mX ⊔ mW := by
    change MeasurableSpace.comap (fun ω ↦ (X ω, W ω))
      (MeasurableSpace.comap Prod.fst inferInstance ⊔
        MeasurableSpace.comap Prod.snd inferInstance) = mX ⊔ mW
    rw [MeasurableSpace.comap_sup, MeasurableSpace.comap_comp, MeasurableSpace.comap_comp]
    rfl
  rw [hprod]
  refine TauCeti.Probability.condIndep_of_indicator_condExp_eq (sup_le hmX hmW) hmW hmZ
    fun H hH ↦ ?_
  rw [sup_assoc, sup_idem]
  exact TauCeti.Probability.condExp_indicator_sup_eq_of_condIndep hmX hmW hmZ hCI hH

private lemma cond_map_ac_of_restrict_map_ac {Ω 𝒲 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒲]
    {P : Measure Ω} [IsFiniteMeasure P] {W : Ω → 𝒲} (hW : Measurable W) {S T : Set Ω}
    (hac : (P.restrict S).map W ≪ (P.restrict T).map W) :
    (P[|S]).map W ≪ (P[|T]).map W := by
  by_cases hPT : P T = 0
  · have hPS : P S = 0 := by
      have hT0 : (P.restrict T).map W univ = 0 := by
        rw [Measure.map_apply hW MeasurableSet.univ, preimage_univ, Measure.restrict_apply_univ,
          hPT]
      have hS0 : (P.restrict S).map W univ = 0 := hac hT0
      rwa [Measure.map_apply hW MeasurableSet.univ, preimage_univ, Measure.restrict_apply_univ] at
        hS0
    rw [cond_eq_zero_of_meas_eq_zero hPS, Measure.map_zero]
    exact Measure.AbsolutelyContinuous.zero _
  · refine Measure.AbsolutelyContinuous.mk fun D hD hzero ↦ ?_
    rw [Measure.map_apply hW hD, cond_apply' (hW hD) P] at hzero ⊢
    rcases mul_eq_zero.mp hzero with hinv | hTR
    · exact absurd hinv (ENNReal.inv_ne_zero.mpr (measure_ne_top P T))
    · have hT0 : (P.restrict T).map W D = 0 := by
        rwa [Measure.map_apply hW hD, Measure.restrict_apply (hW hD), inter_comm]
      have hS0 : (P.restrict S).map W D = 0 := hac hT0
      rw [Measure.map_apply hW hD, Measure.restrict_apply (hW hD), inter_comm] at hS0
      rw [hS0, mul_zero]

variable {Ω J : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω]
  {ℒ 𝒜 : ℕ → Type*} [∀ i, MeasurableSpace (ℒ i)] [∀ i, MeasurableSpace (𝒜 i)]

private lemma condIndepOn_factual_adherent [Countable J] [∀ i, MeasurableSingletonClass (𝒜 i)]
    {P : Measure Ω} [IsFiniteMeasure P]
    {L : (i : ℕ) → Ω → ℒ i} {A : (i : ℕ) → Ω → 𝒜 i}
    {C : ℕ → J → Ω → Bool} {Y : ℕ → Ω → Bool} (g : (i : ℕ) → 𝒜 i) {K m : ℕ}
    (hC_mono : IsMonotoneCensoring C)
    (hL : ∀ i, Measurable (L i)) (hA : ∀ i, Measurable (A i))
    (hC : ∀ i j, Measurable (C i j)) (hY : ∀ i, Measurable (Y i))
    (hFact : CondIndepNonObsFactual P L A C Y K) (hmK : m + 1 ≤ K) :
    CondIndepOn P (fun ω ↦ (Y (m + 1) ω, L (m + 1) ω)) (histUpTo (nonObsIndicator C) (m + 1))
      (covHist L m) (stratumSurvAdherent A Y g m ∩ A m ⁻¹' {g m}) := by
  have hAll := (condIndepNonObsFactual_iff_histDelta hC_mono hL hA hC hY K).mp hFact
    (m + 1) (by omega) hmK
  have hproj_meas : Measurable
      (fun p : ((i : {i : Fin (K + 1) // m + 1 ≤ i.1}) → Bool) ×
          ((i : {i : Fin (K + 1) // m + 1 ≤ i.1}) → ℒ i.1.1) ×
          ((i : {i : Fin (K + 1) // m + 1 ≤ i.1}) → 𝒜 i.1.1) ↦
        (p.1 ⟨⟨m + 1, by omega⟩, le_rfl⟩, p.2.1 ⟨⟨m + 1, by omega⟩, le_rfl⟩)) :=
    ((measurable_pi_apply (⟨⟨m + 1, by omega⟩, le_rfl⟩ :
        {i : Fin (K + 1) // m + 1 ≤ i.1})).comp measurable_fst).prodMk
      ((measurable_pi_apply (⟨⟨m + 1, by omega⟩, le_rfl⟩ :
        {i : Fin (K + 1) // m + 1 ≤ i.1})).comp (measurable_fst.comp measurable_snd))
  have hproj := hAll.comp hproj_meas measurable_id
  have hproj_eq : (fun p : ((i : {i : Fin (K + 1) // m + 1 ≤ i.1}) → Bool) ×
        ((i : {i : Fin (K + 1) // m + 1 ≤ i.1}) → ℒ i.1.1) ×
        ((i : {i : Fin (K + 1) // m + 1 ≤ i.1}) → 𝒜 i.1.1) ↦
      (p.1 ⟨⟨m + 1, by omega⟩, le_rfl⟩, p.2.1 ⟨⟨m + 1, by omega⟩, le_rfl⟩)) ∘
      (fun ω ↦ (futureFrom Y (m + 1) K ω, futureFrom L (m + 1) K ω,
        futureFrom A (m + 1) K ω)) =
      fun ω ↦ (Y (m + 1) ω, L (m + 1) ω) := by
    funext ω
    simp [futureFrom_apply]
  rw [hproj_eq, Function.id_comp, Nat.add_sub_cancel] at hproj
  let w₀ : ((i : Fin (m + 1)) → 𝒜 i.1) × (Fin (m + 1) → Bool) :=
    (fun i ↦ g i.1, fun _ ↦ true)
  have hw₀ : MeasurableSet ({w₀} : Set (((i : Fin (m + 1)) → 𝒜 i.1) × (Fin (m + 1) → Bool))) := by
    have heq : ({w₀} : Set (((i : Fin (m + 1)) → 𝒜 i.1) × (Fin (m + 1) → Bool))) =
        (⋂ i : Fin (m + 1), (fun p : ((i : Fin (m + 1)) → 𝒜 i.1) × (Fin (m + 1) → Bool) ↦
          p.1 i) ⁻¹' {g i.1}) ∩
        (⋂ i : Fin (m + 1), (fun p : ((i : Fin (m + 1)) → 𝒜 i.1) × (Fin (m + 1) → Bool) ↦
          p.2 i) ⁻¹' {true}) := by
      ext ⟨a, y⟩
      simp [w₀, Prod.ext_iff, funext_iff]
    rw [heq]
    exact (MeasurableSet.iInter fun i ↦
        ((measurable_pi_apply i).comp measurable_fst) (measurableSet_singleton (g i.1))).inter
      (MeasurableSet.iInter fun i ↦
        ((measurable_pi_apply i).comp measurable_snd) (measurableSet_singleton true))
  have hcond := condIndepOn_of_eq_on_cond hproj ((hY (m + 1)).prodMk (hL (m + 1)))
    (measurable_histUpTo (fun j ↦ measurable_nonObsIndicator (hC j)) (m + 1))
    (measurable_histUpTo hL m)
    ((measurable_histUpTo hA m).prodMk (measurable_histUpTo hY m))
    MeasurableSet.univ hw₀
  have hset : univ ∩ {ω | (histUpTo A m ω, histUpTo Y m ω) = w₀} =
      stratumSurvAdherent A Y g m ∩ A m ⁻¹' {g m} := by
    ext ω
    simp only [univ_inter, mem_ofPred_eq, mem_inter_iff, mem_stratumSurvAdherent_iff, mem_preimage,
      mem_singleton_iff, Prod.ext_iff, funext_iff, histUpTo_apply, Fin.forall_iff, Nat.lt_succ_iff,
      w₀]
    constructor
    · rintro ⟨hAω, hYω⟩
      exact ⟨⟨fun i hi ↦ hYω i hi, fun i hi ↦ hAω i (by omega)⟩, hAω m le_rfl⟩
    · rintro ⟨⟨hYω, hAω⟩, hAm⟩
      refine ⟨fun i hi ↦ ?_, fun i hi ↦ hYω i hi⟩
      rcases eq_or_lt_of_le hi with rfl | hlt
      · exact hAm
      · exact hAω i hlt
  rw [hset] at hcond
  exact (condIndepOn_covHist_iff_histUpTo L m).mpr hcond

private lemma restrict_map_covHist_absolutelyContinuous [Countable J]
    [∀ i, MeasurableSingletonClass (𝒜 i)]
    {P : Measure Ω} [IsFiniteMeasure P]
    {L : (i : ℕ) → Ω → ℒ i} {A : (i : ℕ) → Ω → 𝒜 i}
    {C : ℕ → J → Ω → Bool} {Y : ℕ → Ω → Bool} (g : (i : ℕ) → 𝒜 i) {K : ℕ}
    (hY_surv : IsSurvivalProcess Y) (hC_mono : IsMonotoneCensoring C)
    (hL : ∀ i, Measurable (L i)) (hA : ∀ i, Measurable (A i))
    (hC : ∀ i j, Measurable (C i j)) (hY : ∀ i, Measurable (Y i))
    (hPos : HasSequentialPositivity P L A C Y g K)
    (hFact : CondIndepNonObsFactual P L A C Y K) :
    ∀ m ≤ K,
      (P.restrict (stratumSurvAdherent A Y g m)).map (covHist L m) ≪
        (P.restrict (stratumSurvUncens A C Y g m)).map (covHist L m) := by
  have hPosCov := hasSequentialPositivity_iff_covHist.mp hPos
  intro m hmK
  induction m with
  | zero =>
      have hadh0 : stratumSurvAdherent A Y g 0 = univ := by
        ext ω
        simp only [mem_stratumSurvAdherent_iff, mem_univ, iff_true]
        refine ⟨fun i hi ↦ ?_, fun i hi ↦ absurd hi (Nat.not_lt_zero i)⟩
        obtain rfl : i = 0 := by omega
        exact (isSurvivalProcess_iff.mp hY_surv).1 ω
      rw [hadh0, stratumSurvUncens_zero_eq_univ hY_surv hC_mono g]
  | succ m ih =>
      have ih_m := ih (by omega)
      refine Measure.AbsolutelyContinuous.mk fun D_next hD_next hzero ↦ ?_
      let Δ := nonObsIndicator C
      have hΔ : ∀ j, Measurable (Δ j) := fun j ↦ measurable_nonObsIndicator (hC j)
      let W := covHist L m
      let W_next := covHist L (m + 1)
      have hW : Measurable W := measurable_covHist hL m
      have hW_next : Measurable W_next := measurable_covHist hL (m + 1)
      let S₀_adh := stratumSurvAdherent A Y g m
      let S₀ := stratumSurvUncens A C Y g m
      let E_m := S₀_adh ∩ A m ⁻¹' {g m}
      have hS₀_adh : MeasurableSet S₀_adh := measurableSet_stratumSurvAdherent hA hY g m
      have hS₀ : MeasurableSet S₀ := measurableSet_stratumSurvUncens hA hC hY g m
      have hEm : MeasurableSet E_m := hS₀_adh.inter (hA m (measurableSet_singleton (g m)))
      let z_zero : Fin (m + 2) → Bool := fun _ ↦ false
      let U := histUpTo Δ (m + 1) ⁻¹' {z_zero}
      let F := Y (m + 1) ⁻¹' {true} ∩ W_next ⁻¹' D_next
      have hU : MeasurableSet U := (measurable_histUpTo hΔ (m + 1)) (measurableSet_singleton z_zero)
      have hF : MeasurableSet F :=
        (hY (m + 1) (measurableSet_singleton true)).inter (hW_next hD_next)
      have hS₀_adh_succ : stratumSurvAdherent A Y g (m + 1) ∩ W_next ⁻¹' D_next = E_m ∩ F := by
        ext ω
        simp only [mem_inter_iff, mem_stratumSurvAdherent_iff, mem_preimage, mem_singleton_iff,
          E_m, S₀_adh, F]
        constructor
        · rintro ⟨⟨hYω, hAω⟩, hD⟩
          exact ⟨⟨⟨fun i hi ↦ hYω i (by omega), fun i hi ↦ hAω i (by omega)⟩, hAω m (by omega)⟩,
            hYω (m + 1) le_rfl, hD⟩
        · rintro ⟨⟨⟨hYω, hAω⟩, hAm⟩, hYsucc, hD⟩
          refine ⟨⟨fun i hi ↦ ?_, fun i hi ↦ ?_⟩, hD⟩
          · rcases eq_or_lt_of_le hi with rfl | hlt
            · exact hYsucc
            · exact hYω i (by omega)
          · rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hi) with rfl | hlt
            · exact hAm
            · exact hAω i hlt
      have hS₀_succ : stratumSurvUncens A C Y g (m + 1) ∩ W_next ⁻¹' D_next = E_m ∩ (F ∩ U) := by
        ext ω
        simp only [mem_inter_iff, mem_stratumSurvUncens_iff, mem_stratumSurvAdherent_iff,
          mem_preimage, mem_singleton_iff, funext_iff, histUpTo_apply, Fin.forall_iff,
          Nat.lt_succ_iff, z_zero, E_m, S₀_adh, F, U]
        constructor
        · rintro ⟨⟨hYω, hAω, hCω⟩, hD⟩
          exact ⟨⟨⟨fun i hi ↦ hYω i (by omega), fun i hi ↦ hAω i (by omega)⟩, hAω m (by omega)⟩,
            ⟨hYω (m + 1) le_rfl, hD⟩, fun i hi ↦ hCω i hi⟩
        · rintro ⟨⟨⟨hYω, hAω⟩, hAm⟩, ⟨hYsucc, hD⟩, hCω⟩
          refine ⟨⟨fun i hi ↦ ?_, fun i hi ↦ ?_, fun i hi ↦ hCω i hi⟩, hD⟩
          · rcases eq_or_lt_of_le hi with rfl | hlt
            · exact hYsucc
            · exact hYω i (by omega)
          · rcases eq_or_lt_of_le hi with rfl | hlt
            · exact hAm
            · exact hAω i hlt
      rw [Measure.map_apply hW_next hD_next, Measure.restrict_apply (hW_next hD_next),
        inter_comm, hS₀_succ] at hzero
      rw [Measure.map_apply hW_next hD_next, Measure.restrict_apply (hW_next hD_next),
        inter_comm, hS₀_adh_succ]
      by_cases hPEm : P E_m = 0
      · exact measure_mono_null inter_subset_left hPEm
      · let μ := P[|E_m]
        have hμ_FU : μ (F ∩ U) = 0 := by
          rw [cond_apply hEm, hzero, mul_zero]
        have hCI_Em := condIndepOn_factual_adherent g hC_mono hL hA hC hY hFact hmK
        have hCI_prod := condIndepOn_prod_left_cond hCI_Em ((hY (m + 1)).prodMk (hL (m + 1)))
          (measurable_histUpTo hΔ (m + 1)) hW
        rw [condIndepOn_iff_condIndepFun hW] at hCI_prod
        let F_set : Set ((Bool × ℒ (m + 1)) × CovHist ℒ m) :=
          {p | p.1.1 = true ∧ (p.2, p.1.2) ∈ D_next}
        have hF_set : MeasurableSet F_set := by
          have heq : F_set =
              ((fun p : (Bool × ℒ (m + 1)) × CovHist ℒ m ↦ p.1.1) ⁻¹' {true}) ∩
              ((fun p : (Bool × ℒ (m + 1)) × CovHist ℒ m ↦ (p.2, p.1.2)) ⁻¹' D_next) := by
            ext ⟨⟨y, l⟩, w⟩; rfl
          rw [heq]
          exact ((measurable_fst.comp measurable_fst) (measurableSet_singleton true)).inter
            ((measurable_snd.prodMk (measurable_snd.comp measurable_fst)) hD_next)
        have hF_pre : F = (fun ω ↦ ((Y (m + 1) ω, L (m + 1) ω), W ω)) ⁻¹' F_set := by
          ext ω
          have hmem : (W_next ω ∈ D_next) = ((W ω, L (m + 1) ω) ∈ D_next) :=
            congrArg (· ∈ D_next) (covHist_succ L m ω)
          simp only [F, F_set, mem_inter_iff, mem_preimage, mem_singleton_iff, mem_ofPred_eq]
          rw [hmem]
        have hCE_mul := (condIndepFun_iff_condExp_inter_preimage_eq_mul
          (((hY (m + 1)).prodMk (hL (m + 1))).prodMk hW)
          (measurable_histUpTo hΔ (m + 1))).mp hCI_prod F_set {z_zero} hF_set
            (measurableSet_singleton z_zero)
        rw [← hF_pre] at hCE_mul
        have hCE_FU : μ⟦F ∩ U | MeasurableSpace.comap W inferInstance⟧ =ᵐ[μ] 0 := by
          have h0 : (F ∩ U).indicator (fun _ ↦ (1 : ℝ)) =ᵐ[μ] 0 := by
            rw [Filter.EventuallyEq, ae_iff]
            refine measure_mono_null (fun ω hω ↦ ?_) hμ_FU
            by_contra hnot
            simp [hnot] at hω
          exact (condExp_congr_ae h0).trans (Filter.EventuallyEq.of_eq condExp_zero)
        have hmul0 : μ⟦F | MeasurableSpace.comap W inferInstance⟧ *
            μ⟦U | MeasurableSpace.comap W inferInstance⟧ =ᵐ[μ] 0 :=
          hCE_mul.symm.trans hCE_FU
        let D₀ : Set (CovHist ℒ m) :=
          {lbar | (condDistrib (histUpTo Δ (m + 1)) W μ lbar).real {z_zero} = 0}
        have hD₀ : MeasurableSet D₀ := by
          have hmcd : Measurable (fun lbar ↦
              (condDistrib (histUpTo Δ (m + 1)) W μ lbar).real {z_zero}) := by
            simp_rw [measureReal_def]
            exact (Kernel.measurable_coe _ (measurableSet_singleton z_zero)).ennreal_toReal
          exact measurableSet_eq_fun hmcd measurable_const
        have hμ_D₀U : μ (W ⁻¹' D₀ ∩ U) = 0 := by
          have hint_eq : ∫⁻ lbar in D₀,
              condDistrib (histUpTo Δ (m + 1)) W μ lbar {z_zero} ∂(μ.map W) =
              μ (W ⁻¹' D₀ ∩ U) := by
            rw [Measure.restrict_map hW hD₀,
              lintegral_map (Kernel.measurable_coe _ (measurableSet_singleton z_zero)) hW,
              setLIntegral_preimage_condDistrib hW
                (measurable_histUpTo hΔ (m + 1)).aemeasurable (measurableSet_singleton z_zero) hD₀]
          have h0_on : ∀ lbar ∈ D₀, condDistrib (histUpTo Δ (m + 1)) W μ lbar {z_zero} = 0 := by
            intro lbar hlbar
            have hle1 : condDistrib (histUpTo Δ (m + 1)) W μ lbar {z_zero} ≠ ⊤ :=
              measure_ne_top _ _
            have hreal : (condDistrib (histUpTo Δ (m + 1)) W μ lbar {z_zero}).toReal = 0 := hlbar
            exact (ENNReal.toReal_eq_zero_iff _).mp hreal |>.resolve_right hle1
          rw [← hint_eq]
          exact setLIntegral_eq_zero hD₀ h0_on
        have hμ_D₀ : μ (W ⁻¹' D₀) = 0 := by
          by_contra hne
          have hPD₀_Em : 0 < P (E_m ∩ W ⁻¹' D₀) := by
            rw [cond_apply hEm] at hne
            rcases mul_ne_zero_iff.mp hne with ⟨_, hinter⟩
            exact pos_iff_ne_zero.mpr hinter
          have hPD₀_S₀_adh : 0 < P (S₀_adh ∩ W ⁻¹' D₀) :=
            lt_of_lt_of_le hPD₀_Em (measure_mono (inter_subset_inter_left _ inter_subset_left))
          have hPD₀_S₀ : 0 < P (S₀ ∩ W ⁻¹' D₀) := by
            by_contra hno
            have h0 : P (S₀ ∩ W ⁻¹' D₀) = 0 := nonpos_iff_eq_zero.mp (not_lt.mp hno)
            have hmap0 : (P.restrict S₀).map W D₀ = 0 := by
              rwa [Measure.map_apply hW hD₀, Measure.restrict_apply (hW hD₀), inter_comm]
            have hS₀_adh_map0 : (P.restrict S₀_adh).map W D₀ = 0 := ih_m hmap0
            rw [Measure.map_apply hW hD₀, Measure.restrict_apply (hW hD₀),
              inter_comm] at hS₀_adh_map0
            exact hPD₀_S₀_adh.ne' hS₀_adh_map0
          have hpos_step := hPosCov (m + 1) (by omega) hmK D₀ hD₀ hPD₀_S₀
          have hinter_pos : 0 < P ((S₀ ∩ W ⁻¹' D₀) ∩
              {ω | A m ω = g m ∧ Δ (m + 1) ω = false}) :=
            inter_pos_of_cond_ne_zero (hS₀.inter (hW hD₀)) hpos_step.ne'
          have hsub : (S₀ ∩ W ⁻¹' D₀) ∩ {ω | A m ω = g m ∧ Δ (m + 1) ω = false} ⊆
              E_m ∩ (W ⁻¹' D₀ ∩ U) := by
            rintro ω ⟨⟨hSω, hWω⟩, hAm, hΔsucc⟩
            rw [mem_stratumSurvUncens_iff] at hSω
            have hAdh : ω ∈ S₀_adh :=
              mem_stratumSurvAdherent_iff.mpr ⟨fun i hi ↦ hSω.1 i hi, fun i hi ↦ hSω.2.1 i hi⟩
            refine ⟨⟨hAdh, hAm⟩, hWω, ?_⟩
            ext i
            rw [histUpTo_apply]
            rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp i.2) with heq | hlt
            · have hi_eq : i.1 = m + 1 := heq
              simpa [z_zero, hi_eq] using hΔsucc
            · exact hSω.2.2 i.1 (Nat.lt_succ_iff.mp hlt)
          have hEm_pos : 0 < P (E_m ∩ (W ⁻¹' D₀ ∩ U)) :=
            lt_of_lt_of_le hinter_pos (measure_mono hsub)
          have hμ_pos : 0 < μ (W ⁻¹' D₀ ∩ U) := by
            rw [cond_apply hEm]
            exact ENNReal.mul_pos (ENNReal.inv_ne_zero.mpr (measure_ne_top P E_m)) hEm_pos.ne'
          exact hμ_pos.ne' hμ_D₀U
        have hcd_U := condDistrib_ae_eq_condExp hW (measurable_histUpTo hΔ (m + 1))
          (measurableSet_singleton z_zero) (μ := μ)
        have hU_nz : ∀ᵐ ω ∂μ, (μ⟦U | MeasurableSpace.comap W inferInstance⟧) ω ≠ 0 := by
          have hnot_D₀ : ∀ᵐ ω ∂μ, W ω ∉ D₀ := by
            rw [ae_iff]
            simpa [D₀] using hμ_D₀
          filter_upwards [hnot_D₀, hcd_U] with ω hnot hcd
          rw [← hcd]
          exact hnot
        have hF_ce_zero : μ⟦F | MeasurableSpace.comap W inferInstance⟧ =ᵐ[μ] 0 := by
          filter_upwards [hmul0, hU_nz] with ω hmul hnz
          exact (mul_eq_zero.mp hmul).resolve_right hnz
        have hμ_F_real : μ.real F = 0 := by
          have hint1 : (∫ ω, F.indicator (fun _ ↦ (1 : ℝ)) ω ∂μ) = μ.real F := by
            rw [integral_indicator hF, setIntegral_const, smul_eq_mul, mul_one]
          rw [← hint1, ← integral_condExp hW.comap_le, integral_congr_ae hF_ce_zero]
          simp
        have hμ_F0 : μ F = 0 := (measureReal_eq_zero_iff (μ := μ)).mp hμ_F_real
        rw [cond_apply hEm] at hμ_F0
        exact (mul_eq_zero.mp hμ_F0).resolve_left (ENNReal.inv_ne_zero.mpr (measure_ne_top P E_m))

private lemma condDistrib_nat_ae_eq_gFormulaStage [Countable J]
    [∀ i, StandardBorelSpace (ℒ i)] [∀ i, Nonempty (ℒ i)]
    [∀ i, MeasurableSingletonClass (𝒜 i)]
    {P : Measure Ω} [IsFiniteMeasure P]
    {L : (i : ℕ) → Ω → ℒ i} {A : (i : ℕ) → Ω → 𝒜 i}
    {C : ℕ → J → Ω → Bool} {Y : ℕ → Ω → Bool}
    {L_nat : ((i : ℕ) → 𝒜 i) → (i : ℕ) → Ω → ℒ i}
    {C_nat : ((i : ℕ) → 𝒜 i) → ℕ → J → Ω → Bool}
    {Y_nat : ((i : ℕ) → 𝒜 i) → ℕ → Ω → Bool}
    (g : (i : ℕ) → 𝒜 i) {K : ℕ}
    (hY_surv : IsSurvivalProcess Y) (hY_nat_surv : IsSurvivalProcess (Y_nat g))
    (hC_mono : IsMonotoneCensoring C)
    (hL : ∀ i, Measurable (L i)) (hA : ∀ i, Measurable (A i))
    (hC : ∀ i j, Measurable (C i j)) (hY : ∀ i, Measurable (Y i))
    (hY_nat : ∀ i, Measurable (Y_nat g i))
    (hM2' : IsInClassM2Prime P L A C Y L_nat C_nat Y_nat g K) :
    ∀ (r m : ℕ), m + r + 1 ≤ K →
      ∀ᵐ lbar ∂(P[|stratumSurvAdherent A Y g m]).map (covHist L m),
        (condDistrib (Y_nat g (m + r + 1)) (covHist L m)
          (P[|stratumSurvAdherent A Y g m]) lbar).real {true} =
          gFormulaStage P L A C Y g m r lbar := by
  rw [isInClassM2Prime_iff, condTreatmentExchangeableUncensFree_iff, isConsistentNat_iff] at hM2'
  rcases hM2' with ⟨hPos, hFact, hTE, hCons⟩
  have hPosCov := hasSequentialPositivity_iff_covHist.mp hPos
  have hAC_all := restrict_map_covHist_absolutelyContinuous g hY_surv hC_mono hL hA hC hY hPos hFact
  have hAC_cond : ∀ m ≤ K,
      (P[|stratumSurvAdherent A Y g m]).map (covHist L m) ≪
        (P[|stratumSurvUncens A C Y g m]).map (covHist L m) :=
    fun m hm ↦ cond_map_ac_of_restrict_map_ac (measurable_covHist hL m) (hAC_all m hm)
  let Δ := nonObsIndicator C
  have hΔ : ∀ j, Measurable (Δ j) := fun j ↦ measurable_nonObsIndicator (hC j)
  intro r
  induction r with
  | zero =>
      intro m hmK
      let S₀_adh := stratumSurvAdherent A Y g m
      let S₀ := stratumSurvUncens A C Y g m
      let E_m := S₀_adh ∩ A m ⁻¹' {g m}
      let S₂ := stratumPreOutcome A C Y g (m + 1)
      let W := covHist L m
      have hW : Measurable W := measurable_covHist hL m
      have hS₀_adh : MeasurableSet S₀_adh := measurableSet_stratumSurvAdherent hA hY g m
      have hS₀ : MeasurableSet S₀ := measurableSet_stratumSurvUncens hA hC hY g m
      have hEm : MeasurableSet E_m := hS₀_adh.inter (hA m (measurableSet_singleton (g m)))
      let z_zero : Fin (m + 2) → Bool := fun _ ↦ false
      have hS₂_eq : S₂ = E_m ∩ histUpTo Δ (m + 1) ⁻¹' {z_zero} := by
        ext ω
        simp only [S₂, mem_stratumPreOutcome_iff, mem_stratumActUncens_iff,
          mem_stratumSurvUncens_iff, mem_inter_iff, E_m, S₀_adh, mem_stratumSurvAdherent_iff,
          mem_preimage, mem_singleton_iff, funext_iff, histUpTo_apply, Fin.forall_iff,
          Nat.lt_succ_iff, z_zero]
        constructor
        · rintro ⟨⟨⟨hYω, hAω, hCω⟩, hAm⟩, hΔsucc⟩
          exact ⟨⟨⟨hYω, hAω⟩, hAm⟩, fun i hi ↦ by
            rcases eq_or_lt_of_le hi with rfl | hlt
            · exact hΔsucc
            · exact hCω i (Nat.lt_succ_iff.mp hlt)⟩
        · rintro ⟨⟨⟨hYω, hAω⟩, hAm⟩, hCω⟩
          exact ⟨⟨⟨hYω, hAω, fun i hi ↦ hCω i (by omega)⟩, hAm⟩, hCω (m + 1) le_rfl⟩
      have hCI_A : CondIndepOn P (Y_nat g (m + 1)) (A m) W S₀_adh := by
        have hact := hTE (m + 1) (by omega) hmK
        have hc := hact.comp (measurable_pi_apply (⟨⟨m + 1, by omega⟩, le_rfl⟩ :
          {i : Fin (K + 1) // m + 1 ≤ i.1})) measurable_id
        have heq : (fun f : (i : {i : Fin (K + 1) // m + 1 ≤ i.1}) → Bool ↦
            f ⟨⟨m + 1, by omega⟩, le_rfl⟩) ∘ futureFrom (Y_nat g) (m + 1) K = Y_nat g (m + 1) := by
          ext ω; simp [futureFrom_apply]
        rw [Nat.add_sub_cancel] at hc
        rw [heq, Function.id_comp] at hc
        exact (condIndepOn_covHist_iff_histUpTo L m).mpr hc
      have hpos_A : ∀ D : Set (CovHist ℒ m), MeasurableSet D → 0 < P (S₀_adh ∩ W ⁻¹' D) →
          0 < (P[|S₀_adh ∩ W ⁻¹' D]) (A m ⁻¹' {g m}) := by
        intro D hD hPD
        have hPD_S₀ : 0 < P (S₀ ∩ W ⁻¹' D) := by
          by_contra hno
          have hmap0 : (P.restrict S₀).map W D = 0 := by
            rw [Measure.map_apply hW hD, Measure.restrict_apply (hW hD), inter_comm]
            exact nonpos_iff_eq_zero.mp (not_lt.mp hno)
          have hS₀_adh_map0 : (P.restrict S₀_adh).map W D = 0 := hAC_all m (by omega) hmap0
          rw [Measure.map_apply hW hD, Measure.restrict_apply (hW hD),
            inter_comm] at hS₀_adh_map0
          exact hPD.ne' hS₀_adh_map0
        have hp := hPosCov (m + 1) (by omega) hmK D hD hPD_S₀
        have hinter := inter_pos_of_cond_ne_zero (hS₀.inter (hW hD)) hp.ne'
        have hsub : (S₀ ∩ W ⁻¹' D) ∩ {ω | A m ω = g m ∧ Δ (m + 1) ω = false} ⊆
            (S₀_adh ∩ W ⁻¹' D) ∩ A m ⁻¹' {g m} := by
          rintro ω ⟨⟨hSω, hWω⟩, hAm, _⟩
          have hSω' := mem_stratumSurvUncens_iff.mp hSω
          exact ⟨⟨mem_stratumSurvAdherent_iff.mpr ⟨hSω'.1, hSω'.2.1⟩, hWω⟩, hAm⟩
        exact cond_pos_of_inter_ne_zero (hS₀_adh.inter (hW hD))
          (lt_of_lt_of_le hinter (measure_mono hsub)).ne'
      have hac₀E : (P[|S₀_adh]).map W ≪ (P[|E_m]).map W :=
        map_absolutelyContinuous_of_forall_cond_pos hW hS₀_adh hpos_A
      have hae_A := condDistrib_bool_ae_eq_of_condIndepOn hCI_A (hY_nat (m + 1)) (hA m) hW
        hS₀_adh (measurableSet_singleton (g m)) hpos_A
      have hCI_Δ : CondIndepOn P (Y (m + 1)) (histUpTo Δ (m + 1)) W E_m :=
        (condIndepOn_factual_adherent g hC_mono hL hA hC hY hFact hmK).comp
          measurable_fst measurable_id
      have hpos_Δ : ∀ D : Set (CovHist ℒ m), MeasurableSet D → 0 < P (E_m ∩ W ⁻¹' D) →
          0 < (P[|E_m ∩ W ⁻¹' D]) (histUpTo Δ (m + 1) ⁻¹' {z_zero}) := by
        intro D hD hPD_Em
        have hPD_S₀_adh : 0 < P (S₀_adh ∩ W ⁻¹' D) :=
          lt_of_lt_of_le hPD_Em (measure_mono (inter_subset_inter_left _ inter_subset_left))
        have hPD_S₀ : 0 < P (S₀ ∩ W ⁻¹' D) := by
          by_contra hno
          have hmap0 : (P.restrict S₀).map W D = 0 := by
            rw [Measure.map_apply hW hD, Measure.restrict_apply (hW hD), inter_comm]
            exact nonpos_iff_eq_zero.mp (not_lt.mp hno)
          have hS₀_adh_map0 : (P.restrict S₀_adh).map W D = 0 := hAC_all m (by omega) hmap0
          rw [Measure.map_apply hW hD, Measure.restrict_apply (hW hD),
            inter_comm] at hS₀_adh_map0
          exact hPD_S₀_adh.ne' hS₀_adh_map0
        have hp := hPosCov (m + 1) (by omega) hmK D hD hPD_S₀
        have hinter := inter_pos_of_cond_ne_zero (hS₀.inter (hW hD)) hp.ne'
        have hsub : (S₀ ∩ W ⁻¹' D) ∩ {ω | A m ω = g m ∧ Δ (m + 1) ω = false} ⊆
            (E_m ∩ W ⁻¹' D) ∩ histUpTo Δ (m + 1) ⁻¹' {z_zero} := by
          rintro ω ⟨⟨hSω, hWω⟩, hAm, hΔsucc⟩
          rw [mem_stratumSurvUncens_iff] at hSω
          have hAdh : ω ∈ S₀_adh := mem_stratumSurvAdherent_iff.mpr ⟨hSω.1, hSω.2.1⟩
          refine ⟨⟨⟨hAdh, hAm⟩, hWω⟩, ?_⟩
          ext i
          rw [histUpTo_apply]
          rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp i.2) with heq | hlt
          · have hi_eq : i.1 = m + 1 := heq
            simpa [z_zero, hi_eq] using hΔsucc
          · exact hSω.2.2 i.1 (Nat.lt_succ_iff.mp hlt)
        exact cond_pos_of_inter_ne_zero (hEm.inter (hW hD))
          (lt_of_lt_of_le hinter (measure_mono hsub)).ne'
      have hae_Δ_raw := condDistrib_bool_ae_eq_of_condIndepOn hCI_Δ (hY (m + 1))
        (measurable_histUpTo hΔ (m + 1)) hW hEm (measurableSet_singleton z_zero) hpos_Δ
      rw [← hS₂_eq] at hae_Δ_raw
      have hae_Δ := hae_Δ_raw.filter_mono hac₀E.ae_le
      have hY_nat_eq : Y_nat g (m + 1) =ᵐ[P[|E_m]] Y (m + 1) := by
        refine ae_cond_of_forall_mem hEm fun ω hω ↦ ?_
        have hS₀ω := mem_stratumSurvAdherent_iff.mp hω.1
        have hAdh : ∀ i < m + 1, A i ω = g i := fun i hi ↦ by
          rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hi) with rfl | hlt
          · exact hω.2
          · exact hS₀ω.2 i hlt
        have hc := congr_fun (hCons (m + 1) (by omega) hmK ω hAdh).2.2 (Fin.last (m + 1))
        simpa [histUpTo_apply] using hc
      have hcd_nat :
          condDistrib (Y_nat g (m + 1)) W (P[|E_m]) = condDistrib (Y (m + 1)) W (P[|E_m]) :=
        condDistrib_congr_left hY_nat_eq
      filter_upwards [hae_A, hae_Δ] with lbar h1 h2
      rw [Nat.add_zero, gFormulaStage_zero, ← h1, hcd_nat, ← h2, condSurvProb_def]
      rfl
  | succ r ih =>
      intro m hmK
      let S₀_adh := stratumSurvAdherent A Y g m
      let S₀ := stratumSurvUncens A C Y g m
      let E_m := S₀_adh ∩ A m ⁻¹' {g m}
      let S₂ := stratumPreOutcome A C Y g (m + 1)
      let W := covHist L m
      let B_end := Y_nat g (m + r + 2)
      have hW : Measurable W := measurable_covHist hL m
      have hS₀_adh : MeasurableSet S₀_adh := measurableSet_stratumSurvAdherent hA hY g m
      have hS₀ : MeasurableSet S₀ := measurableSet_stratumSurvUncens hA hC hY g m
      have hEm : MeasurableSet E_m := hS₀_adh.inter (hA m (measurableSet_singleton (g m)))
      let z_zero : Fin (m + 2) → Bool := fun _ ↦ false
      have hS₂_eq : S₂ = E_m ∩ histUpTo Δ (m + 1) ⁻¹' {z_zero} := by
        ext ω
        simp only [S₂, mem_stratumPreOutcome_iff, mem_stratumActUncens_iff,
          mem_stratumSurvUncens_iff, mem_inter_iff, E_m, S₀_adh, mem_stratumSurvAdherent_iff,
          mem_preimage, mem_singleton_iff, funext_iff, histUpTo_apply, Fin.forall_iff,
          Nat.lt_succ_iff, z_zero]
        constructor
        · rintro ⟨⟨⟨hYω, hAω, hCω⟩, hAm⟩, hΔsucc⟩
          exact ⟨⟨⟨hYω, hAω⟩, hAm⟩, fun i hi ↦ by
            rcases eq_or_lt_of_le hi with rfl | hlt
            · exact hΔsucc
            · exact hCω i (Nat.lt_succ_iff.mp hlt)⟩
        · rintro ⟨⟨⟨hYω, hAω⟩, hAm⟩, hCω⟩
          exact ⟨⟨⟨hYω, hAω, fun i hi ↦ hCω i (by omega)⟩, hAm⟩, hCω (m + 1) le_rfl⟩
      have hCI_A : CondIndepOn P B_end (A m) W S₀_adh := by
        have hact := hTE (m + 1) (by omega) (by omega)
        let idx : {i : Fin (K + 1) // m + 1 ≤ i.1} :=
          ⟨⟨m + r + 2, by omega⟩, by dsimp; omega⟩
        have hc := hact.comp (measurable_pi_apply idx) measurable_id
        have heq : (fun f : (i : {i : Fin (K + 1) // m + 1 ≤ i.1}) → Bool ↦ f idx) ∘
            futureFrom (Y_nat g) (m + 1) K = B_end := by
          ext ω; simp [futureFrom_apply, idx, B_end]
        rw [Nat.add_sub_cancel] at hc
        rw [heq, Function.id_comp] at hc
        exact (condIndepOn_covHist_iff_histUpTo L m).mpr hc
      have hpos_A : ∀ D : Set (CovHist ℒ m), MeasurableSet D → 0 < P (S₀_adh ∩ W ⁻¹' D) →
          0 < (P[|S₀_adh ∩ W ⁻¹' D]) (A m ⁻¹' {g m}) := by
        intro D hD hPD
        have hPD_S₀ : 0 < P (S₀ ∩ W ⁻¹' D) := by
          by_contra hno
          have hmap0 : (P.restrict S₀).map W D = 0 := by
            rw [Measure.map_apply hW hD, Measure.restrict_apply (hW hD), inter_comm]
            exact nonpos_iff_eq_zero.mp (not_lt.mp hno)
          have hS₀_adh_map0 : (P.restrict S₀_adh).map W D = 0 := hAC_all m (by omega) hmap0
          rw [Measure.map_apply hW hD, Measure.restrict_apply (hW hD),
            inter_comm] at hS₀_adh_map0
          exact hPD.ne' hS₀_adh_map0
        have hp := hPosCov (m + 1) (by omega) (by omega) D hD hPD_S₀
        have hinter := inter_pos_of_cond_ne_zero (hS₀.inter (hW hD)) hp.ne'
        have hsub : (S₀ ∩ W ⁻¹' D) ∩ {ω | A m ω = g m ∧ Δ (m + 1) ω = false} ⊆
            (S₀_adh ∩ W ⁻¹' D) ∩ A m ⁻¹' {g m} := by
          rintro ω ⟨⟨hSω, hWω⟩, hAm, _⟩
          have hSω' := mem_stratumSurvUncens_iff.mp hSω
          exact ⟨⟨mem_stratumSurvAdherent_iff.mpr ⟨hSω'.1, hSω'.2.1⟩, hWω⟩, hAm⟩
        exact cond_pos_of_inter_ne_zero (hS₀_adh.inter (hW hD))
          (lt_of_lt_of_le hinter (measure_mono hsub)).ne'
      have hac₀E : (P[|S₀_adh]).map W ≪ (P[|E_m]).map W :=
        map_absolutelyContinuous_of_forall_cond_pos hW hS₀_adh hpos_A
      have hae_A := condDistrib_bool_ae_eq_of_condIndepOn hCI_A (hY_nat (m + r + 2)) (hA m) hW
        hS₀_adh (measurableSet_singleton (g m)) hpos_A
      have hCI_fact := condIndepOn_factual_adherent g hC_mono hL hA hC hY hFact
        (by omega : m + 1 ≤ K)
      have hCI_ΔY : CondIndepOn P (Y (m + 1)) (histUpTo Δ (m + 1)) W E_m :=
        hCI_fact.comp measurable_fst measurable_id
      have hpos_Δ : ∀ D : Set (CovHist ℒ m), MeasurableSet D → 0 < P (E_m ∩ W ⁻¹' D) →
          0 < (P[|E_m ∩ W ⁻¹' D]) (histUpTo Δ (m + 1) ⁻¹' {z_zero}) := by
        intro D hD hPD_Em
        have hPD_S₀_adh : 0 < P (S₀_adh ∩ W ⁻¹' D) :=
          lt_of_lt_of_le hPD_Em (measure_mono (inter_subset_inter_left _ inter_subset_left))
        have hPD_S₀ : 0 < P (S₀ ∩ W ⁻¹' D) := by
          by_contra hno
          have hmap0 : (P.restrict S₀).map W D = 0 := by
            rw [Measure.map_apply hW hD, Measure.restrict_apply (hW hD), inter_comm]
            exact nonpos_iff_eq_zero.mp (not_lt.mp hno)
          have hS₀_adh_map0 : (P.restrict S₀_adh).map W D = 0 := hAC_all m (by omega) hmap0
          rw [Measure.map_apply hW hD, Measure.restrict_apply (hW hD),
            inter_comm] at hS₀_adh_map0
          exact hPD_S₀_adh.ne' hS₀_adh_map0
        have hp := hPosCov (m + 1) (by omega) (by omega) D hD hPD_S₀
        have hinter := inter_pos_of_cond_ne_zero (hS₀.inter (hW hD)) hp.ne'
        have hsub : (S₀ ∩ W ⁻¹' D) ∩ {ω | A m ω = g m ∧ Δ (m + 1) ω = false} ⊆
            (E_m ∩ W ⁻¹' D) ∩ histUpTo Δ (m + 1) ⁻¹' {z_zero} := by
          rintro ω ⟨⟨hSω, hWω⟩, hAm, hΔsucc⟩
          rw [mem_stratumSurvUncens_iff] at hSω
          have hAdh : ω ∈ S₀_adh := mem_stratumSurvAdherent_iff.mpr ⟨hSω.1, hSω.2.1⟩
          refine ⟨⟨⟨hAdh, hAm⟩, hWω⟩, ?_⟩
          ext i
          rw [histUpTo_apply]
          rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp i.2) with heq | hlt
          · have hi_eq : i.1 = m + 1 := heq
            simpa [z_zero, hi_eq] using hΔsucc
          · exact hSω.2.2 i.1 (Nat.lt_succ_iff.mp hlt)
        exact cond_pos_of_inter_ne_zero (hEm.inter (hW hD))
          (lt_of_lt_of_le hinter (measure_mono hsub)).ne'
      have hae_surv_raw := condDistrib_bool_ae_eq_of_condIndepOn hCI_ΔY (hY (m + 1))
        (measurable_histUpTo hΔ (m + 1)) hW hEm (measurableSet_singleton z_zero) hpos_Δ
      rw [← hS₂_eq] at hae_surv_raw
      have hae_surv := hae_surv_raw.filter_mono hac₀E.ae_le
      have hB_and : B_end =ᵐ[P[|E_m]] fun ω ↦ Y (m + 1) ω && B_end ω := by
        refine ae_cond_of_forall_mem hEm fun ω hω ↦ ?_
        have hS₀ω := mem_stratumSurvAdherent_iff.mp hω.1
        have hAdh : ∀ i < m + 1, A i ω = g i := fun i hi ↦ by
          rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hi) with rfl | hlt
          · exact hω.2
          · exact hS₀ω.2 i hlt
        have hcons := congr_fun (hCons (m + 1) (by omega) (by omega) ω hAdh).2.2
          (Fin.last (m + 1))
        have hcons' : Y_nat g (m + 1) ω = Y (m + 1) ω := by simpa [histUpTo_apply] using hcons
        dsimp only
        rw [← hcons']
        cases hb : B_end ω
        · simp
        · have hm1 : Y_nat g (m + 1) ω = true :=
            (isSurvivalProcess_iff.mp hY_nat_surv).2 (by omega : m + 1 ≤ m + r + 2) ω hb
          simp [hm1]
      have hcd_and : condDistrib B_end W (P[|E_m]) =
          condDistrib (fun ω ↦ Y (m + 1) ω && B_end ω) W (P[|E_m]) :=
        condDistrib_congr_left hB_and
      have hEm_Y_eq : E_m ∩ Y (m + 1) ⁻¹' {true} = stratumSurvAdherent A Y g (m + 1) := by
        ext ω
        simp only [mem_inter_iff, mem_preimage, mem_singleton_iff, E_m, S₀_adh,
          mem_stratumSurvAdherent_iff]
        constructor
        · rintro ⟨⟨⟨hYω, hAω⟩, hAm⟩, hYsucc⟩
          exact ⟨fun i hi ↦ by
            rcases eq_or_lt_of_le hi with rfl | hlt
            · exact hYsucc
            · exact hYω i (by omega),
            fun i hi ↦ by
            rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hi) with rfl | hlt
            · exact hAm
            · exact hAω i hlt⟩
        · rintro ⟨hYω, hAω⟩
          exact ⟨⟨⟨fun i hi ↦ hYω i (by omega), fun i hi ↦ hAω i (by omega)⟩,
            hAω m (by omega)⟩, hYω (m + 1) le_rfl⟩
      have hcond_next_adh : (P[|E_m])[|Y (m + 1) ⁻¹' {true}] =
          P[|stratumSurvAdherent A Y g (m + 1)] := by
        rw [cond_cond_eq_cond_inter hEm (hY (m + 1) (measurableSet_singleton true)) P, hEm_Y_eq]
      have hcond_next_unc : (P[|stratumSurvAdherent A Y g (m + 1)])[|histUpTo Δ (m + 1) ⁻¹'
          {z_zero}] = P[|stratumSurvUncens A C Y g (m + 1)] := by
        have hS₁_meas : MeasurableSet (stratumSurvAdherent A Y g (m + 1)) :=
          measurableSet_stratumSurvAdherent hA hY g (m + 1)
        have hS₁_eq : stratumSurvAdherent A Y g (m + 1) ∩ histUpTo Δ (m + 1) ⁻¹' {z_zero} =
            stratumSurvUncens A C Y g (m + 1) := by
          ext ω
          simp only [mem_inter_iff, mem_stratumSurvAdherent_iff, mem_stratumSurvUncens_iff,
            mem_preimage, mem_singleton_iff, funext_iff, histUpTo_apply, Fin.forall_iff,
            Nat.lt_succ_iff, z_zero]
          tauto
        rw [cond_cond_eq_cond_inter hS₁_meas
          ((measurable_histUpTo hΔ (m + 1)) (measurableSet_singleton z_zero)) P, hS₁_eq]
      have ih_step := ih (m + 1) (by omega)
      have hm_idx : m + 1 + r + 1 = m + r + 2 := by omega
      rw [hm_idx] at ih_step
      have hcov_succ : covHist L (m + 1) = fun ω ↦ (W ω, L (m + 1) ω) :=
        funext (covHist_succ L m)
      have hV_ae : ∀ᵐ p ∂((P[|E_m])[|Y (m + 1) ⁻¹' {true}]).map (fun ω ↦ (W ω, L (m + 1) ω)),
          (condDistrib B_end (fun ω ↦ (W ω, L (m + 1) ω))
            ((P[|E_m])[|Y (m + 1) ⁻¹' {true}]) p).real {true} =
            gFormulaStage P L A C Y g (m + 1) r p := by
        simp_rw [hcond_next_adh, ← hcov_succ]
        exact ih_step
      have hchain := hac₀E (condDistrib_and_real_ae_eq (hY (m + 1)) (hY_nat (m + r + 2)) hW
        (hL (m + 1)) (measurable_gFormulaStage P L A C Y g (m + 1) r)
        (gFormulaStage_nonneg P L A C Y g (m + 1) r)
        (gFormulaStage_le_one P L A C Y g (m + 1) r) hV_ae)
      have hCI_L : CondIndepOn P (histUpTo Δ (m + 1)) (L (m + 1)) W
          (stratumSurvAdherent A Y g (m + 1)) := by
        rw [← hEm_Y_eq]
        exact condIndepOn_inter_of_condIndepOn_prod hCI_fact.symm
          (measurable_histUpTo hΔ (m + 1)) (hY (m + 1)) (hL (m + 1)) hW hEm
          (measurableSet_singleton true)
      rw [condIndepOn_iff_condIndepFun hW] at hCI_L
      let ν := P[|stratumSurvAdherent A Y g (m + 1)]
      let U := histUpTo Δ (m + 1) ⁻¹' {z_zero}
      have hU_meas : MeasurableSet U :=
        (measurable_histUpTo hΔ (m + 1)) (measurableSet_singleton z_zero)
      let ρ : (Fin (m + 2) → Bool) → ℝ≥0∞ := ({z_zero} : Set _).indicator fun _ ↦ (ν U)⁻¹
      have hρ_meas : Measurable ρ :=
        measurable_const.indicator (measurableSet_singleton z_zero)
      let g_dens : CovHist ℒ m × (Fin (m + 2) → Bool) → ℝ≥0∞ := ρ ∘ Prod.snd
      have hg_dens : Measurable g_dens := hρ_meas.comp measurable_snd
      have hρ_comp : (fun ω ↦ g_dens (W ω, histUpTo Δ (m + 1) ω)) =
          U.indicator (fun _ ↦ (ν U)⁻¹) := by
        ext ω; by_cases hω : histUpTo Δ (m + 1) ω = z_zero <;> simp [g_dens, ρ, U, hω]
      have hν_wd : P[|stratumSurvUncens A C Y g (m + 1)] =
          ν.withDensity (fun ω ↦ g_dens (W ω, histUpTo Δ (m + 1) ω)) := by
        rw [← hcond_next_unc, cond_eq_withDensity_indicator hU_meas, hρ_comp]
      have hfin_wd : IsFiniteMeasure
          (ν.withDensity (fun ω ↦ g_dens (W ω, histUpTo Δ (m + 1) ω))) := by
        rw [← hν_wd]
        infer_instance
      have hscl : SharedCondLaw (L (m + 1)) W (P[|stratumSurvUncens A C Y g (m + 1)])
          (L (m + 1)) W ν := by
        have hraw := hCI_L.sharedCondLaw_withDensity_comp_prod
          (measurable_histUpTo hΔ (m + 1)) hW (hL (m + 1)) hg_dens
        rw [← hν_wd] at hraw
        exact hraw.symm
      have hac_W_succ : ν.map W ≪ (P[|stratumSurvUncens A C Y g (m + 1)]).map W := by
        have hac_full := cond_map_ac_of_restrict_map_ac (measurable_covHist hL (m + 1))
          (hAC_all (m + 1) (by omega))
        have hW_fst : W = Prod.fst ∘ covHist L (m + 1) :=
          funext fun ω ↦ (congrArg Prod.fst (covHist_succ L m ω)).symm
        rw [hW_fst, ← Measure.map_map measurable_fst (measurable_covHist hL (m + 1)),
          ← Measure.map_map measurable_fst (measurable_covHist hL (m + 1))]
        exact hac_full.map measurable_fst
      have hcd_L_ae : condDistrib (L (m + 1)) W (P[|stratumSurvUncens A C Y g (m + 1)]) =ᵐ[ν.map W]
          condDistrib (L (m + 1)) W ν :=
        (sharedCondLaw_iff_condDistrib_ae_eq_of_absolutelyContinuous
          (hL (m + 1)).aemeasurable hW.aemeasurable
          (hL (m + 1)).aemeasurable hW.aemeasurable hac_W_succ).mp hscl
      let V := gFormulaStage P L A C Y g (m + 1) r
      let I₁ : CovHist ℒ m → ℝ := fun lbar ↦
        ∫ l_next, V (lbar, l_next) ∂condDistrib (L (m + 1)) W ν lbar
      let I₂ : CovHist ℒ m → ℝ := fun lbar ↦
        ∫ l_next, V (lbar, l_next) ∂
          condDistrib (L (m + 1)) W (P[|stratumSurvUncens A C Y g (m + 1)]) lbar
      have hI₁_meas : Measurable I₁ :=
        (StronglyMeasurable.integral_condDistrib
          (measurable_gFormulaStage P L A C Y g (m + 1) r).stronglyMeasurable).measurable
      have hI₂_meas : Measurable I₂ :=
        (StronglyMeasurable.integral_condDistrib
          (measurable_gFormulaStage P L A C Y g (m + 1) r).stronglyMeasurable).measurable
      have hI_ae : I₁ =ᵐ[ν.map W] I₂ := by
        filter_upwards [hcd_L_ae] with lbar hlbar
        simp only [I₁, I₂, hlbar]
      have hmul_I := hac₀E (mul_ae_eq_of_cond_true_map_ae_eq (hY (m + 1)) hW hI₁_meas hI₂_meas
        (by simpa [hcond_next_adh] using hI_ae))
      have hcd_eq : condDistrib (L (m + 1)) W ((P[|E_m])[|Y (m + 1) ⁻¹' {true}]) =
          condDistrib (L (m + 1)) W ν := by
        have h : ∀ (μ₁ μ₂ : Measure Ω) [h₁ : IsFiniteMeasure μ₁] [h₂ : IsFiniteMeasure μ₂],
            μ₁ = μ₂ → condDistrib (L (m + 1)) W μ₁ = condDistrib (L (m + 1)) W μ₂ := by
          rintro μ₁ _ h₁ h₂ rfl
          rw [Subsingleton.elim h₁ h₂]
        exact h _ _ hcond_next_adh
      filter_upwards [hae_A, hae_surv, hchain, hmul_I] with lbar h1 h2 h3 h4
      have hidx2 : m + (r + 1) + 1 = m + r + 2 := by omega
      have hI₁_eq :
          ∫ l, gFormulaStage P L A C Y g (m + 1) r (lbar, l) ∂
            condDistrib (L (m + 1)) W ((P[|E_m])[|Y (m + 1) ⁻¹' {true}]) lbar = I₁ lbar :=
        congrArg (fun k ↦ ∫ l, V (lbar, l) ∂k lbar) hcd_eq
      calc
        (condDistrib (Y_nat g (m + (r + 1) + 1)) W (P[|S₀_adh]) lbar).real {true}
          = (condDistrib B_end W (P[|E_m]) lbar).real {true} := by rw [hidx2, ← h1]
        _ = (condDistrib (Y (m + 1)) W (P[|E_m]) lbar).real {true} * I₁ lbar := by
            rw [hcd_and, h3, hI₁_eq]
        _ = (condDistrib (Y (m + 1)) W (P[|S₂]) lbar).real {true} * I₂ lbar := by
            rw [h4, h2]
        _ = gFormulaStage P L A C Y g m (r + 1) lbar := by
            dsimp only [I₂, V]
            rw [gFormulaStage_succ, condSurvProb_def, condCovKernel_def]
            rfl

/-- Identification of $\Psi_2^g(k)$ by the $g$-formula under causal class $\mathcal{M}_2'$ for all
$k \le K$. -/
theorem psi2_eq_gFormula_of_isInClassM2Prime [Countable J]
    [∀ i, StandardBorelSpace (ℒ i)] [∀ i, Nonempty (ℒ i)]
    [∀ i, MeasurableSingletonClass (𝒜 i)]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {L : (i : ℕ) → Ω → ℒ i} {A : (i : ℕ) → Ω → 𝒜 i}
    {C : ℕ → J → Ω → Bool} {Y : ℕ → Ω → Bool}
    {L_nat : ((i : ℕ) → 𝒜 i) → (i : ℕ) → Ω → ℒ i}
    {C_nat : ((i : ℕ) → 𝒜 i) → ℕ → J → Ω → Bool}
    {Y_nat : ((i : ℕ) → 𝒜 i) → ℕ → Ω → Bool}
    {g : (i : ℕ) → 𝒜 i} {K k : ℕ}
    (hY_surv : IsSurvivalProcess Y) (hY_nat_surv : IsSurvivalProcess (Y_nat g))
    (hC_mono : IsMonotoneCensoring C)
    (hL : ∀ m, Measurable (L m)) (hA : ∀ m, Measurable (A m))
    (hC : ∀ m j, Measurable (C m j)) (hY : ∀ m, Measurable (Y m))
    (hY_nat : ∀ m, Measurable (Y_nat g m))
    (hM2' : IsInClassM2Prime P L A C Y L_nat C_nat Y_nat g K) (hk : k ≤ K) :
    psi2 P Y_nat g k = gFormula P L A C Y g k := by
  cases k with
  | zero =>
      have h0 : (fun ω ↦ boolIndReal (Y_nat g 0 ω)) = fun _ ↦ (1 : ℝ) := by
        ext ω; simp [(isSurvivalProcess_iff.mp hY_nat_surv).1 ω]
      rw [psi2_def, h0, integral_const, smul_eq_mul, mul_one, gFormula_zero]
  | succ k =>
      have hae := condDistrib_nat_ae_eq_gFormulaStage g hY_surv hY_nat_surv hC_mono hL hA hC hY
        hY_nat hM2' k 0 (by simpa using hk)
      have hadh0 : stratumSurvAdherent A Y g 0 = univ := by
        ext ω
        simp only [mem_stratumSurvAdherent_iff, mem_univ, iff_true]
        refine ⟨fun i hi ↦ ?_, fun i hi ↦ absurd hi (Nat.not_lt_zero i)⟩
        obtain rfl : i = 0 := by omega
        exact (isSurvivalProcess_iff.mp hY_surv).1 ω
      have hcov0 : covHist L 0 = L 0 := funext (covHist_zero L)
      simp_rw [hadh0, cond_univ, Nat.zero_add, hcov0] at hae
      rw [psi2_def, integral_boolIndReal_eq_measureReal (hY_nat (k + 1)),
        ← integral_condDistrib_bool_map_eq_measureReal (hY_nat (k + 1)) (hL 0),
        gFormula_succ_eq_integral_gFormulaStage]
      exact integral_congr_ae hae

/-- Under $\mathcal{M}_2'$ augmented with right-censoring event irrelevance, both $\Psi_2^g(k)$ and
$\Psi_1^g(k)$ are identified by the $g$-formula for all $k \le K$. -/
theorem psi2_eq_gFormula_of_isInClassM2PrimeWithIrrelevance [Countable J]
    [∀ i, StandardBorelSpace (ℒ i)] [∀ i, Nonempty (ℒ i)]
    [∀ i, MeasurableSingletonClass (𝒜 i)]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {L : (i : ℕ) → Ω → ℒ i} {A : (i : ℕ) → Ω → 𝒜 i}
    {C : ℕ → J → Ω → Bool} {Y : ℕ → Ω → Bool}
    {Y_elim : ((i : ℕ) → 𝒜 i) → ℕ → Ω → Bool}
    {L_nat : ((i : ℕ) → 𝒜 i) → (i : ℕ) → Ω → ℒ i}
    {C_nat : ((i : ℕ) → 𝒜 i) → ℕ → J → Ω → Bool}
    {Y_nat : ((i : ℕ) → 𝒜 i) → ℕ → Ω → Bool}
    {g : (i : ℕ) → 𝒜 i} {K k : ℕ}
    (hY_surv : IsSurvivalProcess Y)
    (hY_elim_surv : IsSurvivalProcess (Y_elim g))
    (hY_nat_surv : IsSurvivalProcess (Y_nat g))
    (hC_mono : IsMonotoneCensoring C)
    (hL : ∀ m, Measurable (L m)) (hA : ∀ m, Measurable (A m))
    (hC : ∀ m j, Measurable (C m j)) (hY : ∀ m, Measurable (Y m))
    (hY_nat : ∀ m, Measurable (Y_nat g m))
    (hM2' : IsInClassM2PrimeWithIrrelevance P L A C Y Y_elim L_nat C_nat Y_nat g K)
    (hk : k ≤ K) :
    psi2 P Y_nat g k = gFormula P L A C Y g k ∧
      psi1 P Y_elim g k = gFormula P L A C Y g k := by
  rw [isInClassM2PrimeWithIrrelevance_iff] at hM2'
  rcases hM2' with ⟨hIrr, hBase⟩
  have hpsi2 := psi2_eq_gFormula_of_isInClassM2Prime hY_surv hY_nat_surv hC_mono
    hL hA hC hY hY_nat hBase hk
  refine ⟨hpsi2, ?_⟩
  cases k with
  | zero =>
      have h0 : (fun ω ↦ boolIndReal (Y_elim g 0 ω)) = fun _ ↦ (1 : ℝ) := by
        ext ω; simp [(isSurvivalProcess_iff.mp hY_elim_surv).1 ω]
      rw [psi1_def, h0, integral_const, smul_eq_mul, mul_one, gFormula_zero]
  | succ k =>
      rw [psi1_eq_psi2_of_irrelevance (hIrr (k + 1) (by omega) hk), hpsi2]

/-- Under $\mathcal{M}_1 \cup \mathcal{M}_2'$ (with right-censoring event irrelevance on the
$\mathcal{M}_2'$ branch), $\Psi_1^g(k)$ is identified by the $g$-formula for all $k \le K$. -/
theorem psi1_eq_gFormula_of_isInClassM1_or_isInClassM2PrimeWithIrrelevance [Countable J]
    [∀ i, StandardBorelSpace (ℒ i)] [∀ i, Nonempty (ℒ i)]
    [∀ i, MeasurableSingletonClass (𝒜 i)]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {L : (i : ℕ) → Ω → ℒ i} {A : (i : ℕ) → Ω → 𝒜 i}
    {C : ℕ → J → Ω → Bool} {Y : ℕ → Ω → Bool}
    {L_elim : ((i : ℕ) → 𝒜 i) → (i : ℕ) → Ω → ℒ i}
    {Y_elim : ((i : ℕ) → 𝒜 i) → ℕ → Ω → Bool}
    {L_nat : ((i : ℕ) → 𝒜 i) → (i : ℕ) → Ω → ℒ i}
    {C_nat : ((i : ℕ) → 𝒜 i) → ℕ → J → Ω → Bool}
    {Y_nat : ((i : ℕ) → 𝒜 i) → ℕ → Ω → Bool}
    {g : (i : ℕ) → 𝒜 i} {K k : ℕ}
    (hY_surv : IsSurvivalProcess Y)
    (hY_elim_surv : IsSurvivalProcess (Y_elim g))
    (hY_nat_surv : IsSurvivalProcess (Y_nat g))
    (hC_mono : IsMonotoneCensoring C)
    (hL : ∀ m, Measurable (L m)) (hA : ∀ m, Measurable (A m))
    (hC : ∀ m j, Measurable (C m j)) (hY : ∀ m, Measurable (Y m))
    (hY_elim : ∀ m, Measurable (Y_elim g m))
    (hY_nat : ∀ m, Measurable (Y_nat g m))
    (hM : IsInClassM1 P L A C Y L_elim Y_elim g K ∨
      IsInClassM2PrimeWithIrrelevance P L A C Y Y_elim L_nat C_nat Y_nat g K)
    (hk : k ≤ K) :
    psi1 P Y_elim g k = gFormula P L A C Y g k := by
  rcases hM with hM1 | hM2'
  · exact psi1_eq_gFormula_of_isInClassM1 hY_surv hY_elim_surv hC_mono
      hL hA hC hY hY_elim hM1 hk
  · exact (psi2_eq_gFormula_of_isInClassM2PrimeWithIrrelevance hY_surv hY_elim_surv hY_nat_surv
      hC_mono hL hA hC hY hY_nat hM2' hk).2

/-- Average causal contrast $\Psi_2^{g_1}(k) - \Psi_2^{g_2}(k)$ equals the difference of
$g$-formula functionals when both regimes belong to $\mathcal{M}_2'$. -/
theorem causalContrast2_eq_gFormula_sub_of_isInClassM2Prime [Countable J]
    [∀ i, StandardBorelSpace (ℒ i)] [∀ i, Nonempty (ℒ i)]
    [∀ i, MeasurableSingletonClass (𝒜 i)]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {L : (i : ℕ) → Ω → ℒ i} {A : (i : ℕ) → Ω → 𝒜 i}
    {C : ℕ → J → Ω → Bool} {Y : ℕ → Ω → Bool}
    {L_nat : ((i : ℕ) → 𝒜 i) → (i : ℕ) → Ω → ℒ i}
    {C_nat : ((i : ℕ) → 𝒜 i) → ℕ → J → Ω → Bool}
    {Y_nat : ((i : ℕ) → 𝒜 i) → ℕ → Ω → Bool}
    {g₁ g₂ : (i : ℕ) → 𝒜 i} {K k : ℕ}
    (hY_surv : IsSurvivalProcess Y)
    (hY_nat₁_surv : IsSurvivalProcess (Y_nat g₁))
    (hY_nat₂_surv : IsSurvivalProcess (Y_nat g₂))
    (hC_mono : IsMonotoneCensoring C)
    (hL : ∀ m, Measurable (L m)) (hA : ∀ m, Measurable (A m))
    (hC : ∀ m j, Measurable (C m j)) (hY : ∀ m, Measurable (Y m))
    (hY_nat₁ : ∀ m, Measurable (Y_nat g₁ m))
    (hY_nat₂ : ∀ m, Measurable (Y_nat g₂ m))
    (hM2'₁ : IsInClassM2Prime P L A C Y L_nat C_nat Y_nat g₁ K)
    (hM2'₂ : IsInClassM2Prime P L A C Y L_nat C_nat Y_nat g₂ K) (hk : k ≤ K) :
    causalContrast2 P Y_nat g₁ g₂ k =
      gFormula P L A C Y g₁ k - gFormula P L A C Y g₂ k := by
  rw [causalContrast2_def,
    psi2_eq_gFormula_of_isInClassM2Prime hY_surv hY_nat₁_surv hC_mono hL hA hC hY hY_nat₁
      hM2'₁ hk,
    psi2_eq_gFormula_of_isInClassM2Prime hY_surv hY_nat₂_surv hC_mono hL hA hC hY hY_nat₂
      hM2'₂ hk]

end IdentificationM2Prime

end

end Papers.arxiv_2511_17379
