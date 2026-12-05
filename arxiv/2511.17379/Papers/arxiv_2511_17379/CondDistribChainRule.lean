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

public import Papers.arxiv_2511_17379.GFormula

import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.Probability.Kernel.Composition.IntegralCompProd

/-!
# Conditional-Distribution Invariance and Boolean Chain-Rule Lemmas

Establishes the measure-theoretic conditional-distribution invariance lemmas under `CondIndepOn`
and the backward Boolean conditional-probability chain rule (`condDistrib_and_real_ae_eq`) used to
identify $\Psi_1^g$ and $\Psi_2^g$ across causal model classes $\mathcal{M}_1$, $\mathcal{M}_2$,
and $\mathcal{M}_2'$ in `arXiv:2511.17379v1`.

## Main declarations

- `Papers.arxiv_2511_17379.setIntegral_condDistrib_bool_map_eq_measureReal`,
  `Papers.arxiv_2511_17379.integral_condDistrib_bool_map_eq_measureReal`
- `Papers.arxiv_2511_17379.map_absolutelyContinuous_of_forall_cond_pos`
- `Papers.arxiv_2511_17379.condDistrib_bool_ae_eq_restricted_of_condIndepOn`,
  `Papers.arxiv_2511_17379.condDistrib_bool_ae_eq_of_condIndepOn`
- `Papers.arxiv_2511_17379.condDistrib_and_real_ae_eq`

## Source correspondence

- `newmain.tex:600-619,644-661,715-734`: measure-theoretic conditional-independence and sequential
  disintegration steps underlying identification via `\label{eq:ident}`.

## Formalization Notes

None.
-/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal ProbabilityTheory

namespace Papers.arxiv_2511_17379

public section

section CondDistribChainRule

variable {Ω 𝒲 𝒵 ℒ' : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒲] [MeasurableSpace 𝒵]
  [MeasurableSpace ℒ']

private lemma measurable_condDistrib_true {μ : Measure Ω} [IsFiniteMeasure μ]
    (B : Ω → Bool) (W : Ω → 𝒲) :
    Measurable (fun w ↦ (condDistrib B W μ w).real {true}) := by
  simp_rw [measureReal_def]
  exact (Kernel.measurable_coe _ (measurableSet_singleton true)).ennreal_toReal

private lemma condDistrib_true_le_one {μ : Measure Ω} [IsFiniteMeasure μ]
    (B : Ω → Bool) (W : Ω → 𝒲) (w : 𝒲) :
    (condDistrib B W μ w).real {true} ≤ 1 :=
  ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa [measureReal_def] using prob_le_one)

private lemma integrable_unitInterval {α : Type*} [MeasurableSpace α] {ν : Measure α}
    [IsFiniteMeasure ν] {f : α → ℝ} (hf : Measurable f) (h0 : ∀ x, 0 ≤ f x)
    (h1 : ∀ x, f x ≤ 1) : Integrable f ν :=
  Integrable.of_mem_Icc 0 1 hf.aemeasurable (Eventually.of_forall fun x ↦ ⟨h0 x, h1 x⟩)

/-- Set integral of `(condDistrib B W μ w).real {true}` over `D` under `μ.map W` equals
`μ.real (W ⁻¹' D ∩ {ω | B ω = true})`. -/
theorem setIntegral_condDistrib_bool_map_eq_measureReal {μ : Measure Ω} [IsFiniteMeasure μ]
    {B : Ω → Bool} {W : Ω → 𝒲} (hB : Measurable B) (hW : Measurable W)
    {D : Set 𝒲} (hD : MeasurableSet D) :
    (∫ w in D, (condDistrib B W μ w).real {true} ∂μ.map W) =
      μ.real (W ⁻¹' D ∩ {ω | B ω = true}) := by
  have hm := measurable_condDistrib_true (μ := μ) B W
  have hm_enn : Measurable (fun x ↦ condDistrib B W μ (W x) {true}) :=
    (Kernel.measurable_coe _ (measurableSet_singleton true)).comp hW
  rw [setIntegral_map hD hm.aestronglyMeasurable hW.aemeasurable]
  simp_rw [measureReal_def]
  rw [integral_toReal hm_enn.aemeasurable.restrict
    (Eventually.of_forall fun _ ↦ measure_lt_top _ _)]
  congr 1
  exact setLIntegral_preimage_condDistrib hW hB.aemeasurable (measurableSet_singleton true) hD

/-- Total integral of `(condDistrib B W μ w).real {true}` against `μ.map W` equals
`μ.real {ω | B ω = true}`. -/
theorem integral_condDistrib_bool_map_eq_measureReal {μ : Measure Ω} [IsFiniteMeasure μ]
    {B : Ω → Bool} {W : Ω → 𝒲} (hB : Measurable B) (hW : Measurable W) :
    (∫ w, (condDistrib B W μ w).real {true} ∂μ.map W) = μ.real {ω | B ω = true} := by
  rw [← setIntegral_univ, setIntegral_condDistrib_bool_map_eq_measureReal hB hW MeasurableSet.univ,
    preimage_univ, univ_inter]

/-- Positivity of `T` across `W`-cylinders in `S` yields `(P[|S]).map W ≪ (P[|S ∩ T]).map W`. -/
theorem map_absolutelyContinuous_of_forall_cond_pos {P : Measure Ω} [IsFiniteMeasure P]
    {W : Ω → 𝒲} (hW : Measurable W) {S T : Set Ω} (hS : MeasurableSet S)
    (hpos : ∀ D : Set 𝒲, MeasurableSet D → 0 < P (S ∩ W ⁻¹' D) →
      0 < (P[|S ∩ W ⁻¹' D]) T) :
    (P[|S]).map W ≪ (P[|S ∩ T]).map W := by
  refine Measure.AbsolutelyContinuous.mk fun D hD hzero ↦ ?_
  rw [Measure.map_apply hW hD] at hzero ⊢
  by_cases hPSD : P (S ∩ W ⁻¹' D) = 0
  · rw [cond_apply hS, hPSD, mul_zero]
  · have hinter_pos : 0 < P ((S ∩ W ⁻¹' D) ∩ T) :=
      inter_pos_of_cond_ne_zero (hS.inter (hW hD)) (hpos D hD (pos_iff_ne_zero.mpr hPSD)).ne'
    rw [inter_right_comm S (W ⁻¹' D) T] at hinter_pos
    have hcond_pos : 0 < (P[|S ∩ T]) (W ⁻¹' D) := by
      rw [ProbabilityTheory.cond, smul_apply, Measure.restrict_apply (hW hD), smul_eq_mul,
        inter_comm (W ⁻¹' D)]
      exact ENNReal.mul_pos (ENNReal.inv_ne_zero.mpr (measure_ne_top P _)) hinter_pos.ne'
    exact absurd hzero hcond_pos.ne'

private lemma ae_condDistrib_congr_measure {μ₁ μ₂ ν : Measure Ω}
    [IsFiniteMeasure μ₁] [IsFiniteMeasure μ₂] [IsFiniteMeasure ν]
    (hμ : μ₁ = μ₂) {B : Ω → Bool} {W : Ω → 𝒲}
    (h : ∀ᵐ w ∂μ₂.map W,
      (condDistrib B W μ₂ w).real {true} = (condDistrib B W ν w).real {true}) :
    ∀ᵐ w ∂μ₁.map W,
      (condDistrib B W μ₁ w).real {true} = (condDistrib B W ν w).real {true} := by
  subst hμ
  convert h

/-- Under `CondIndepOn P B Z W S`, restricting the conditioning event from `S` to `S ∩ Z ⁻¹' E`
leaves `(condDistrib B W · w).real {true}` unchanged for `(P[|S ∩ Z ⁻¹' E]).map W`-almost every `w`
(without any positivity assumption). -/
theorem condDistrib_bool_ae_eq_restricted_of_condIndepOn [StandardBorelSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {B : Ω → Bool} {Z : Ω → 𝒵} {W : Ω → 𝒲}
    {S : Set Ω} {E : Set 𝒵} (hCI : CondIndepOn P B Z W S)
    (hB : Measurable B) (hZ : Measurable Z) (hW : Measurable W)
    (hS : MeasurableSet S) (hE : MeasurableSet E) :
    ∀ᵐ w ∂(P[|S ∩ Z ⁻¹' E]).map W,
      (condDistrib B W (P[|S ∩ Z ⁻¹' E]) w).real {true} =
        (condDistrib B W (P[|S]) w).real {true} := by
  let μ := P[|S]
  let T := Z ⁻¹' E
  have hT : MeasurableSet T := hZ hE
  refine ae_condDistrib_congr_measure (cond_cond_eq_cond_inter hS hT P).symm ?_
  by_cases hμT : μ T = 0
  · have hmap0 : (μ[|T]).map W = 0 := by rw [cond_eq_zero_of_meas_eq_zero hμT, Measure.map_zero]
    rw [ae_iff, hmap0]
    rfl
  · have hm₁ := measurable_condDistrib_true (μ := μ[|T]) B W
    have hm₂ := measurable_condDistrib_true (μ := μ) B W
    refine ae_eq_of_forall_setIntegral_eq_of_sigmaFinite
      (fun _ _ _ ↦ (integrable_unitInterval hm₁ (fun _ ↦ measureReal_nonneg)
        (condDistrib_true_le_one B W)).integrableOn)
      (fun _ _ _ ↦ (integrable_unitInterval hm₂ (fun _ ↦ measureReal_nonneg)
        (condDistrib_true_le_one B W)).integrableOn)
      fun D hD _ ↦ ?_
    rw [setIntegral_condDistrib_bool_map_eq_measureReal hB hW hD,
      setIntegral_map hD hm₂.aestronglyMeasurable hW.aemeasurable]
    have hmW := hW.comap_le
    have hCI' := (condIndepFun_iff_condExp_inter_preimage_eq_mul hB hZ).mp
      ((condIndepOn_iff_condIndepFun hW).mp hCI) {true} E (measurableSet_singleton true) hE
    let gB : Ω → ℝ := fun ω ↦ (condDistrib B W μ (W ω)).real {true}
    have hgB_ce : gB =ᵐ[μ] μ⟦B ⁻¹' {true} | MeasurableSpace.comap W inferInstance⟧ :=
      condDistrib_ae_eq_condExp hW hB (measurableSet_singleton true)
    have hgB_sm : StronglyMeasurable[MeasurableSpace.comap W inferInstance] gB := by
      simp_rw [gB, measureReal_def]
      exact (measurable_condDistrib
        (measurableSet_singleton true)).ennreal_toReal.stronglyMeasurable
    have hpull :
        μ[gB * T.indicator (fun _ ↦ (1 : ℝ)) | MeasurableSpace.comap W inferInstance] =ᵐ[μ]
          gB * μ⟦T | MeasurableSpace.comap W inferInstance⟧ := by
      refine condExp_stronglyMeasurable_mul_of_bound hmW hgB_sm
        ((integrable_const (1 : ℝ)).indicator hT) 1 (Eventually.of_forall fun ω ↦ ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]
      exact condDistrib_true_le_one B W (W ω)
    have hce_eq :
        μ[gB * T.indicator (fun _ ↦ (1 : ℝ)) | MeasurableSpace.comap W inferInstance] =ᵐ[μ]
          μ⟦B ⁻¹' {true} ∩ T | MeasurableSpace.comap W inferInstance⟧ := by
      filter_upwards [hpull, hgB_ce, hCI'] with ω h1 h2 h3
      rw [h1, Pi.mul_apply, h2, ← h3]
    have hint_gBT : Integrable (gB * T.indicator (fun _ ↦ (1 : ℝ))) μ :=
      integrable_unitInterval ((hm₂.comp hW).mul (measurable_const.indicator hT))
        (fun ω ↦ by by_cases hω : ω ∈ T <;> simp [hω, gB, measureReal_def])
        (fun ω ↦ by by_cases hω : ω ∈ T <;> simp [hω, gB, condDistrib_true_le_one B W (W ω)])
    have hint_BT : Integrable ((B ⁻¹' {true} ∩ T).indicator (fun _ ↦ (1 : ℝ))) μ :=
      (integrable_const (1 : ℝ)).indicator ((hB (measurableSet_singleton true)).inter hT)
    have hset_eq : (∫ ω in W ⁻¹' D, (gB * T.indicator (fun _ ↦ (1 : ℝ))) ω ∂μ) =
        ∫ ω in W ⁻¹' D, (B ⁻¹' {true} ∩ T).indicator (fun _ ↦ (1 : ℝ)) ω ∂μ := by
      rw [← setIntegral_condExp hmW hint_gBT ⟨D, hD, rfl⟩,
        setIntegral_congr_ae (hW hD) (hce_eq.mono fun ω hω _ ↦ hω),
        setIntegral_condExp hmW hint_BT ⟨D, hD, rfl⟩]
    have hlhs : (μ[|T]).real (W ⁻¹' D ∩ {ω | B ω = true}) =
        (μ T).toReal⁻¹ * μ.real (T ∩ (W ⁻¹' D ∩ B ⁻¹' {true})) := by
      rw [measureReal_def, cond_apply hT, ENNReal.toReal_mul, ENNReal.toReal_inv]; rfl
    have hrhs_ind : (∫ ω in W ⁻¹' D, (B ⁻¹' {true} ∩ T).indicator (fun _ ↦ (1 : ℝ)) ω ∂μ) =
        μ.real (T ∩ (W ⁻¹' D ∩ B ⁻¹' {true})) := by
      rw [setIntegral_indicator ((hB (measurableSet_singleton true)).inter hT),
        setIntegral_const, smul_eq_mul, mul_one]
      congr 1; ext ω; simp [and_assoc, and_left_comm, and_comm]
    have hlhs_ind : (∫ ω in W ⁻¹' D, (gB * T.indicator (fun _ ↦ (1 : ℝ))) ω ∂μ) =
        ∫ ω in T ∩ W ⁻¹' D, gB ω ∂μ := by
      have hfn : gB * T.indicator (fun _ ↦ (1 : ℝ)) = T.indicator gB := by
        ext ω; by_cases hω : ω ∈ T <;> simp [hω]
      rw [hfn, setIntegral_indicator hT, inter_comm]
    have hcond_int : (∫ ω in W ⁻¹' D, gB ω ∂μ[|T]) =
        (μ T).toReal⁻¹ * ∫ ω in T ∩ W ⁻¹' D, gB ω ∂μ := by
      rw [ProbabilityTheory.cond, Measure.restrict_smul, Measure.restrict_restrict (hW hD),
        integral_smul_measure, ENNReal.toReal_inv, smul_eq_mul, inter_comm]
    rw [hlhs, hcond_int, ← hlhs_ind, hset_eq, hrhs_ind]

/-- Under `CondIndepOn P B Z W S` and cylinder-wise positivity of `Z ⁻¹' E` across `W`,
`(condDistrib B W (P[|S ∩ Z ⁻¹' E]) w).real {true} = (condDistrib B W (P[|S]) w).real {true}` for
`(P[|S]).map W`-almost every `w`. -/
theorem condDistrib_bool_ae_eq_of_condIndepOn [StandardBorelSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {B : Ω → Bool} {Z : Ω → 𝒵} {W : Ω → 𝒲}
    {S : Set Ω} {E : Set 𝒵} (hCI : CondIndepOn P B Z W S)
    (hB : Measurable B) (hZ : Measurable Z) (hW : Measurable W)
    (hS : MeasurableSet S) (hE : MeasurableSet E)
    (hpos : ∀ D : Set 𝒲, MeasurableSet D → 0 < P (S ∩ W ⁻¹' D) →
      0 < (P[|S ∩ W ⁻¹' D]) (Z ⁻¹' E)) :
    ∀ᵐ w ∂(P[|S]).map W,
      (condDistrib B W (P[|S ∩ Z ⁻¹' E]) w).real {true} =
        (condDistrib B W (P[|S]) w).real {true} :=
  (map_absolutelyContinuous_of_forall_cond_pos hW hS hpos)
    (condDistrib_bool_ae_eq_restricted_of_condIndepOn hCI hB hZ hW hS hE)

/-- Backward Boolean conditional-probability chain rule: for any finite measure `μ` and measurable
`W : Ω → 𝒲`, `L_next : Ω → ℒ'`, `B Z : Ω → Bool`, if `V` represents the conditional probability of
`Z = true` given `(W, L_next)` under `μ[|B ⁻¹' {true}]`, then for `(μ.map W)`-a.e. `w`,
`P(B ∧ Z | W = w) = P(B | W = w) * ∫ l, V(w, l) dP(L_next = l | W = w, B = true)`. -/
theorem condDistrib_and_real_ae_eq [StandardBorelSpace ℒ'] [Nonempty ℒ']
    {μ : Measure Ω} [IsFiniteMeasure μ] {B Z : Ω → Bool} {W : Ω → 𝒲} {L_next : Ω → ℒ'}
    {V : 𝒲 × ℒ' → ℝ} (hB : Measurable B) (hZ : Measurable Z) (hW : Measurable W)
    (hL : Measurable L_next) (hV_meas : Measurable V)
    (hV_nonneg : ∀ p, 0 ≤ V p) (hV_le : ∀ p, V p ≤ 1)
    (hV_ae : ∀ᵐ p ∂(μ[|B ⁻¹' {true}]).map (fun ω ↦ (W ω, L_next ω)),
      (condDistrib Z (fun ω ↦ (W ω, L_next ω)) (μ[|B ⁻¹' {true}]) p).real {true} = V p) :
    ∀ᵐ w ∂μ.map W,
      (condDistrib (fun ω ↦ B ω && Z ω) W μ w).real {true} =
        (condDistrib B W μ w).real {true} *
          ∫ l, V (w, l) ∂condDistrib L_next W (μ[|B ⁻¹' {true}]) w := by
  let T := B ⁻¹' {true}
  let ν := μ[|T]
  have hT : MeasurableSet T := hB (measurableSet_singleton true)
  have hm_lhs := measurable_condDistrib_true (μ := μ) (fun ω ↦ B ω && Z ω) W
  have hm_B := measurable_condDistrib_true (μ := μ) B W
  let I : 𝒲 → ℝ := fun w ↦ ∫ l, V (w, l) ∂condDistrib L_next W ν w
  have hm_I : Measurable I :=
    (StronglyMeasurable.integral_condDistrib hV_meas.stronglyMeasurable).measurable
  have hI_nonneg : ∀ w, 0 ≤ I w := fun w ↦ integral_nonneg fun l ↦ hV_nonneg (w, l)
  have hI_le : ∀ w, I w ≤ 1 := fun w ↦ by
    have hintV := integrable_unitInterval (ν := condDistrib L_next W ν w)
      (hV_meas.comp (measurable_const.prodMk measurable_id))
      (fun l ↦ hV_nonneg (w, l)) (fun l ↦ hV_le (w, l))
    calc I w ≤ ∫ _, (1 : ℝ) ∂condDistrib L_next W ν w :=
          integral_mono hintV (integrable_const 1) fun l ↦ hV_le (w, l)
      _ = 1 := by simp
  have hint_BI : Integrable (fun w ↦ (condDistrib B W μ w).real {true} * I w) (μ.map W) :=
    integrable_unitInterval (hm_B.mul hm_I)
      (fun w ↦ mul_nonneg measureReal_nonneg (hI_nonneg w))
      (fun w ↦ (mul_le_of_le_one_right measureReal_nonneg (hI_le w)).trans
        (condDistrib_true_le_one B W w))
  refine ae_eq_of_forall_setIntegral_eq_of_sigmaFinite
    (fun _ _ _ ↦ (integrable_unitInterval hm_lhs (fun _ ↦ measureReal_nonneg)
      (condDistrib_true_le_one _ W)).integrableOn)
    (fun _ _ _ ↦ hint_BI.integrableOn) fun D hD _ ↦ ?_
  have hBZ : Measurable (fun ω ↦ B ω && Z ω) :=
    (measurable_of_countable fun p : Bool × Bool ↦ p.1 && p.2).comp (hB.prodMk hZ)
  rw [setIntegral_condDistrib_bool_map_eq_measureReal hBZ hW hD]
  have hset_BZ : W ⁻¹' D ∩ {ω | (B ω && Z ω) = true} = T ∩ (W ⁻¹' D ∩ {ω | Z ω = true}) := by
    ext ω; simp [T, Bool.and_eq_true, and_assoc, and_comm]
  rw [hset_BZ]
  by_cases hμT : μ T = 0
  · have hnull_lhs : μ.real (T ∩ (W ⁻¹' D ∩ {ω | Z ω = true})) = 0 := by
      rw [measureReal_def, measure_mono_null inter_subset_left hμT, ENNReal.toReal_zero]
    have hint_B_zero : (∫ w in D, (condDistrib B W μ w).real {true} ∂μ.map W) = 0 := by
      have hsub : W ⁻¹' D ∩ {ω | B ω = true} ⊆ T := inter_subset_right
      rw [setIntegral_condDistrib_bool_map_eq_measureReal hB hW hD, measureReal_def,
        measure_mono_null hsub hμT, ENNReal.toReal_zero]
    have h_le : |(∫ w in D, (condDistrib B W μ w).real {true} * I w ∂μ.map W)| ≤
        ∫ w in D, (condDistrib B W μ w).real {true} ∂μ.map W := by
      rw [abs_of_nonneg (setIntegral_nonneg hD fun w _ ↦
        mul_nonneg measureReal_nonneg (hI_nonneg w))]
      exact setIntegral_mono hint_BI.integrableOn
        (integrable_unitInterval hm_B (fun _ ↦ measureReal_nonneg)
          (condDistrib_true_le_one B W)).integrableOn
        fun w ↦ mul_le_of_le_one_right measureReal_nonneg (hI_le w)
    rw [hint_B_zero] at h_le
    rw [hnull_lhs, abs_nonpos_iff.mp h_le]
  · have hm_BI : Measurable (fun w ↦ (condDistrib B W μ w).real {true} * I w) := hm_B.mul hm_I
    change _ = ∫ w in D, (condDistrib B W μ w).real {true} * I w ∂μ.map W
    rw [setIntegral_map hD hm_BI.aestronglyMeasurable hW.aemeasurable]
    have hmW := hW.comap_le
    let gB : Ω → ℝ := fun ω ↦ (condDistrib B W μ (W ω)).real {true}
    let fI : Ω → ℝ := fun ω ↦ I (W ω)
    have hgB_ce : gB =ᵐ[μ] μ⟦T | MeasurableSpace.comap W inferInstance⟧ :=
      condDistrib_ae_eq_condExp hW hB (measurableSet_singleton true)
    have hIW_sm : StronglyMeasurable[MeasurableSpace.comap W inferInstance] fI :=
      hm_I.stronglyMeasurable.comp_measurable (comap_measurable W)
    have hpull :
        μ[fI * T.indicator (fun _ ↦ (1 : ℝ)) |
            MeasurableSpace.comap W inferInstance] =ᵐ[μ]
          fI * μ⟦T | MeasurableSpace.comap W inferInstance⟧ := by
      refine condExp_stronglyMeasurable_mul_of_bound hmW hIW_sm
        ((integrable_const (1 : ℝ)).indicator hT) 1 (Eventually.of_forall fun ω ↦ ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (hI_nonneg (W ω))]
      exact hI_le (W ω)
    have hce_eq : (fun ω ↦ gB ω * I (W ω)) =ᵐ[μ]
        μ[fI * T.indicator (fun _ ↦ (1 : ℝ)) |
          MeasurableSpace.comap W inferInstance] := by
      filter_upwards [hgB_ce, hpull] with ω h1 h2
      rw [h1, h2, Pi.mul_apply, mul_comm]
    have hint_prod : Integrable (fI * T.indicator (fun _ ↦ (1 : ℝ))) μ :=
      integrable_unitInterval ((hm_I.comp hW).mul (measurable_const.indicator hT))
        (fun ω ↦ by by_cases hω : ω ∈ T <;> simp [hω, fI, hI_nonneg (W ω)])
        (fun ω ↦ by by_cases hω : ω ∈ T <;> simp [hω, fI, hI_le (W ω)])
    have hstep1 : (∫ ω in W ⁻¹' D, gB ω * I (W ω) ∂μ) = ∫ ω in T ∩ W ⁻¹' D, I (W ω) ∂μ := by
      rw [setIntegral_congr_ae (hW hD) (hce_eq.mono fun ω hω _ ↦ hω),
        setIntegral_condExp hmW hint_prod ⟨D, hD, rfl⟩]
      have hfn : fI * T.indicator (fun _ ↦ (1 : ℝ)) = T.indicator fI := by
        ext ω; by_cases hω : ω ∈ T <;> simp [hω]
      rw [hfn, setIntegral_indicator hT, inter_comm]
    have hμT_pos : (μ T).toReal ≠ 0 := (ENNReal.toReal_pos hμT (measure_ne_top μ T)).ne'
    have hstep2 : (∫ ω in T ∩ W ⁻¹' D, I (W ω) ∂μ) =
        (μ T).toReal * ∫ w in D, I w ∂ν.map W := by
      rw [setIntegral_map hD hm_I.aestronglyMeasurable hW.aemeasurable]
      have hcond_int : (∫ ω in W ⁻¹' D, I (W ω) ∂ν) =
          (μ T).toReal⁻¹ * ∫ ω in T ∩ W ⁻¹' D, I (W ω) ∂μ := by
        rw [show ν = μ[|T] from rfl, ProbabilityTheory.cond, Measure.restrict_smul,
          Measure.restrict_restrict (hW hD), integral_smul_measure, ENNReal.toReal_inv,
          smul_eq_mul, inter_comm]
      rw [hcond_int, ← mul_assoc, mul_inv_cancel₀ hμT_pos, one_mul]
    have hint_V_compProd : IntegrableOn V (D ×ˢ univ) (ν.map W ⊗ₘ condDistrib L_next W ν) :=
      (integrable_unitInterval hV_meas hV_nonneg hV_le).integrableOn
    have hstep3 : (∫ w in D, I w ∂ν.map W) = ν.real (W ⁻¹' D ∩ {ω | Z ω = true}) := by
      have hcomp := (Measure.setIntegral_compProd (μ := ν.map W) (κ := condDistrib L_next W ν)
        hD MeasurableSet.univ hint_V_compProd).symm
      simp only [setIntegral_univ] at hcomp
      change (∫ w in D, I w ∂ν.map W) = _
      rw [hcomp, compProd_map_condDistrib hW.aemeasurable hL.aemeasurable,
        setIntegral_congr_ae (hD.prod MeasurableSet.univ) (hV_ae.mono fun _ hp _ ↦ hp.symm),
        setIntegral_condDistrib_bool_map_eq_measureReal hZ (hW.prodMk hL)
          (hD.prod MeasurableSet.univ)]
      congr 1; ext ω; simp
    have hstep4 : (μ T).toReal * ν.real (W ⁻¹' D ∩ {ω | Z ω = true}) =
        μ.real (T ∩ (W ⁻¹' D ∩ {ω | Z ω = true})) := by
      rw [show ν = μ[|T] from rfl, measureReal_def, cond_apply hT, ENNReal.toReal_mul,
        ENNReal.toReal_inv, ← mul_assoc, mul_inv_cancel₀ hμT_pos, one_mul, ← measureReal_def]
    symm
    change (∫ ω in W ⁻¹' D, gB ω * I (W ω) ∂μ) = _
    rw [hstep1, hstep2, hstep3, hstep4]

end CondDistribChainRule

end

end Papers.arxiv_2511_17379
